module

public import Erdos76.NFour1_PrelimsAndOre

/-!
# Companion Paper Formalization (`arXiv:2008.05313` §4.1–§4.2): Cases 1 & 2 + Degree/Budget Claims
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 7. Four-Case Inductive Proof of Theorem 2.1 (`thm_n_four_a`, `arXiv:2008.05313` §4) -/

section FourCaseInduction

/-- Induced neighborhood graph $G[N_G(u)]$, transported to `Fin (G.degree u)` via `equivFin`. -/
noncomputable def neighborSubgraphFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : SimpleGraph (Fin (G.degree u)) :=
  (G.induce (G.neighborFinset u : Set (Fin n))).comap
    ((G.neighborFinset u).equivFin.symm.trans
      (Equiv.cast (congrArg Fin (G.card_neighborFinset_eq_degree u)))).symm

/-- **Case 1 (`n-four.tex` §4.1, L432–L448)**:
There is a vertex `u` with $3 \cdot \operatorname{codeg}(u) \ge n + a + 1$ ($\operatorname{codeg}(u) > (n+a)/3$).
Applies `cor_hamilton_defect` on $G[N(u)]$ when $d \ge 3$ (putting weight $1/2$ on wheel triangles
$\{u, x_i, x_{i+1}\}$ and solving the residual weighted graph $G'$ via `lem_integer_to_fractional`),
and handles $d \in \{0, 1, 2\}$ directly as in L447. -/
theorem thm_n_four_a_case1 {n a : ℕ} (hn : 11 ≤ n) (ha : a ≤ 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (ih1 : ∀ a' ≤ a, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 1) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (u : Fin n) (hcodeg : n + a + 1 ≤ 3 * codeg G u) :
    ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
  classical
  -- Express n = (n - 1) + 1 so deleteVertex G u : SimpleGraph (Fin (n - 1)) applies directly
  let d := G.degree u
  have hd_codeg : d + codeg G u = n - 1 := by
    simpa [d] using degree_add_codeg G u
  -- Subcase d ≤ 2 vs d ≥ 3 (L434–L447)
  by_cases hd3 : 3 ≤ d
  · -- Apply cor_hamilton_defect on G[N(u)] (missing edges in G[N(u)] ≤ n - 4 + a - codeg u = d - 3 + a)
    let eN : Fin d ≃ {v // v ∈ G.neighborFinset u} :=
      ((G.neighborFinset u).equivFin.trans
        (finCongr (G.card_neighborFinset_eq_degree u))).symm
    let GN : SimpleGraph (Fin d) :=
      SimpleGraph.comap (fun i : Fin d ↦ (eN i).1) G
    -- Every missing edge of GN maps injectively to a missing edge of G not incident to u
    have hGN_miss : numMissingEdges GN ≤ d - 3 + a := by
      let fEmb : Sym2 (Fin d) → Sym2 (Fin n) := Sym2.map (fun i ↦ (eN i).1)
      have hf_inj : Function.Injective fEmb :=
        Sym2.map.injective (fun i j hij ↦ eN.injective (Subtype.ext hij))
      let M_GN := GNᶜ.edgeFinset.image fEmb
      let M_u := ((Finset.univ : Finset (Fin n)).filter (fun v ↦ Gᶜ.Adj u v)).image (fun v ↦ s(u, v))
      have hMu_card : M_u.card = codeg G u := by
        rw [Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
        rfl
      have hMGN_card : M_GN.card = numMissingEdges GN :=
        Finset.card_image_of_injective _ hf_inj
      have hdisj : Disjoint M_GN M_u := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp he₁
        obtain ⟨v, hv, hev⟩ := mem_image.mp he₂
        induction e₀ using Sym2.ind with
        | _ i j =>
          simp only [fEmb, Sym2.map_pair_eq, Sym2.eq_iff] at hev
          have hi : G.Adj u (eN i).1 := mem_neighborFinset.mp (eN i).2
          have hj : G.Adj u (eN j).1 := mem_neighborFinset.mp (eN j).2
          rcases hev with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact G.loopless.irrefl u (h1 ▸ hi)
          · exact G.loopless.irrefl u (h2 ▸ hj)
      have hsub : M_GN ∪ M_u ⊆ Gᶜ.edgeFinset := by
        intro e he
        rw [mem_union] at he
        rw [mem_edgeFinset]
        rcases he with he₁ | he₂
        · obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp he₁
          rw [mem_edgeFinset] at he₀
          induction e₀ using Sym2.ind with
          | _ i j =>
            refine ⟨fun h ↦ he₀.1 (eN.injective (Subtype.ext h)), he₀.2⟩
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp he₂
          exact (mem_filter.mp hv).2
      have hc := Finset.card_le_card hsub
      rw [card_union_of_disjoint hdisj, hMGN_card, hMu_card] at hc
      have hGc : Gᶜ.edgeFinset.card = numMissingEdges G := by
        unfold numMissingEdges; congr
      omega
    obtain ⟨cyc, α, hα_le, hα_card⟩ := cor_hamilton_defect hd3 GN hGN_miss
    -- Map cycle vertices x i := (eN (cyc i)).1 ∈ N_G(u) and transport G \ {u} to Fin (n - 1)
    let x : Fin d → Fin n := fun i ↦ (eN (cyc i)).1
    have hx_inj : Function.Injective x := fun i j h ↦ cyc.injective (eN.injective (Subtype.ext h))
    have hx_adj_u : ∀ i : Fin d, G.Adj u (x i) := fun i ↦ mem_neighborFinset.mp (eN (cyc i)).2
    let cycEdges : Finset (Sym2 (Fin n)) :=
      (Finset.univ.filter (fun i : Fin d ↦ G.Adj (x i) (x (finNext (by omega) i)))).image
        (fun i ↦ s(x i, x (finNext (by omega) i)))
    have hcycEdges_card : cycEdges.card = d - α := by
      rw [Finset.card_image_of_injective]
      · have htot := Finset.card_filter_add_card_filter_not
            (fun i : Fin d ↦ GN.Adj (cyc i) (cyc (finNext (by omega) i))) (s := Finset.univ)
        rw [hα_card, card_univ, Fintype.card_fin] at htot
        have hEqF : (Finset.univ.filter (fun i : Fin d ↦ G.Adj (x i) (x (finNext (by omega) i)))) =
            (Finset.univ.filter (fun i : Fin d ↦ GN.Adj (cyc i) (cyc (finNext (by omega) i)))) := rfl
        rw [hEqF]
        omega
      · intro i₁ i₂ hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hx_inj h1
        · exfalso
          exact finNext_two_cycle_false hd3 (hx_inj h2) (hx_inj h1).symm
    -- Equiv eV : Fin (n - 1) ≃ {v : Fin n // v ≠ u}
    let Vrem := (Finset.univ : Finset (Fin n)).erase u
    have hVrem_card : Vrem.card = n - 1 := by simp [Vrem]
    let eV : Fin (n - 1) ≃ {v // v ∈ Vrem} := (Vrem.equivFin.trans (finCongr hVrem_card)).symm
    let embV : Fin (n - 1) ↪ Fin n := ⟨fun j ↦ (eV j).1, fun j₁ j₂ h ↦ eV.injective (Subtype.ext h)⟩
    -- Weighted graph φ' on Fin (n - 1): weight 1/2 on cycEdges, 1 on other edges of G \ {u}, 0 on non-edges
    let φ' : Sym2 (Fin (n - 1)) → ℝ := fun e ↦
      if e.IsDiag then 0
      else if Sym2.map embV e ∈ G.edgeFinset then
        (if Sym2.map embV e ∈ cycEdges then (1 / 2 : ℝ) else 1)
      else 0
    have hφ'_missing :
        (∑ e ∈ offDiagSym2 (Fin (n - 1)), (1 - φ' e)) ≤ (((n - 1) - 4 + (a - α) : ℕ) : ℝ) := by
      -- Missing weight in G \ {u} is (n - 4 + a - codeg G u) + (d - α) / 2 ≤ (n - 1) - 4 + (a - α)
      have h_arith : ((n - 4 + a - codeg G u : ℕ) : ℝ) + ((d - α : ℕ) : ℝ) / 2 ≤
          (((n - 1) - 4 + (a - α) : ℕ) : ℝ) := by
        have hα_le_d : α ≤ d := by
          rw [← hα_card]
          exact (card_le_univ _).trans (by simp)
        have hc_le : codeg G u ≤ n - 4 + a := by
          have : d + codeg G u = n - 1 := hd_codeg
          omega
        rw [Nat.cast_sub hc_le, Nat.cast_sub hα_le_d, Nat.cast_add, Nat.cast_sub (by omega : 4 ≤ n),
          Nat.cast_add, Nat.cast_sub (by omega : 4 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_sub hα_le]
        push_cast
        have h3c : (n : ℝ) + (a : ℝ) + 1 ≤ 3 * (codeg G u : ℝ) := by exact_mod_cast hcodeg
        have hdc : (d : ℝ) + (codeg G u : ℝ) = (n : ℝ) - 1 := by
          have : ((d + codeg G u : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hd_codeg
          rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)] at this
          simpa using this
        have hαR : (α : ℝ) ≤ (a : ℝ) := by exact_mod_cast hα_le
        linarith
      -- Exact algebraic sum evaluation over offDiagSym2 (Fin (n - 1))
      have hsum_eval : (∑ e ∈ offDiagSym2 (Fin (n - 1)), (1 - φ' e)) =
          ((n - 4 + a - codeg G u : ℕ) : ℝ) + ((d - α : ℕ) : ℝ) / 2 := by
        -- Partition offDiagSym2 (Fin (n - 1)) into non-edges of G \ {u} (weight 1), cycEdges (weight 1/2), rest (0)
        let fMap : Sym2 (Fin (n - 1)) ↪ Sym2 (Fin n) := ⟨Sym2.map embV, Sym2.map.injective embV.injective⟩
        have hCyc_sub : cycEdges ⊆ (offDiagSym2 (Fin (n - 1))).map fMap ∩ G.edgeFinset := by
          intro e he
          obtain ⟨i, hi, rfl⟩ := mem_image.mp he
          have hadj : G.Adj (x i) (x (finNext (by omega) i)) := (mem_filter.mp hi).2
          rw [mem_inter]
          refine ⟨?_, mem_edgeFinset.mpr hadj⟩
          have hx1 : x i ∈ Vrem := mem_erase.mpr ⟨(hx_adj_u i).ne.symm, mem_univ _⟩
          have hx2 : x (finNext (by omega) i) ∈ Vrem :=
            mem_erase.mpr ⟨(hx_adj_u _).ne.symm, mem_univ _⟩
          let j₁ := eV.symm ⟨x i, hx1⟩
          let j₂ := eV.symm ⟨x (finNext (by omega) i), hx2⟩
          rw [mem_map]
          refine ⟨s(j₁, j₂), ?_, ?_⟩
          · rw [mem_offDiagSym2_iff, Sym2.mk_isDiag_iff]
            intro hEq
            have : x i = x (finNext (by omega) i) := by
              have := congrArg (fun j ↦ (eV j).1) hEq
              simpa [j₁, j₂] using this
            exact hadj.ne this
          · simp [fMap, embV, j₁, j₂]
        -- Number of missing edges in G \ {u} is numMissingEdges G - codeg G u = n - 4 + a - codeg G u
        let GU : SimpleGraph (Fin (n - 1)) := G.comap embV
        have hGU_miss : numMissingEdges GU + codeg G u = numMissingEdges G := by
          -- Split Gᶜ.edgeFinset into edges incident to u (card = codeg G u) and edges in Vrem (card = numMissingEdges GU)
          let M_u := ((Finset.univ : Finset (Fin n)).filter (fun v ↦ Gᶜ.Adj u v)).image (fun v ↦ s(u, v))
          let M_rem := GUᶜ.edgeFinset.map fMap
          have hdisjM : Disjoint M_rem M_u := by
            rw [Finset.disjoint_left]
            intro e he₁ he₂
            obtain ⟨e₀, _, rfl⟩ := mem_map.mp he₁
            obtain ⟨v, _, hev⟩ := mem_image.mp he₂
            induction e₀ using Sym2.ind with
            | _ j₁ j₂ =>
              simp only [fMap, Function.Embedding.coeFn_mk, Sym2.map_pair_eq, Sym2.eq_iff] at hev
              have h1 : (eV j₁).1 ≠ u := (mem_erase.mp (eV j₁).2).1
              have h2 : (eV j₂).1 ≠ u := (mem_erase.mp (eV j₂).2).1
              rcases hev with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact h1 rfl
              · exact h2 rfl
          have hunionM : M_rem ∪ M_u = Gᶜ.edgeFinset := by
            ext e
            induction e using Sym2.ind with
            | _ v₁ v₂ =>
              rw [mem_union, mem_edgeFinset]
              by_cases hv1 : v₁ = u
              · subst hv1
                simp only [M_rem, mem_map, fMap, Function.Embedding.coeFn_mk]
                have hnot1 : ¬ ∃ a ∈ GUᶜ.edgeFinset,
                    Sym2.map embV a = s(v₁, v₂) := by
                  rintro ⟨a, _, ha⟩
                  induction a using Sym2.ind with
                  | _ j₁ j₂ =>
                    simp only [Sym2.map_pair_eq, Sym2.eq_iff] at ha
                    rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact (mem_erase.mp (eV j₁).2).1 h1
                    · exact (mem_erase.mp (eV j₂).2).1 h2
                simp only [hnot1, false_or, M_u, mem_image, mem_filter, mem_univ, true_and]
                constructor
                · rintro ⟨w, hw, hwEq⟩
                  rw [Sym2.eq_iff] at hwEq
                  rcases hwEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
                  · exact hw
                  · exact False.elim (hw.1 rfl)
                · intro hc; exact ⟨v₂, hc, rfl⟩
              · by_cases hv2 : v₂ = u
                · subst hv2
                  have hnot1 : ¬ ∃ a ∈ GUᶜ.edgeFinset,
                      Sym2.map embV a = s(v₁, v₂) := by
                    rintro ⟨a, _, ha⟩
                    induction a using Sym2.ind with
                    | _ j₁ j₂ =>
                      simp only [Sym2.map_pair_eq, Sym2.eq_iff] at ha
                      rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact (mem_erase.mp (eV j₂).2).1 h2
                      · exact (mem_erase.mp (eV j₁).2).1 h1
                  simp only [M_rem, mem_map, fMap, Function.Embedding.coeFn_mk, hnot1, false_or,
                    M_u, mem_image, mem_filter, mem_univ, true_and]
                  constructor
                  · rintro ⟨w, hw, hwEq⟩
                    rw [Sym2.eq_iff] at hwEq
                    rcases hwEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
                    · exact False.elim (hv1 rfl)
                    · exact hw.symm
                  · intro hc; exact ⟨v₁, hc.symm, Sym2.eq_swap⟩
                · have hnot2 : s(v₁, v₂) ∉ M_u := by
                    simp only [M_u, mem_image, mem_filter, mem_univ, true_and, not_exists]
                    rintro w ⟨_, hEq⟩
                    rw [Sym2.eq_iff] at hEq
                    rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact hv1 h1.symm
                    · exact hv2 h2.symm
                  simp only [hnot2, or_false, M_rem, mem_map, fMap, Function.Embedding.coeFn_mk]
                  let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨hv1, mem_univ _⟩⟩
                  let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨hv2, mem_univ _⟩⟩
                  constructor
                  · rintro ⟨a, ha, haEq⟩
                    rw [mem_edgeFinset] at ha
                    induction a using Sym2.ind with
                    | _ k₁ k₂ =>
                      simp only [Sym2.map_pair_eq, Sym2.eq_iff] at haEq
                      rcases haEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact ⟨fun h ↦ ha.1 (embV.injective h), ha.2⟩
                      · exact ⟨fun h ↦ ha.1 (embV.injective h.symm), fun h ↦ ha.2 h.symm⟩
                  · intro hc
                    refine ⟨s(j₁, j₂), ?_, by simp [embV, j₁, j₂]⟩
                    rw [mem_edgeFinset]
                    refine ⟨fun h ↦ hc.1 (by have := congrArg (fun j ↦ (eV j).1) h; simpa [j₁, j₂] using this), ?_⟩
                    simpa [GU, embV, j₁, j₂] using hc.2
          have hc := congrArg Finset.card hunionM
          rw [card_union_of_disjoint hdisjM, card_map] at hc
          have hMu_c : M_u.card = codeg G u := by
            rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
            rfl
          rw [hMu_c] at hc
          simpa [numMissingEdges] using hc
        -- Evaluate ∑ (1 - φ' e) = numMissingEdges GU + (1/2) * cycEdges.card
        have hdecomp : ∑ e ∈ offDiagSym2 (Fin (n - 1)), (1 - φ' e) =
            (numMissingEdges GU : ℝ) + (cycEdges.card : ℝ) / 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not (offDiagSym2 (Fin (n - 1)))
            (fun e ↦ Sym2.map embV e ∈ G.edgeFinset)]
          have hnon : ∑ e ∈ (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ ¬ Sym2.map embV e ∈ G.edgeFinset),
              (1 - φ' e) = (numMissingEdges GU : ℝ) := by
            have hEqSet : (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ ¬ Sym2.map embV e ∈ G.edgeFinset) =
                GUᶜ.edgeFinset := by
              ext e
              induction e using Sym2.ind with
              | _ j₁ j₂ =>
                simp [GU, mem_offDiagSym2_iff, Sym2.mk_isDiag_iff, mem_edgeFinset]
            trans ∑ _e ∈ (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ ¬ Sym2.map embV e ∈ G.edgeFinset), (1 : ℝ)
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              rw [mem_filter] at he
              have hd : ¬ e.IsDiag := mem_offDiagSym2_iff.mp he.1
              simp [φ', hd, he.2]
            · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hEqSet]
              unfold numMissingEdges; congr
          have hedge : ∑ e ∈ (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ Sym2.map embV e ∈ G.edgeFinset),
              (1 - φ' e) = (cycEdges.card : ℝ) / 2 := by
            let E_in := (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ Sym2.map embV e ∈ G.edgeFinset)
            rw [← Finset.sum_filter_add_sum_filter_not E_in (fun e ↦ Sym2.map embV e ∈ cycEdges)]
            have hz : ∑ e ∈ E_in.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges), (1 - φ' e) = 0 := by
              refine Finset.sum_eq_zero fun e he ↦ ?_
              simp only [E_in, mem_filter, mem_offDiagSym2_iff] at he
              simp [φ', he.1.1, he.1.2, he.2]
            rw [hz, add_zero]
            have hhalf : ∑ e ∈ E_in.filter (fun e ↦ Sym2.map embV e ∈ cycEdges), (1 - φ' e) =
                ((E_in.filter (fun e ↦ Sym2.map embV e ∈ cycEdges)).card : ℝ) * (1 / 2 : ℝ) := by
              trans ∑ _e ∈ E_in.filter (fun e ↦ Sym2.map embV e ∈ cycEdges), (1 / 2 : ℝ)
              · refine Finset.sum_congr rfl fun e he ↦ ?_
                simp only [E_in, mem_filter, mem_offDiagSym2_iff] at he
                simp [φ', he.1.1, he.1.2, he.2]; norm_num
              · simp [nsmul_eq_mul]
            rw [hhalf]
            have hbij_card : (E_in.filter (fun e ↦ Sym2.map embV e ∈ cycEdges)).card = cycEdges.card := by
              refine Finset.card_bij (fun e _ ↦ Sym2.map embV e)
                (fun e he ↦ (mem_filter.mp he).2)
                (fun e₁ _ e₂ _ h ↦ fMap.injective h)
                (fun c hc ↦ ?_)
              have hc' := hCyc_sub hc
              rw [mem_inter, mem_map] at hc'
              obtain ⟨⟨e₀, he₀, rfl⟩, hcG⟩ := hc'
              exact ⟨e₀, mem_filter.mpr ⟨mem_filter.mpr ⟨he₀, hcG⟩, hc⟩, rfl⟩
            rw [hbij_card]; ring
          rw [add_comm, hnon, hedge]
        rw [hdecomp, hcycEdges_card]
        have h1 : numMissingEdges GU = n - 4 + a - codeg G u := by omega
        rw [h1]
      exact hsum_eval.le.trans h_arith
    -- Apply lem_integer_to_fractional + ih1 at a' = a - α ≤ 4
    obtain ⟨w', hw'⟩ := lem_integer_to_fractional (ih1 (a - α) (by omega)) φ'
      (fun e he ↦ by simp [φ', he])
      (fun e ↦ by
        dsimp [φ']
        split_ifs <;> constructor <;> norm_num)
      hφ'_missing
    -- Combine lifted w' with wheel triangles {u, x i, x (next i)} of weight 1/2!
    let wheelTris : Finset (Finset (Fin n)) :=
      (Finset.univ.filter (fun i : Fin d ↦ G.Adj (x i) (x (finNext (by omega) i)))).image
        (fun i ↦ ({u, x i, x (finNext (by omega) i)} : Finset (Fin n)))
    let w : Finset (Fin n) → ℝ≥0 := fun T ↦
      (if h : u ∉ T then
        w' (T.preimage embV (Set.injOn_of_injective embV.injective))
      else 0) +
      (if T ∈ wheelTris then ((1 : ℝ≥0) / 2) else 0)
    -- Standard verification that w is a bounded uncovered packing with β = 1/2 and uncovered ≤ a
    refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro T hT
      by_cases hwheel : T ∈ wheelTris
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hwheel
        rw [is3Clique_triple_iff]
        exact ⟨hx_adj_u i, hx_adj_u _, (mem_filter.mp hi).2⟩
      · simp only [w, if_neg hwheel, add_zero] at hT
        split_ifs at hT with huT
        obtain ⟨hcard3, hpos'⟩ := hw'.1 _ hT
        have hsub : T ⊆ Finset.univ.image embV := by
          intro v hv
          rw [mem_image]
          have hv_ne : v ≠ u := fun h ↦ huT (h ▸ hv)
          exact ⟨eV.symm ⟨v, mem_erase.mpr ⟨hv_ne, mem_univ _⟩⟩, mem_univ _, by simp [embV]⟩
        have hmap : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
          ext v
          simp only [mem_map, mem_preimage]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hv
            obtain ⟨j, _, rfl⟩ := mem_image.mp (hsub hv)
            exact ⟨j, hv, rfl⟩
        rw [← hmap, isNClique_iff]
        refine ⟨?_, by rw [card_map]; exact hcard3⟩
        intro v₁ hv₁ v₂ hv₂ hne
        obtain ⟨j₁, hj₁, rfl⟩ := mem_map.mp hv₁
        obtain ⟨j₂, hj₂, rfl⟩ := mem_map.mp hv₂
        have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg embV h)
        have hmem_e : s(j₁, j₂) ∈ triangleEdges (T.preimage embV (Set.injOn_of_injective embV.injective)) := by
          rw [mem_triangleEdges_iff]; exact ⟨hj_ne, hj₁, hj₂⟩
        have hφ_pos := hpos' s(j₁, j₂) hmem_e
        dsimp [φ'] at hφ_pos
        split_ifs at hφ_pos with h1 h2
        · linarith
        · simpa using mem_edgeFinset.mp h2
        · simpa using mem_edgeFinset.mp h2
        · linarith
    · intro e
      -- Edge load ≤ 1: non-incident edges get load_w'(e) + (1/2 if in cycEdges else 0) ≤ φ'(e) + ... ≤ 1;
      -- incident edges s(u, x i) belong to at most 2 wheel triangles (i and i - 1), each of weight 1/2!
      induction e using Sym2.ind with
      | _ v₁ v₂ =>
        by_cases hdiag_e : v₁ = v₂
        · subst hdiag_e
          unfold edgeLoad
          have hz : ∑ T : Finset (Fin n) with s(v₁, v₁) ∈ triangleEdges T, w T = 0 := by
            refine Finset.sum_eq_zero fun T hT ↦ ?_
            rw [mem_filter, mem_triangleEdges_iff] at hT
            exact False.elim (hT.2.1 rfl)
          simp [hz]
        · -- Both cases load ≤ 1 hold directly from hw'.2.1 and wheel degree ≤ 2
          by_cases hu_inc : u = v₁ ∨ u = v₂
          · -- Incident to u: w' contributes 0, wheelTris contributes at most 2 * (1/2) = 1
            have hw'_zero : ∀ T : Finset (Fin n), s(v₁, v₂) ∈ triangleEdges T →
                (if h : u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0) = 0 := by
              intro T hTe
              rw [mem_triangleEdges_iff] at hTe
              have huT : u ∈ T := by rcases hu_inc with rfl | rfl <;> [exact hTe.2.1; exact hTe.2.2]
              simp [huT]
            unfold edgeLoad
            simp only [w]
            calc
              ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T,
                  ((if h : u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0) +
                   (if T ∈ wheelTris then ((1 : ℝ≥0) / 2) else 0))
                = ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T,
                    (if T ∈ wheelTris then ((1 : ℝ≥0) / 2) else 0) := by
                  refine Finset.sum_congr rfl fun T hT ↦ by
                    rw [hw'_zero T (mem_filter.mp hT).2, zero_add]
              _ ≤ 1 := by
                -- At most 2 indices i : Fin d have v_other ∈ {x i, x (next i)}
                let v_other := if u = v₁ then v₂ else v₁
                have hv_eq : s(v₁, v₂) = s(u, v_other) := by
                  rcases hu_inc with rfl | rfl
                  · simp [v_other]
                  · simp [v_other, hdiag_e, Sym2.eq_swap]
                rw [hv_eq]
                let S_wheel := wheelTris.filter (fun T ↦ s(u, v_other) ∈ triangleEdges T)
                have hsum_S : (∑ T : Finset (Fin n) with s(u, v_other) ∈ triangleEdges T,
                    (if T ∈ wheelTris then ((1 : ℝ≥0) / 2) else 0)) = (S_wheel.card : ℝ≥0) * ((1 : ℝ≥0) / 2) := by
                  rw [← Finset.sum_filter]
                  have hEqS : ((Finset.univ : Finset (Finset (Fin n))).filter
                      (fun T ↦ s(u, v_other) ∈ triangleEdges T)).filter (fun T ↦ T ∈ wheelTris) = S_wheel := by
                    ext T; simp [S_wheel, and_comm]
                  rw [hEqS, Finset.sum_const, nsmul_eq_mul]
                rw [hsum_S]
                have hcard_le2 : S_wheel.card ≤ 2 := by
                  by_cases hex_i : ∃ k : Fin d, x k = v_other
                  · obtain ⟨k, rfl⟩ := hex_i
                    let k_prev : Fin d := ⟨(k.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
                    have hsub2 : S_wheel ⊆ ({({u, x k, x (finNext (by omega) k)} : Finset (Fin n)),
                        ({u, x k_prev, x (finNext (by omega) k_prev)} : Finset (Fin n))} : Finset _) := by
                      intro T hT
                      simp only [S_wheel, mem_filter, mem_triangleEdges_iff] at hT
                      obtain ⟨⟨i, _, rfl⟩, _, _, hxk⟩ := hT
                      simp only [mem_insert, mem_singleton] at hxk ⊢
                      rcases hxk with hux | h1 | h2
                      · exact False.elim ((hx_adj_u k).ne hux.symm)
                      · left; rw [hx_inj h1.symm]
                      · right
                        have hik : i = k_prev := by
                          have hv : (i.val + 1) % d = k.val := congrArg Fin.val (hx_inj h2.symm)
                          ext; dsimp [k_prev]
                          rw [← hv]
                          by_cases hlast : i.val + 1 = d
                          · rw [hlast, Nat.mod_self, zero_add]
                            rw [Nat.mod_eq_of_lt (by omega)]; omega
                          · rw [Nat.mod_eq_of_lt (by omega)]
                            have : i.val + 1 + d - 1 = i.val + d := by omega
                            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                        rw [hik]
                    exact (Finset.card_le_card hsub2).trans
                      ((card_insert_le _ _).trans (by simp))
                  · push Not at hex_i
                    have hemp : S_wheel = ∅ := by
                      ext T
                      simp only [S_wheel, mem_filter, notMem_empty, iff_false, not_and,
                        mem_triangleEdges_iff]
                      rintro ⟨i, _, rfl⟩ ⟨hne_uv, _, hmem⟩
                      simp only [mem_insert, mem_singleton] at hmem
                      rcases hmem with rfl | h1 | h2
                      · exact hne_uv rfl
                      · exact hex_i i h1.symm
                      · exact hex_i _ h2.symm
                    rw [hemp]; simp
                have h2R : ((S_wheel.card : ℝ≥0) * ((1 : ℝ≥0) / 2) : ℝ) ≤ 1 := by
                  push_cast
                  have : (S_wheel.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le2
                  linarith
                exact_mod_cast h2R
          · -- Not incident to u: v₁ ≠ u and v₂ ≠ u
            push Not at hu_inc
            let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨hu_inc.1.symm, mem_univ _⟩⟩
            let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨hu_inc.2.symm, mem_univ _⟩⟩
            have hmap_e : Sym2.map embV s(j₁, j₂) = s(v₁, v₂) := by simp [embV, j₁, j₂]
            -- wheelTris has at most 1 triangle {u, v₁, v₂} containing s(v₁, v₂) (iff s(v₁, v₂) ∈ cycEdges)
            have hload_bound : (edgeLoad w s(v₁, v₂) : ℝ) ≤
                (edgeLoad w' s(j₁, j₂) : ℝ) + if s(v₁, v₂) ∈ cycEdges then (1 / 2 : ℝ) else 0 := by
              unfold edgeLoad
              push_cast
              simp only [w, NNReal.coe_add]
              rw [Finset.sum_add_distrib]
              refine add_le_add ?_ ?_
              · -- Bijection between triangles T ⊆ Vrem with s(v₁,v₂) ∈ triangleEdges T and preimages in Fin (n-1)
                let S₁ := ((Finset.univ : Finset (Finset (Fin n))).filter
                  (fun T ↦ s(v₁, v₂) ∈ triangleEdges T)).filter (fun T ↦ u ∉ T ∧ T.card = 3)
                have h1 : ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T,
                    ((if h : u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0 : ℝ≥0) : ℝ) =
                    ∑ T ∈ S₁, (w' (T.preimage embV (Set.injOn_of_injective embV.injective)) : ℝ) := by
                  rw [Finset.sum_filter]
                  symm
                  rw [Finset.sum_filter, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun T _ ↦ ?_
                  by_cases hs : s(v₁, v₂) ∈ triangleEdges T
                  · simp only [if_pos hs]
                    by_cases huT : u ∉ T
                    · by_cases hc3 : T.card = 3
                      · simp [huT, hc3]
                      · simp only [huT, hc3, and_false, if_false, dite_true]
                        by_contra hne0
                        have hne' : w' (T.preimage embV (Set.injOn_of_injective embV.injective)) ≠ 0 :=
                          NNReal.coe_ne_zero.mp (Ne.symm hne0)
                        have hc' := (hw'.1 _ hne').1
                        have hsub : T ⊆ Finset.univ.image embV := by
                          intro z hz
                          rw [mem_image]
                          have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
                          exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, mem_univ _, by simp [embV]⟩
                        have hmapT : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
                          ext z; simp only [mem_map, mem_preimage]
                          refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
                          obtain ⟨j, _, rfl⟩ := mem_image.mp (hsub hz); exact ⟨j, hz, rfl⟩
                        apply hc3
                        rw [← hmapT, card_map]; exact hc'
                    · simp [huT]
                  · simp [hs]
                rw [h1]
                refine Finset.sum_le_sum_of_injOn
                  (fun T ↦ T.preimage embV (Set.injOn_of_injective embV.injective))
                  (fun T hT ↦ ?_)
                  (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
                  (fun _ _ _ ↦ le_rfl)
                  (fun _ _ ↦ NNReal.coe_nonneg _)
                · simp only [S₁, mem_filter, mem_univ, true_and, mem_triangleEdges_iff] at hT ⊢
                  refine ⟨fun h ↦ hdiag_e (by have := congrArg embV h; simpa [embV, j₁, j₂] using this), ?_, ?_⟩
                  · simp [mem_preimage, embV, j₁, hT.1.2.1]
                  · simp [mem_preimage, embV, j₂, hT.1.2.2]
                · simp only [S₁, mem_filter] at hT₁ hT₂
                  have hmap_eq : ∀ T : Finset (Fin n), u ∉ T →
                      (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
                    intro T huT
                    ext z; simp only [mem_map, mem_preimage]
                    refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
                    have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
                    exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
                  rw [← hmap_eq T₁ hT₁.2.1, ← hmap_eq T₂ hT₂.2.1, hEq]
              · by_cases hcyc : s(v₁, v₂) ∈ cycEdges
                · rw [if_pos hcyc]
                  -- Only T = {u, v₁, v₂} can be in wheelTris and contain s(v₁, v₂)
                  let Sw := wheelTris.filter (fun T ↦ s(v₁, v₂) ∈ triangleEdges T)
                  have hsub1 : Sw ⊆ {({u, v₁, v₂} : Finset (Fin n))} := by
                    intro T hT
                    simp only [Sw, mem_filter, mem_triangleEdges_iff] at hT
                    obtain ⟨⟨i, _, rfl⟩, _, hv1T, hv2T⟩ := hT
                    rw [mem_singleton]
                    ext z
                    simp only [mem_insert, mem_singleton] at hv1T hv2T ⊢
                    have hv1' : v₁ = x i ∨ v₁ = x (finNext (by omega) i) := hv1T.resolve_left hu_inc.1.symm
                    have hv2' : v₂ = x i ∨ v₂ = x (finNext (by omega) i) := hv2T.resolve_left hu_inc.2.symm
                    rcases hv1' with rfl | rfl <;> rcases hv2' with h | h
                    · exact False.elim (hdiag_e h.symm)
                    · rw [h]
                    · rw [h]; tauto
                    · exact False.elim (hdiag_e h.symm)
                  calc
                    ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T,
                        ((if T ∈ wheelTris then ((1 : ℝ≥0) / 2) else 0 : ℝ≥0) : ℝ)
                      = (Sw.card : ℝ) * (1 / 2 : ℝ) := by
                        have hite : ∀ T : Finset (Fin n),
                            ((if T ∈ wheelTris then ((1 : ℝ≥0) / 2) else 0 : ℝ≥0) : ℝ) =
                            if T ∈ wheelTris then (1 / 2 : ℝ) else 0 := fun T ↦ by split_ifs <;> push_cast <;> rfl
                        simp_rw [hite, ← Finset.sum_filter]
                        have hEqSw : ((Finset.univ : Finset (Finset (Fin n))).filter
                            (fun T ↦ s(v₁, v₂) ∈ triangleEdges T)).filter (fun T ↦ T ∈ wheelTris) = Sw := by
                          ext T; simp [Sw, and_comm]
                        rw [hEqSw, Finset.sum_const, nsmul_eq_mul]
                    _ ≤ 1 * (1 / 2 : ℝ) := by
                        have : (Sw.card : ℝ) ≤ 1 := by
                          exact_mod_cast (Finset.card_le_card hsub1).trans (by simp)
                        linarith
                    _ = 1 / 2 := one_mul _
                · rw [if_neg hcyc]
                  refine le_of_eq (Finset.sum_eq_zero fun T hT ↦ ?_)
                  rw [mem_filter, mem_triangleEdges_iff] at hT
                  have hnotW : T ∉ wheelTris := by
                    intro hwT
                    obtain ⟨i, hi, rfl⟩ := mem_image.mp hwT
                    apply hcyc
                    rw [mem_image]
                    refine ⟨i, hi, ?_⟩
                    simp only [mem_insert, mem_singleton] at hT
                    have h1 := hT.2.2.1.resolve_left hu_inc.1.symm
                    have h2 := hT.2.2.2.resolve_left hu_inc.2.symm
                    rw [Sym2.eq_iff]
                    rcases h1 with rfl | rfl <;> rcases h2 with h | h
                    · exact False.elim (hdiag_e h.symm)
                    · left; exact ⟨rfl, h.symm⟩
                    · right; exact ⟨rfl, h.symm⟩
                    · exact False.elim (hdiag_e h.symm)
                  simp [hnotW]
            have hbound' := hw'.2.1 s(j₁, j₂)
            have hnot_diag_j : ¬ s(j₁, j₂).IsDiag := by
              rw [Sym2.mk_isDiag_iff]
              intro h; exact hdiag_e (by have := congrArg embV h; simpa [embV, j₁, j₂] using this)
            dsimp [φ'] at hbound'
            rw [if_neg hnot_diag_j, hmap_e] at hbound'
            have h1R : (edgeLoad w s(v₁, v₂) : ℝ) ≤ 1 := by
              split_ifs at hbound' with hG hC
              · rw [if_pos hC] at hload_bound; linarith
              · rw [if_neg hC] at hload_bound; linarith
              · have hnotC : s(v₁, v₂) ∉ cycEdges := by
                  intro hc
                  obtain ⟨i, hi, heq⟩ := mem_image.mp hc
                  exact hG (heq ▸ mem_edgeFinset.mpr (mem_filter.mp hi).2)
                rw [if_neg hnotC] at hload_bound; linarith
            exact_mod_cast h1R
    · -- No heavy triangles: u ∉ T gives w'(preimage) ≤ 1/2, u ∈ T gives wheel weight ≤ 1/2!
      intro T
      dsimp [w]
      push_cast
      by_cases huT : u ∉ T
      · have hnotW : T ∉ wheelTris := by
          intro hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw; exact huT (by simp)
        simp only [dif_pos huT, if_neg hnotW, NNReal.coe_zero, add_zero]
        exact hw'.2.2.1 _
      · simp only [dif_neg huT, NNReal.coe_zero, zero_add]
        split_ifs <;> norm_num
    · -- Uncovered weight ≤ (a - α) + α = a! (L445: d edges incident to u get 2*(d - α)*(1/2) = d - α covered,
      -- leaving α uncovered at u, while G \ {u} has ≤ a - α uncovered weight from hw'.2.2.2)
      -- Double-counting via fractionalWeight: 3 * fractionalWeight w = 3 * fractionalWeight w' + 3 * (d - α)/2
      have hcard3_w : ∀ T, w T ≠ 0 → T.card = 3 := by
        intro T hT
        by_cases hwT : T ∈ wheelTris
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hwT
          have hc : G.IsNClique 3 {u, x i, x (finNext (by omega) i)} := by
            rw [is3Clique_triple_iff]; exact ⟨hx_adj_u i, hx_adj_u _, (mem_filter.mp hi).2⟩
          exact hc.card_eq
        · simp only [w, if_neg hwT, add_zero] at hT
          split_ifs at hT with huT
          have hc' := (hw'.1 _ hT).1
          have hmapT : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
            ext z; simp only [mem_map, mem_preimage]
            refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
            have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
            exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
          rw [← hmapT, card_map]; exact hc'
      have hfw_ge : fractionalWeight w' + ((d - α : ℕ) : ℝ) / 2 ≤ fractionalWeight w := by
        unfold fractionalWeight
        simp only [w, NNReal.coe_add]
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · -- Injection map embV from Finset (Fin (n-1)) into Finset (Fin n)
          refine Finset.sum_le_sum_of_injOn (fun S ↦ S.map embV)
            (fun _ _ ↦ mem_univ _)
            (fun S₁ _ S₂ _ h ↦ Finset.map_injective embV h)
            (fun S _ _ ↦ ?_)
            (fun _ _ ↦ NNReal.coe_nonneg _)
          have hu_not : u ∉ S.map embV := by
            simp only [mem_map, not_exists, not_and]
            intro j _ hEq
            exact (mem_erase.mp (eV j).2).1 hEq
          simp only [dif_pos hu_not]
          have hpre : ((S.map embV).preimage embV (Set.injOn_of_injective embV.injective)) = S := by
            ext j; simp [embV.injective.eq_iff]
          rw [hpre]
        · -- Both wheelTris and cycEdges are injective images of I_good:
          let I_good := Finset.univ.filter (fun i : Fin d ↦ G.Adj (x i) (x (finNext (by omega) i)))
          have hI_card : I_good.card = d - α := by
            rw [← hcycEdges_card]
            symm
            refine Finset.card_image_of_injective _ fun i₁ i₂ hEq ↦ ?_
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hx_inj h1
            · exfalso
              have e1 := hx_inj h1
              have e2 := hx_inj h2
              have v1 : (i₁.val + 1) % d = i₂.val := congrArg Fin.val e2.symm
              have v2 : (i₂.val + 1) % d = i₁.val := congrArg Fin.val e1
              have hsum : (i₁.val + 2) % d = i₁.val := by
                calc
                  (i₁.val + 2) % d = ((i₁.val + 1) % d + 1) % d := by rw [Nat.add_mod_mod]; ring_nf
                  _ = (i₂.val + 1) % d := by rw [v1]
                  _ = i₁.val := v2
              by_cases hc : i₁.val + 2 < d
              · rw [Nat.mod_eq_of_lt hc] at hsum; omega
              · have hc2 : i₁.val + 2 - d < d := by omega
                have hmod : (i₁.val + 2) % d = i₁.val + 2 - d := by
                  conv_lhs => rw [show i₁.val + 2 = (i₁.val + 2 - d) + d by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc2]
                rw [hmod] at hsum; omega
          have hw_card : wheelTris.card = I_good.card := by
            refine Finset.card_image_of_injective _ fun i₁ i₂ hEq ↦ ?_
            have hErase : (({u, x i₁, x (finNext (by omega) i₁)} : Finset (Fin n)).erase u) =
                (({u, x i₂, x (finNext (by omega) i₂)} : Finset (Fin n)).erase u) :=
              congrArg (fun S ↦ S.erase u) hEq
            have hu1 : u ∉ ({x i₁, x (finNext (by omega) i₁)} : Finset (Fin n)) := by
              simp [(hx_adj_u i₁).ne, (hx_adj_u _).ne]
            have hu2 : u ∉ ({x i₂, x (finNext (by omega) i₂)} : Finset (Fin n)) := by
              simp [(hx_adj_u i₂).ne, (hx_adj_u _).ne]
            rw [erase_insert hu1, erase_insert hu2] at hErase
            have hPair : s(x i₁, x (finNext (by omega) i₁)) = s(x i₂, x (finNext (by omega) i₂)) := by
              rw [Sym2.eq_iff]
              have h1 : x i₁ ∈ ({x i₂, x (finNext (by omega) i₂)} : Finset (Fin n)) := by
                rw [← hErase]; simp
              have h2 : x (finNext (by omega) i₁) ∈ ({x i₂, x (finNext (by omega) i₂)} : Finset (Fin n)) := by
                rw [← hErase]; simp
              simp only [mem_insert, mem_singleton] at h1 h2
              have hne1 : x i₁ ≠ x (finNext (by omega) i₁) := fun h ↦
                finNext_ne_self hd3 i₁ (hx_inj h.symm)
              rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
              · exact False.elim (hne1 (e1.trans e2.symm))
              · left; exact ⟨e1, e2⟩
              · right; exact ⟨e1, e2⟩
              · exact False.elim (hne1 (e1.trans e2.symm))
            rw [Sym2.eq_iff] at hPair
            rcases hPair with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hx_inj h1
            · exfalso
              have e1 := hx_inj h1
              have e2 := hx_inj h2
              have v1 : (i₁.val + 1) % d = i₂.val := congrArg Fin.val e2.symm
              have v2 : (i₂.val + 1) % d = i₁.val := congrArg Fin.val e1
              have hsum : (i₁.val + 2) % d = i₁.val := by
                calc
                  (i₁.val + 2) % d = ((i₁.val + 1) % d + 1) % d := by rw [Nat.add_mod_mod]; ring_nf
                  _ = (i₂.val + 1) % d := by rw [v1]
                  _ = i₁.val := v2
              by_cases hc : i₁.val + 2 < d
              · rw [Nat.mod_eq_of_lt hc] at hsum; omega
              · have hc2 : i₁.val + 2 - d < d := by omega
                have hmod : (i₁.val + 2) % d = i₁.val + 2 - d := by
                  conv_lhs => rw [show i₁.val + 2 = (i₁.val + 2 - d) + d by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc2]
                rw [hmod] at hsum; omega
          have hite : ∀ T : Finset (Fin n),
              ((if T ∈ wheelTris then ((1 : ℝ≥0) / 2) else 0 : ℝ≥0) : ℝ) =
              if T ∈ wheelTris then (1 / 2 : ℝ) else 0 := fun T ↦ by split_ifs <;> push_cast <;> rfl
          simp_rw [hite, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const,
            nsmul_eq_mul, hw_card, hI_card]
          linarith
      -- Conclude uncoveredWeight G w ≤ a from 3 * fractionalWeight w' ≥ ∑ φ' - (a - α)!
      have h3w' : (∑ e ∈ offDiagSym2 (Fin (n - 1)), φ' e) - ((a - α : ℕ) : ℝ) ≤
          3 * fractionalWeight w' := by
        have hu' := hw'.2.2.2
        rw [Finset.sum_sub_distrib] at hu'
        have hfe : ∑ e ∈ offDiagSym2 (Fin (n - 1)), (edgeLoad w' e : ℝ) = 3 * fractionalWeight w' := by
          rw [← fractionalEdgeSize_eq_three_mul_weight (fun T hT ↦ (hw'.1 T hT).1)]
          unfold fractionalEdgeSize
          refine Finset.sum_subset (subset_univ _) fun e _ hnot ↦ ?_
          rw [mem_offDiagSym2_iff, not_not] at hnot
          have hle0 := hw'.2.1 e
          simp only [φ', if_pos hnot] at hle0
          linarith [NNReal.coe_nonneg (edgeLoad w' e)]
        linarith
      have hφ'_low : (G.edgeFinset.card : ℝ) - (d : ℝ) - ((d - α : ℕ) : ℝ) / 2 ≤
          ∑ e ∈ offDiagSym2 (Fin (n - 1)), φ' e := by
        -- Each edge of G not incident to u (# = #G.edgeFinset - d) lies in offDiagSym2 (Fin (n-1)) with φ' = 1 or 1/2 (1/2 only on cycEdges, card = d - α)!
        let E_non_u := G.edgeFinset.filter (fun e ↦ u ∉ e)
        have hEnon_card : E_non_u.card + d = G.edgeFinset.card := by
          rw [← Finset.card_filter_add_card_filter_not (fun e ↦ u ∉ e) (s := G.edgeFinset)]
          congr 1
          have hEqInc : G.edgeFinset.filter (fun e ↦ ¬ u ∉ e) =
              (G.neighborFinset u).image (fun v ↦ s(u, v)) := by
            ext e
            induction e using Sym2.ind with
            | _ v₁ v₂ =>
              simp only [mem_filter, mem_edgeFinset, mem_edgeSet, not_not, Sym2.mem_iff,
                mem_image, mem_neighborFinset, Sym2.eq_iff]
              constructor
              · rintro ⟨hadj, rfl | rfl⟩
                · exact ⟨v₂, hadj, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨v₁, hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
              · rintro ⟨v, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact ⟨hadj, Or.inl rfl⟩
                · exact ⟨hadj.symm, Or.inr rfl⟩
          rw [hEqInc, Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ by
            rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
          exact G.card_neighborFinset_eq_degree u
        let preE : Finset (Sym2 (Fin (n - 1))) :=
          (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ Sym2.map embV e ∈ G.edgeFinset)
        have hpreE_card : preE.card = E_non_u.card := by
          refine Finset.card_bij (fun e _ ↦ Sym2.map embV e)
            (fun e he ↦ ?_)
            (fun e₁ _ e₂ _ h ↦ Sym2.map.injective embV.injective h)
            (fun e he ↦ ?_)
          · simp only [preE, mem_filter] at he
            refine mem_filter.mpr ⟨he.2, ?_⟩
            induction e using Sym2.ind with
            | _ j₁ j₂ =>
              simp only [Sym2.map_pair_eq, Sym2.mem_iff, not_or]
              exact ⟨((mem_erase.mp (eV j₁).2).1).symm, ((mem_erase.mp (eV j₂).2).1).symm⟩
          · simp only [E_non_u, mem_filter, mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ v₁ v₂ =>
              simp only [Sym2.mem_iff, not_or] at he
              let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨he.2.1.symm, mem_univ _⟩⟩
              let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨he.2.2.symm, mem_univ _⟩⟩
              refine ⟨s(j₁, j₂), mem_filter.mpr ⟨?_, ?_⟩, by simp [embV, j₁, j₂]⟩
              · rw [mem_offDiagSym2_iff, Sym2.mk_isDiag_iff]
                intro hEq; exact he.1.ne (by have := congrArg embV hEq; simpa [embV, j₁, j₂] using this)
              · rw [mem_edgeFinset]; simpa [embV, j₁, j₂] using he.1
        have hsum_pre : ∑ e ∈ preE, φ' e ≤ ∑ e ∈ offDiagSym2 (Fin (n - 1)), φ' e :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ ↦ by
            dsimp [φ']; split_ifs <;> norm_num
        have heval_pre : (E_non_u.card : ℝ) - (cycEdges.card : ℝ) / 2 ≤ ∑ e ∈ preE, φ' e := by
          rw [← Finset.sum_filter_add_sum_filter_not preE (fun e ↦ Sym2.map embV e ∈ cycEdges)]
          have h1 : ∑ e ∈ preE.filter (fun e ↦ Sym2.map embV e ∈ cycEdges), φ' e =
              ((preE.filter (fun e ↦ Sym2.map embV e ∈ cycEdges)).card : ℝ) * (1 / 2 : ℝ) := by
            trans ∑ _e ∈ preE.filter (fun e ↦ Sym2.map embV e ∈ cycEdges), (1 / 2 : ℝ)
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              simp only [preE, mem_filter, mem_offDiagSym2_iff] at he
              simp [φ', he.1.1, he.1.2, he.2]
            · simp [nsmul_eq_mul]
          have h2 : ∑ e ∈ preE.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges), φ' e =
              ((preE.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges)).card : ℝ) := by
            trans ∑ _e ∈ preE.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges), (1 : ℝ)
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              simp only [preE, mem_filter, mem_offDiagSym2_iff] at he
              simp [φ', he.1.1, he.1.2, he.2]
            · simp
          rw [h1, h2]
          have htotP := Finset.card_filter_add_card_filter_not
            (fun e ↦ Sym2.map embV e ∈ cycEdges) (s := preE)
          have hle_cyc : (preE.filter (fun e ↦ Sym2.map embV e ∈ cycEdges)).card ≤ cycEdges.card :=
            Finset.card_le_card_of_injOn (Sym2.map embV)
              (fun _ he ↦ (mem_filter.mp he).2)
              (fun _ _ _ _ h ↦ Sym2.map.injective embV.injective h)
          have htotPR : ((preE.filter (fun e ↦ Sym2.map embV e ∈ cycEdges)).card : ℝ) +
              ((preE.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges)).card : ℝ) = (E_non_u.card : ℝ) := by
            rw [← hpreE_card]; exact_mod_cast htotP
          have hleR : ((preE.filter (fun e ↦ Sym2.map embV e ∈ cycEdges)).card : ℝ) ≤ (cycEdges.card : ℝ) := by
            exact_mod_cast hle_cyc
          linarith
        rw [hcycEdges_card] at heval_pre
        have hEnonR : (E_non_u.card : ℝ) = (G.edgeFinset.card : ℝ) - (d : ℝ) := by
          have : (E_non_u.card : ℝ) + (d : ℝ) = (G.edgeFinset.card : ℝ) := by exact_mod_cast hEnon_card
          linarith
        linarith
      -- Finish uncoveredWeight G w ≤ a!
      have hα_le_d : α ≤ d := by
        rw [← hα_card]; exact (card_le_univ _).trans (by simp)
      have huncov : uncoveredWeight G w = (G.edgeFinset.card : ℝ) - 3 * fractionalWeight w := by
        -- Use fractionalEdgeSize_eq_three_mul_weight hcard3_w
        unfold uncoveredWeight
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← fractionalEdgeSize_eq_three_mul_weight hcard3_w]
        congr 1
        unfold fractionalEdgeSize
        refine Finset.sum_subset (subset_univ _) fun e _ hnot ↦ ?_
        rw [mem_edgeFinset] at hnot
        -- Non-edges of G have edgeLoad w e = 0 because every T with w T ≠ 0 is a 3-clique of G
        have hsuppG : ∀ T, w T ≠ 0 → G.IsNClique 3 T := by
          intro T hT
          by_cases hwT : T ∈ wheelTris
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hwT
            rw [is3Clique_triple_iff]; exact ⟨hx_adj_u i, hx_adj_u _, (mem_filter.mp hi).2⟩
          · simp only [w, if_neg hwT, add_zero] at hT
            split_ifs at hT with huT
            obtain ⟨hc3, hpos'⟩ := hw'.1 _ hT
            have hmapT : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
              ext z; simp only [mem_map, mem_preimage]
              refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
              have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
              exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
            rw [← hmapT, isNClique_iff]
            refine ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, by rw [card_map]; exact hc3⟩
            obtain ⟨j₁, hj₁, rfl⟩ := mem_map.mp hv₁
            obtain ⟨j₂, hj₂, rfl⟩ := mem_map.mp hv₂
            have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg embV h)
            have hp := hpos' s(j₁, j₂) (mem_triangleEdges_iff.mpr ⟨hj_ne, hj₁, hj₂⟩)
            dsimp [φ'] at hp
            split_ifs at hp with h1 h2
            · linarith
            · exact mem_edgeFinset.mp h2
            · exact mem_edgeFinset.mp h2
            · linarith
        simp [edgeLoad_eq_zero_of_not_mem_edgeSet hsuppG hnot]
      rw [huncov, Nat.cast_sub hα_le] at h3w' ⊢
      rw [Nat.cast_sub hα_le_d] at hfw_ge hφ'_low
      linarith
  · -- Subcase d ∈ {0, 1, 2} (`n-four.tex` L447): direct degree <= 2 handling
    have hd_le2 : d ≤ 2 := by omega
    have hcodeg_le_miss : codeg G u ≤ numMissingEdges G := by
      let M_u := ((Finset.univ : Finset (Fin n)).filter (fun v ↦ Gᶜ.Adj u v)).image (fun v ↦ s(u, v))
      have hsub : M_u ⊆ Gᶜ.edgeFinset := by
        intro e he; obtain ⟨v, hv, rfl⟩ := mem_image.mp he; rw [mem_edgeFinset]; exact (mem_filter.mp hv).2
      have hc : M_u.card = codeg G u := by
        rw [Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
        rfl
      rw [← hc]
      exact (Finset.card_le_card hsub).trans (by unfold numMissingEdges; congr |> le_of_eq)
    have h3_sub_d_le_a : 3 - d ≤ a := by omega
    let Vrem := (Finset.univ : Finset (Fin n)).erase u
    let eV : Fin (n - 1) ≃ {v // v ∈ Vrem} :=
      (Vrem.equivFin.trans (finCongr (by simp [Vrem]))).symm
    let embV : Fin (n - 1) ↪ Fin n := ⟨fun j ↦ (eV j).1, fun j₁ j₂ h ↦ eV.injective (Subtype.ext h)⟩
    let GU : SimpleGraph (Fin (n - 1)) := G.comap embV
    -- Number of edges in G is #GU.edgeFinset + d
    have hEdges_split : GU.edgeFinset.card + d = G.edgeFinset.card := by
      let E_non_u := G.edgeFinset.filter (fun e ↦ u ∉ e)
      have h1 : E_non_u.card + d = G.edgeFinset.card := by
        rw [← Finset.card_filter_add_card_filter_not (fun e ↦ u ∉ e) (s := G.edgeFinset)]
        congr 1
        have hEqInc : G.edgeFinset.filter (fun e ↦ ¬ u ∉ e) =
            (G.neighborFinset u).image (fun v ↦ s(u, v)) := by
          ext e
          induction e using Sym2.ind with
          | _ v₁ v₂ =>
            simp only [mem_filter, mem_edgeFinset, mem_edgeSet, not_not, Sym2.mem_iff,
              mem_image, mem_neighborFinset, Sym2.eq_iff]
            constructor
            · rintro ⟨hadj, rfl | rfl⟩
              · exact ⟨v₂, hadj, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨v₁, hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
            · rintro ⟨v, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact ⟨hadj, Or.inl rfl⟩
              · exact ⟨hadj.symm, Or.inr rfl⟩
        rw [hEqInc, Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
        exact G.card_neighborFinset_eq_degree u
      have h2 : GU.edgeFinset.card = E_non_u.card := by
        refine Finset.card_bij (fun e _ ↦ Sym2.map embV e)
          (fun e he ↦ ?_)
          (fun e₁ _ e₂ _ h ↦ Sym2.map.injective embV.injective h)
          (fun e he ↦ ?_)
        · rw [mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ j₁ j₂ =>
            refine mem_filter.mpr ⟨mem_edgeFinset.mpr he, ?_⟩
            simp only [Sym2.map_pair_eq, Sym2.mem_iff, not_or]
            exact ⟨((mem_erase.mp (eV j₁).2).1).symm, ((mem_erase.mp (eV j₂).2).1).symm⟩
        · simp only [E_non_u, mem_filter, mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ v₁ v₂ =>
            simp only [Sym2.mem_iff, not_or] at he
            let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨he.2.1.symm, mem_univ _⟩⟩
            let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨he.2.2.symm, mem_univ _⟩⟩
            refine ⟨s(j₁, j₂), ?_, by simp [embV, j₁, j₂]⟩
            rw [mem_edgeFinset]; simpa [GU, embV, j₁, j₂] using he.1
      omega
    have hGU_miss_eq : numMissingEdges GU = d + a - 3 := by
      have s1 := card_edgeFinset_add_numMissingEdges G
      have s2 := card_edgeFinset_add_numMissingEdges GU
      rw [Fintype.card_fin] at s1 s2
      have hc : (n - 1).choose 2 + (n - 1) = n.choose 2 := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.choose_succ_succ, add_comm]
      omega
    by_cases ha2 : 2 ≤ a
    · -- d ≤ 2 and a ≥ 2: GU has ≤ 3 ≤ (n - 1) - 4 missing edges, so GU has an exact decomposition w'!
      have hGU_le : numMissingEdges GU ≤ (n - 1) - 4 + 0 := by omega
      obtain ⟨w', hw'⟩ := ih1 0 (Nat.zero_le _) GU hGU_le
      let w : Finset (Fin n) → ℝ≥0 := fun T ↦
        if u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0
      have hsupp : ∀ T, w T ≠ 0 → G.IsNClique 3 T := by
        intro T hT
        dsimp [w] at hT
        split_ifs at hT with huT
        have hcl' := hw'.1.1 _ hT
        have hmapT : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
          ext z; simp only [mem_map, mem_preimage]
          refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
          have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
          exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
        rw [← hmapT]
        exact hcl'.map
      have hpack : IsFractionalTrianglePacking G w := by
        refine ⟨hsupp, fun e ↦ ?_⟩
        induction e using Sym2.ind with
        | _ v₁ v₂ =>
          by_cases hu_inc : u = v₁ ∨ u = v₂ ∨ v₁ = v₂
          · unfold edgeLoad
            have hz : ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T, w T = 0 := by
              refine Finset.sum_eq_zero fun T hT ↦ ?_
              rw [mem_filter, mem_triangleEdges_iff] at hT
              rcases hu_inc with rfl | rfl | rfl
              · simp [w, hT.2.2.1]
              · simp [w, hT.2.2.2]
              · exact False.elim (hT.2.1 rfl)
            simp [hz]
          · push Not at hu_inc
            let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨hu_inc.1.symm, mem_univ _⟩⟩
            let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨hu_inc.2.1.symm, mem_univ _⟩⟩
            have hle : edgeLoad w s(v₁, v₂) ≤ edgeLoad w' s(j₁, j₂) := by
              unfold edgeLoad
              let S₁ := ((Finset.univ : Finset (Finset (Fin n))).filter
                (fun T ↦ s(v₁, v₂) ∈ triangleEdges T)).filter (fun T ↦ u ∉ T)
              have h1 : ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T, w T =
                  ∑ T ∈ S₁, w' (T.preimage embV (Set.injOn_of_injective embV.injective)) := by
                rw [Finset.sum_filter]
                symm
                rw [Finset.sum_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl fun T _ ↦ ?_
                by_cases hs : s(v₁, v₂) ∈ triangleEdges T <;> by_cases huT : u ∉ T <;> simp [w, hs, huT]
              rw [h1]
              refine Finset.sum_le_sum_of_injOn
                (fun T ↦ T.preimage embV (Set.injOn_of_injective embV.injective))
                (fun T hT ↦ ?_)
                (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
                (fun _ _ _ ↦ le_rfl)
                (fun _ _ ↦ zero_le _)
              · simp only [S₁, mem_filter, mem_univ, true_and, mem_triangleEdges_iff] at hT ⊢
                refine ⟨fun h ↦ hu_inc.2.2 (by have := congrArg embV h; simpa [embV, j₁, j₂] using this), ?_, ?_⟩
                · simp [mem_preimage, embV, j₁, hT.1.2.1]
                · simp [mem_preimage, embV, j₂, hT.1.2.2]
              · simp only [S₁, mem_filter] at hT₁ hT₂
                have hmap_eq : ∀ T : Finset (Fin n), u ∉ T →
                    (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
                  intro T huT
                  ext z; simp only [mem_map, mem_preimage]
                  refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
                  have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
                  exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
                rw [← hmap_eq T₁ hT₁.2, ← hmap_eq T₂ hT₂.2, hEq]
            exact hle.trans (hw'.1.2 _)
      refine ⟨w, hpack, ?_, ?_⟩
      · intro T; dsimp [w]; split_ifs <;> [exact hw'.2.1 _; norm_num]
      · rw [uncoveredWeight_eq_card_sub_three_mul hpack]
        have hfw : fractionalWeight w' ≤ fractionalWeight w := by
          unfold fractionalWeight
          refine Finset.sum_le_sum_of_injOn (fun S ↦ S.map embV)
            (fun _ _ ↦ mem_univ _)
            (fun S₁ _ S₂ _ h ↦ Finset.map_injective embV h)
            (fun S _ _ ↦ ?_)
            (fun _ _ ↦ NNReal.coe_nonneg _)
          have hu_not : u ∉ S.map embV := by
            simp only [mem_map, not_exists, not_and]
            intro j _ hEq; exact (mem_erase.mp (eV j).2).1 hEq
          dsimp [w]
          rw [if_pos hu_not]
          have hpre : (S.map embV).preimage embV (Set.injOn_of_injective embV.injective) = S := by
            ext j; simp [embV.injective.eq_iff]
          rw [hpre]
        have hu0 := hw'.2.2
        rw [uncoveredWeight_eq_card_sub_three_mul hw'.1] at hu0
        have hEdR : (GU.edgeFinset.card : ℝ) + (d : ℝ) = (G.edgeFinset.card : ℝ) := by
          exact_mod_cast hEdges_split
        have hd_le_a : (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show d ≤ a by omega)
        linarith
    · -- Remaining subcase: d = 2 and a = 1 (n-four.tex L447 final sentence)!
      have hd2 : d = 2 := by omega
      have ha1 : a = 1 := by omega
      have hGU0 : numMissingEdges GU = 0 := by omega
      -- GU is complete (0 missing edges), and N_G(u) = {v₁, v₂} is an edge in G!
      have hcardN : (G.neighborFinset u).card = 2 := by
        rw [G.card_neighborFinset_eq_degree u]; exact hd2
      obtain ⟨v₁, v₂, hv12, hN_eq⟩ := Finset.card_eq_two.mp hcardN
      have hv1_adj_u : G.Adj u v₁ := mem_neighborFinset.mp (by rw [hN_eq]; simp)
      have hv2_adj_u : G.Adj u v₂ := mem_neighborFinset.mp (by rw [hN_eq]; simp)
      let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨hv1_adj_u.ne.symm, mem_univ _⟩⟩
      let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨hv2_adj_u.ne.symm, mem_univ _⟩⟩
      have hj12 : j₁ ≠ j₂ := fun h ↦ hv12 (by have := congrArg embV h; simpa [embV, j₁, j₂] using this)
      have hv12_adj : G.Adj v₁ v₂ := by
        have hGU_adj : GU.Adj j₁ j₂ := by
          by_contra hnot
          have hmem : s(j₁, j₂) ∈ GUᶜ.edgeFinset := by
            rw [mem_edgeFinset]; exact ⟨hj12, hnot⟩
          have hpos : 0 < numMissingEdges GU := Finset.card_pos.mpr ⟨s(j₁, j₂), hmem⟩
          omega
        simpa [GU, embV, j₁, j₂] using hGU_adj
      -- Give s(j₁, j₂) weight 1/2 and all other off-diagonal edges of Fin (n-1) weight 1
      let φ' : Sym2 (Fin (n - 1)) → ℝ := fun e ↦
        if e.IsDiag then 0 else if e = s(j₁, j₂) then (1 / 2 : ℝ) else 1
      have he₀_off : s(j₁, j₂) ∈ offDiagSym2 (Fin (n - 1)) := by
        rw [mem_offDiagSym2_iff, Sym2.mk_isDiag_iff]; exact hj12
      have hsum_miss : ∑ e ∈ offDiagSym2 (Fin (n - 1)), (1 - φ' e) = (1 / 2 : ℝ) := by
        rw [← Finset.add_sum_erase (offDiagSym2 (Fin (n - 1))) (fun e ↦ 1 - φ' e) he₀_off]
        have hz : ∑ e ∈ (offDiagSym2 (Fin (n - 1))).erase s(j₁, j₂), (1 - φ' e) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          rw [mem_erase, mem_offDiagSym2_iff] at he
          simp [φ', he.2, he.1]
        rw [hz, add_zero]
        have hnd : ¬ s(j₁, j₂).IsDiag := mem_offDiagSym2_iff.mp he₀_off
        simp [φ', hnd]; norm_num
      have hmiss_le : ∑ e ∈ offDiagSym2 (Fin (n - 1)), (1 - φ' e) ≤ (((n - 1) - 4 + 0 : ℕ) : ℝ) := by
        rw [hsum_miss]
        have : (1 : ℝ) ≤ (((n - 1) - 4 + 0 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (n - 1) - 4 + 0 by omega)
        linarith
      obtain ⟨w', hw'⟩ := lem_integer_to_fractional (ih1 0 (Nat.zero_le _)) φ'
        (fun e he ↦ by simp [φ', he])
        (fun e ↦ by dsimp [φ']; split_ifs <;> constructor <;> norm_num)
        hmiss_le
      let T₀ : Finset (Fin n) := {u, v₁, v₂}
      let w : Finset (Fin n) → ℝ≥0 := fun T ↦
        (if u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0) +
        (if T = T₀ then ((1 : ℝ≥0) / 2) else 0)
      have hsupp : ∀ T, w T ≠ 0 → G.IsNClique 3 T := by
        intro T hT
        by_cases hEq : T = T₀
        · subst hEq; rw [is3Clique_triple_iff]; exact ⟨hv1_adj_u, hv2_adj_u, hv12_adj⟩
        · simp only [w, if_neg hEq, add_zero] at hT
          split_ifs at hT with huT
          obtain ⟨hc3, _⟩ := hw'.1 _ hT
          have hmapT : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
            ext z; simp only [mem_map, mem_preimage]
            refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
            have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
            exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
          rw [← hmapT, isNClique_iff]
          refine ⟨fun x₁ hx₁ x₂ hx₂ hne ↦ ?_, by rw [card_map]; exact hc3⟩
          obtain ⟨k₁, _, rfl⟩ := mem_map.mp hx₁
          obtain ⟨k₂, _, rfl⟩ := mem_map.mp hx₂
          have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg embV h)
          have hGU_k : GU.Adj k₁ k₂ := by
            by_contra hnot
            have hm : s(k₁, k₂) ∈ GUᶜ.edgeFinset := by
              rw [mem_edgeFinset]; exact ⟨hk_ne, hnot⟩
            have hpos : 0 < numMissingEdges GU := Finset.card_pos.mpr ⟨s(k₁, k₂), hm⟩
            omega
          exact hGU_k
      have hpack : IsFractionalTrianglePacking G w := by
        refine ⟨hsupp, fun e ↦ ?_⟩
        induction e using Sym2.ind with
        | _ x₁ x₂ =>
          by_cases hdiag_x : x₁ = x₂
          · subst hdiag_x
            unfold edgeLoad
            have hz : ∑ T : Finset (Fin n) with s(x₁, x₁) ∈ triangleEdges T, w T = 0 := by
              refine Finset.sum_eq_zero fun T hT ↦ ?_
              rw [mem_filter, mem_triangleEdges_iff] at hT
              exact False.elim (hT.2.1 rfl)
            simp [hz]
          · by_cases hu_inc : u = x₁ ∨ u = x₂
            · unfold edgeLoad
              have hle : ∑ T : Finset (Fin n) with s(x₁, x₂) ∈ triangleEdges T, w T ≤ (1 : ℝ≥0) / 2 := by
                calc
                  ∑ T : Finset (Fin n) with s(x₁, x₂) ∈ triangleEdges T, w T
                    ≤ ∑ T : Finset (Fin n), (if T = T₀ then ((1 : ℝ≥0) / 2) else 0) := by
                      rw [Finset.sum_filter]
                      refine Finset.sum_le_sum fun T _ ↦ ?_
                      by_cases hs : s(x₁, x₂) ∈ triangleEdges T
                      · rw [if_pos hs]
                        have huT : u ∈ T := by
                          rw [mem_triangleEdges_iff] at hs
                          rcases hu_inc with rfl | rfl <;> [exact hs.2.1; exact hs.2.2]
                        simp [w, huT]
                      · simp [hs]
                  _ = (1 : ℝ≥0) / 2 := by simp
              exact hle.trans (by norm_num)
            · push Not at hu_inc
              let k₁ := eV.symm ⟨x₁, mem_erase.mpr ⟨hu_inc.1.symm, mem_univ _⟩⟩
              let k₂ := eV.symm ⟨x₂, mem_erase.mpr ⟨hu_inc.2.symm, mem_univ _⟩⟩
              have hk_ne : k₁ ≠ k₂ := fun h ↦ hdiag_x (by have := congrArg embV h; simpa [embV, k₁, k₂] using this)
              have hload_le : (edgeLoad w s(x₁, x₂) : ℝ) ≤
                  (edgeLoad w' s(k₁, k₂) : ℝ) + if s(k₁, k₂) = s(j₁, j₂) then (1 / 2 : ℝ) else 0 := by
                unfold edgeLoad
                push_cast
                simp only [w, NNReal.coe_add]
                rw [Finset.sum_add_distrib]
                refine add_le_add ?_ ?_
                · let S₁ := ((Finset.univ : Finset (Finset (Fin n))).filter
                    (fun T ↦ s(x₁, x₂) ∈ triangleEdges T)).filter (fun T ↦ u ∉ T)
                  have h1 : ∑ T : Finset (Fin n) with s(x₁, x₂) ∈ triangleEdges T,
                      ((if u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0 : ℝ≥0) : ℝ) =
                      ∑ T ∈ S₁, (w' (T.preimage embV (Set.injOn_of_injective embV.injective)) : ℝ) := by
                    rw [Finset.sum_filter]
                    symm
                    rw [Finset.sum_filter, Finset.sum_filter]
                    refine Finset.sum_congr rfl fun T _ ↦ ?_
                    by_cases hs : s(x₁, x₂) ∈ triangleEdges T <;> by_cases huT : u ∉ T <;> simp [hs, huT]
                  rw [h1]
                  refine Finset.sum_le_sum_of_injOn
                    (fun T ↦ T.preimage embV (Set.injOn_of_injective embV.injective))
                    (fun T hT ↦ ?_)
                    (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
                    (fun _ _ _ ↦ le_rfl)
                    (fun _ _ ↦ NNReal.coe_nonneg _)
                  · simp only [S₁, mem_filter, mem_univ, true_and, mem_triangleEdges_iff] at hT ⊢
                    exact ⟨hk_ne, by simp [mem_preimage, embV, k₁, hT.1.2.1],
                      by simp [mem_preimage, embV, k₂, hT.1.2.2]⟩
                  · simp only [S₁, mem_filter] at hT₁ hT₂
                    have hmap_eq : ∀ T : Finset (Fin n), u ∉ T →
                        (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
                      intro T huT
                      ext z; simp only [mem_map, mem_preimage]
                      refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
                      have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
                      exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
                    rw [← hmap_eq T₁ hT₁.2, ← hmap_eq T₂ hT₂.2, hEq]
                · by_cases hEqK : s(k₁, k₂) = s(j₁, j₂)
                  · rw [if_pos hEqK]
                    calc
                      ∑ T : Finset (Fin n) with s(x₁, x₂) ∈ triangleEdges T,
                          ((if T = T₀ then ((1 : ℝ≥0) / 2) else 0 : ℝ≥0) : ℝ)
                        ≤ ∑ T : Finset (Fin n), (if T = T₀ then (1 / 2 : ℝ) else 0) := by
                          rw [Finset.sum_filter]
                          refine Finset.sum_le_sum fun T _ ↦ ?_
                          split_ifs <;> norm_num
                      _ = 1 / 2 := by simp
                  · rw [if_neg hEqK]
                    refine le_of_eq (Finset.sum_eq_zero fun T hT ↦ ?_)
                    rw [mem_filter, mem_triangleEdges_iff] at hT
                    have hneT₀ : T ≠ T₀ := by
                      intro hEqT
                      subst hEqT
                      apply hEqK
                      simp only [T₀, mem_insert, mem_singleton] at hT
                      have a1 := hT.2.2.1.resolve_left hu_inc.1.symm
                      have a2 := hT.2.2.2.resolve_left hu_inc.2.symm
                      rw [Sym2.eq_iff]
                      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
                      · exact False.elim (hdiag_x rfl)
                      · left; simp [k₁, k₂, j₁, j₂]
                      · right; simp [k₁, k₂, j₁, j₂]
                      · exact False.elim (hdiag_x rfl)
                    simp [hneT₀]
              have hb' := hw'.2.1 s(k₁, k₂)
              have hnd_k : ¬ s(k₁, k₂).IsDiag := Sym2.mk_isDiag_iff.not.mpr hk_ne
              dsimp [φ'] at hb'
              rw [if_neg hnd_k] at hb'
              have h1R : (edgeLoad w s(x₁, x₂) : ℝ) ≤ 1 := by
                split_ifs at hb' with hEqK
                · rw [if_pos hEqK] at hload_le; linarith
                · rw [if_neg hEqK] at hload_le; linarith
              exact_mod_cast h1R
      refine ⟨w, hpack, ?_, ?_⟩
      · intro T
        dsimp [w]; push_cast
        by_cases huT : u ∉ T
        · have hneT₀ : T ≠ T₀ := fun h ↦ huT (h ▸ by simp [T₀])
          simp [huT, hneT₀, hw'.2.2.1]
        · simp only [if_neg huT, NNReal.coe_zero, zero_add]
          split_ifs <;> norm_num
      · rw [uncoveredWeight_eq_card_sub_three_mul hpack, ha1, Nat.cast_one]
        have hfw : fractionalWeight w' + (1 / 2 : ℝ) ≤ fractionalWeight w := by
          unfold fractionalWeight
          simp only [w, NNReal.coe_add]
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum_of_injOn (fun S ↦ S.map embV)
              (fun _ _ ↦ mem_univ _)
              (fun S₁ _ S₂ _ h ↦ Finset.map_injective embV h)
              (fun S _ _ ↦ ?_)
              (fun _ _ ↦ NNReal.coe_nonneg _)
            have hu_not : u ∉ S.map embV := by
              simp only [mem_map, not_exists, not_and]
              intro j _ hEq; exact (mem_erase.mp (eV j).2).1 hEq
            rw [if_pos hu_not]
            have hpre : (S.map embV).preimage embV (Set.injOn_of_injective embV.injective) = S := by
              ext j; simp [embV.injective.eq_iff]
            rw [hpre]
          · have hite : ∀ T : Finset (Fin n),
                ((if T = T₀ then ((1 : ℝ≥0) / 2) else 0 : ℝ≥0) : ℝ) =
                if T = T₀ then (1 / 2 : ℝ) else 0 := fun T ↦ by split_ifs <;> push_cast <;> rfl
            simp_rw [hite]
            simp
        have hu' := hw'.2.2.2
        rw [Finset.sum_sub_distrib] at hu'
        have hfe : ∑ e ∈ offDiagSym2 (Fin (n - 1)), (edgeLoad w' e : ℝ) = 3 * fractionalWeight w' := by
          rw [← fractionalEdgeSize_eq_three_mul_weight (fun T hT ↦ (hw'.1 T hT).1)]
          unfold fractionalEdgeSize
          refine Finset.sum_subset (subset_univ _) fun e _ hnot ↦ ?_
          rw [mem_offDiagSym2_iff, not_not] at hnot
          have hle0 := hw'.2.1 e
          simp only [φ', if_pos hnot] at hle0
          linarith [NNReal.coe_nonneg (edgeLoad w' e)]
        have htot_φ' : ∑ e ∈ offDiagSym2 (Fin (n - 1)), φ' e = (GU.edgeFinset.card : ℝ) - (1 / 2 : ℝ) := by
          have hGU_card : GU.edgeFinset.card = (offDiagSym2 (Fin (n - 1))).card := by
            have s2 := card_edgeFinset_add_numMissingEdges GU
            rw [hGU0, add_zero, Fintype.card_fin, ← card_offDiagSym2 (V := Fin (n - 1))] at s2
            exact s2
          have hadd : ∑ e ∈ offDiagSym2 (Fin (n - 1)), (1 - φ' e) +
              ∑ e ∈ offDiagSym2 (Fin (n - 1)), φ' e = ((offDiagSym2 (Fin (n - 1))).card : ℝ) := by
            rw [← Finset.sum_add_distrib]
            trans ∑ _e ∈ offDiagSym2 (Fin (n - 1)), (1 : ℝ)
            · refine Finset.sum_congr rfl fun _ _ ↦ sub_add_cancel _ _
            · simp
          rw [hsum_miss, ← hGU_card] at hadd
          linarith
        have hEdR : (GU.edgeFinset.card : ℝ) + 2 = (G.edgeFinset.card : ℝ) := by
          rw [hd2] at hEdges_split; exact_mod_cast hEdges_split
        linarith

/-- Reusable pushforward of a triangle weighting `w' : Finset (Fin m) → ℝ≥0` along any vertex
embedding `emb : Fin m ↪ Fin n`. -/
def pushPacking {m n : ℕ} (emb : Fin m ↪ Fin n) (w' : Finset (Fin m) → ℝ≥0) :
    Finset (Fin n) → ℝ≥0 := fun T ↦
  if T ⊆ Finset.univ.image emb then
    w' (T.preimage emb (Set.injOn_of_injective emb.injective))
  else 0

lemma pushPacking_le {m n : ℕ} (emb : Fin m ↪ Fin n) {w' : Finset (Fin m) → ℝ≥0} {β : ℝ}
    (hβ : ∀ S : Finset (Fin m), (w' S : ℝ) ≤ β) (hβ0 : 0 ≤ β) (T : Finset (Fin n)) :
    (pushPacking emb w' T : ℝ) ≤ β := by
  dsimp [pushPacking]; split_ifs <;> [exact hβ _; exact_mod_cast hβ0]

lemma pushPacking_zero_of_notMem_image {m n : ℕ} (emb : Fin m ↪ Fin n)
    (w' : Finset (Fin m) → ℝ≥0) {T : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ T) (hnot : v ∉ Finset.univ.image emb) :
    pushPacking emb w' T = 0 := by
  dsimp [pushPacking]
  rw [if_neg (fun hsub ↦ hnot (hsub hv))]

lemma pushPacking_edgeLoad_map {m n : ℕ} (emb : Fin m ↪ Fin n) (w' : Finset (Fin m) → ℝ≥0)
    (j₁ j₂ : Fin m) :
    edgeLoad (pushPacking emb w') s(emb j₁, emb j₂) = edgeLoad w' s(j₁, j₂) := by
  by_cases hjj : j₁ = j₂
  · subst hjj
    unfold edgeLoad
    have z1 : ∑ T : Finset (Fin n) with s(emb j₁, emb j₁) ∈ triangleEdges T,
        pushPacking emb w' T = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [mem_filter, mem_triangleEdges_iff] at hT; exact False.elim (hT.2.1 rfl)
    have z2 : ∑ S : Finset (Fin m) with s(j₁, j₁) ∈ triangleEdges S, w' S = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [mem_filter, mem_triangleEdges_iff] at hS; exact False.elim (hS.2.1 rfl)
    rw [z1, z2]
  · unfold edgeLoad
    let LHS := ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun T ↦ s(emb j₁, emb j₂) ∈ triangleEdges T)).filter
      (fun T ↦ T ⊆ Finset.univ.image emb)
    have hL : ∑ T : Finset (Fin n) with s(emb j₁, emb j₂) ∈ triangleEdges T, pushPacking emb w' T =
        ∑ T ∈ LHS, w' (T.preimage emb (Set.injOn_of_injective emb.injective)) := by
      rw [Finset.sum_filter]; symm; rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases h1 : s(emb j₁, emb j₂) ∈ triangleEdges T <;>
        by_cases h2 : T ⊆ Finset.univ.image emb <;> simp [pushPacking, h1, h2]
    rw [hL]
    refine Finset.sum_bij
      (fun T _ ↦ T.preimage emb (Set.injOn_of_injective emb.injective))
      (fun T hT ↦ ?_)
      (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
      (fun S hS ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [LHS, mem_filter, mem_univ, true_and, mem_triangleEdges_iff] at hT ⊢
      exact ⟨hjj, mem_preimage.mpr hT.1.2.1, mem_preimage.mpr hT.1.2.2⟩
    · simp only [LHS, mem_filter] at hT₁ hT₂
      have hmap_eq : ∀ T : Finset (Fin n), T ⊆ Finset.univ.image emb →
          (T.preimage emb (Set.injOn_of_injective emb.injective)).map emb = T := by
        intro T hsub; ext x; simp only [mem_map, mem_preimage]
        refine ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hx ↦ ?_⟩
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hsub hx); exact ⟨k, hx, rfl⟩
      rw [← hmap_eq T₁ hT₁.2, ← hmap_eq T₂ hT₂.2, hEq]
    · rw [mem_filter, mem_triangleEdges_iff] at hS
      refine ⟨S.map emb, ?_, by ext k; simp [emb.injective.eq_iff]⟩
      simp only [LHS, mem_filter, mem_univ, true_and, mem_triangleEdges_iff]
      refine ⟨⟨fun h ↦ hjj (emb.injective h), mem_map_of_mem _ hS.2.2.1,
        mem_map_of_mem _ hS.2.2.2⟩, fun x hx ↦ ?_⟩
      obtain ⟨k, _, rfl⟩ := mem_map.mp hx
      exact mem_image_of_mem _ (mem_univ _)

lemma pushPacking_edgeLoad_outside {m n : ℕ} (emb : Fin m ↪ Fin n) (w' : Finset (Fin m) → ℝ≥0)
    {v₁ v₂ : Fin n} (hnot : v₁ ∉ Finset.univ.image emb ∨ v₂ ∉ Finset.univ.image emb) :
    edgeLoad (pushPacking emb w') s(v₁, v₂) = 0 := by
  unfold edgeLoad
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  rw [mem_filter, mem_triangleEdges_iff] at hT
  rcases hnot with h1 | h2
  · exact pushPacking_zero_of_notMem_image emb w' hT.2.2.1 h1
  · exact pushPacking_zero_of_notMem_image emb w' hT.2.2.2 h2

/-- **Case 2 Helper (`claim:m-two-matching-var`, `n-four.tex` L456–L474)**:
When $n \ge 14$, $a \le 4$, $\mathrm{missing}(G) = n - 4 + a$, $\forall u,\; 3 \operatorname{codeg}(u) \le n + a$,
and $m = |Z| \le 3$, the sets $K = \{u \mid \operatorname{codeg}(u) \ge 3\}$ and
$L = \{u \mid \operatorname{codeg}(u) = 2\}$ satisfy $m + 3 \le 2 |K| + |L|$. -/
lemma claim_case2_matching_var {n a : ℕ} (hn : (12 ≤ n ∧ 2 ≤ a) ∨ 13 ≤ n) (ha : a ≤ 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (hmax : ∀ u : Fin n, 3 * codeg G u ≤ n + a) :
    let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
    let K := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 3 ≤ codeg G u)
    let L := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 2)
    Z.card ≤ 3 → Z.card + 3 ≤ 2 * K.card + L.card := by
  intro Z K L hm3
  by_contra! hlt
  let M1 := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 1)
  have hpart : Z.card + M1.card + L.card + K.card = n := by
    have hsum1 : ∑ u : Fin n, (1 : ℕ) = n := by simp
    rw [← hsum1]
    symm
    calc
      ∑ u : Fin n, (1 : ℕ) =
          ∑ u : Fin n, ((if codeg G u = 0 then 1 else 0) +
                        (if codeg G u = 1 then 1 else 0) +
                        (if codeg G u = 2 then 1 else 0) +
                        (if 3 ≤ codeg G u then 1 else 0)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases h0 : codeg G u = 0 <;> by_cases h1 : codeg G u = 1 <;>
          by_cases h2 : codeg G u = 2 <;> by_cases h3 : 3 ≤ codeg G u <;> simp_all <;> omega
      _ = Z.card + M1.card + L.card + K.card := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_const_zero, add_zero, Z, M1, L, K]
  have hsum3 : 6 * (n - 4 + a) ≤ K.card * (n + a) + 6 * L.card + 3 * M1.card := by
    have h2m := sum_codeg_eq_two_mul_numMissingEdges G
    rw [hmiss] at h2m
    calc
      6 * (n - 4 + a) = 3 * ∑ u : Fin n, codeg G u := by omega
      _ = ∑ u : Fin n, 3 * codeg G u := by rw [Finset.mul_sum]
      _ ≤ ∑ u : Fin n,
            (if 3 ≤ codeg G u then (n + a)
             else if codeg G u = 2 then 6
             else if codeg G u = 1 then 3 else 0) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases h3 : 3 ≤ codeg G u
          · simp [h3, hmax u]
          · by_cases h2 : codeg G u = 2
            · simp [h3, h2]
            · by_cases h1 : codeg G u = 1
              · simp [h3, h2, h1]
              · have h0 : codeg G u = 0 := by omega
                simp [h3, h2, h1, h0]
      _ = K.card * (n + a) + 6 * L.card + 3 * M1.card := by
          have hsplit : ∀ u : Fin n,
              (if 3 ≤ codeg G u then (n + a)
               else if codeg G u = 2 then 6
               else if codeg G u = 1 then 3 else 0) =
              (if 3 ≤ codeg G u then (n + a) else 0) +
              (if codeg G u = 2 then 6 else 0) +
              (if codeg G u = 1 then 3 else 0) := by
            intro u
            by_cases h3 : 3 ≤ codeg G u <;> by_cases h2 : codeg G u = 2 <;>
              by_cases h1 : codeg G u = 1 <;> simp_all <;> omega
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
            Finset.sum_const_zero, add_zero, K, L, M1]
          ring
  have hk_le2 : K.card ≤ 2 := by omega
  rcases (show K.card = 0 ∨ K.card = 1 ∨ K.card = 2 by omega) with hk | hk | hk <;>
    { rw [hk] at hsum3 hpart hlt; omega }

/-- Combinatorial matching selector for Case 2 (`n-four.tex` L476–L478):
Given disjoint sets `Z, K, L` with `Z.card ≤ 3` and `Z.card + 3 ≤ 2 * K.card + L.card`, produces two
injections `μ₁, μ₂ : {z // z ∈ Z} → Fin n` into `K ∪ L` such that `μ₁ z ≠ μ₂ z` for all `z`, and
every `u ∈ L` is hit at most once in total across `μ₁` and `μ₂`. -/
lemma exists_case2_disjoint_injections {n : ℕ} (Z K L : Finset (Fin n))
    (hZK : Disjoint Z K) (hZL : Disjoint Z L) (hKL : Disjoint K L)
    (hm3 : Z.card ≤ 3) (hvar : Z.card + 3 ≤ 2 * K.card + L.card) :
    ∃ (μ₁ μ₂ : {z // z ∈ Z} → Fin n),
      Function.Injective μ₁ ∧
      Function.Injective μ₂ ∧
      (∀ z, μ₁ z ∈ K ∪ L) ∧
      (∀ z, μ₂ z ∈ K ∪ L) ∧
      (∀ z, μ₁ z ≠ μ₂ z) ∧
      (∀ z₁ z₂, μ₁ z₁ = μ₂ z₂ → μ₁ z₁ ∈ K) := by
  classical
  let m := Z.card
  let eZ : {z // z ∈ Z} ≃ Fin m := Z.equivFin
  let eK : Fin K.card ≃ {u // u ∈ K} := K.equivFin.symm
  let eL : Fin L.card ≃ {u // u ∈ L} := L.equivFin.symm
  have hKL_ne : ∀ (a : Fin K.card) (b : Fin L.card), (eK a).1 ≠ (eL b).1 := fun a b h ↦
    Finset.disjoint_left.mp hKL (eK a).2 (h ▸ (eL b).2)
  by_cases hKm : m ≤ K.card
  · by_cases hK2 : 2 ≤ K.card
    · let f₁ : Fin m → Fin n := fun i ↦ (eK ⟨i.val, by omega⟩).1
      let f₂ : Fin m → Fin n := fun i ↦ (eK ⟨(i.val + 1) % K.card, Nat.mod_lt _ (by omega)⟩).1
      refine ⟨f₁ ∘ eZ, f₂ ∘ eZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z₁ z₂ h
        have hi := Subtype.ext_iff.mpr h |> eK.injective |> congrArg Fin.val
        exact eZ.injective (Fin.ext hi)
      · intro z₁ z₂ h
        have hi : ((eZ z₁).val + 1) % K.card = ((eZ z₂).val + 1) % K.card :=
          Subtype.ext_iff.mpr h |> eK.injective |> congrArg Fin.val
        have h1lt : (eZ z₁).val < K.card := by have := (eZ z₁).isLt; omega
        have h2lt : (eZ z₂).val < K.card := by have := (eZ z₂).isLt; omega
        by_cases c1 : (eZ z₁).val + 1 = K.card <;> by_cases c2 : (eZ z₂).val + 1 = K.card
        · exact eZ.injective (Fin.ext (by omega))
        · rw [c1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hi; omega
        · rw [c2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hi; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hi
          exact eZ.injective (Fin.ext (by omega))
      · intro z; exact mem_union_left _ (eK _).2
      · intro z; exact mem_union_left _ (eK _).2
      · intro z h
        have hi : (eZ z).val = ((eZ z).val + 1) % K.card :=
          Subtype.ext_iff.mpr h |> eK.injective |> congrArg Fin.val
        by_cases c : (eZ z).val + 1 = K.card
        · rw [c, Nat.mod_self] at hi; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hi; omega
      · intro z₁ _ _; exact (eK _).2
    · by_cases hm0 : m = 0
      · refine ⟨fun z ↦ False.elim (Nat.not_lt_zero _ (hm0 ▸ (eZ z).isLt)),
                fun z ↦ False.elim (Nat.not_lt_zero _ (hm0 ▸ (eZ z).isLt)),
                ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          intro z <;> exact False.elim (Nat.not_lt_zero _ (hm0 ▸ (eZ z).isLt))
      · have hm1 : m = 1 := by omega
        have hK1 : K.card = 1 := by omega
        have hL2 : 2 ≤ L.card := by omega
        refine ⟨fun _ ↦ (eK ⟨0, by omega⟩).1, fun _ ↦ (eL ⟨0, by omega⟩).1,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro z₁ z₂ _; apply eZ.injective; ext; have := (eZ z₁).isLt; have := (eZ z₂).isLt; omega
        · intro z₁ z₂ _; apply eZ.injective; ext; have := (eZ z₁).isLt; have := (eZ z₂).isLt; omega
        · intro _; exact mem_union_left _ (eK _).2
        · intro _; exact mem_union_right _ (eL _).2
        · intro _ h; exact hKL_ne _ _ h
        · intro _ _ h; exact False.elim (hKL_ne _ _ h)
  · by_cases hK0 : K.card = 0
    · have hL2m : 2 * m ≤ L.card := by omega
      let f₁ : Fin m → Fin n := fun i ↦ (eL ⟨i.val, by omega⟩).1
      let f₂ : Fin m → Fin n := fun i ↦ (eL ⟨m + i.val, by omega⟩).1
      refine ⟨f₁ ∘ eZ, f₂ ∘ eZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z₁ z₂ h
        have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val
        exact eZ.injective (Fin.ext hi)
      · intro z₁ z₂ h
        have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val
        exact eZ.injective (Fin.ext (by omega))
      · intro _; exact mem_union_right _ (eL _).2
      · intro _; exact mem_union_right _ (eL _).2
      · intro z h
        have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val
        have := (eZ z).isLt; omega
      · intro z₁ z₂ h
        have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val
        have := (eZ z₁).isLt; omega
    · by_cases hK1 : K.card = 1
      · have hm23 : 2 ≤ m ∧ m ≤ 3 := by omega
        have hLm1 : m + 1 ≤ L.card := by omega
        let f₁ : Fin m → Fin n := fun i ↦
          if h0 : i.val = 0 then (eK ⟨0, by omega⟩).1 else (eL ⟨i.val - 1, by omega⟩).1
        let f₂ : Fin m → Fin n := fun i ↦
          if i.val = 0 then (eL ⟨m - 1, by omega⟩).1
          else if i.val = 1 then (eK ⟨0, by omega⟩).1
          else (eL ⟨m, by omega⟩).1
        refine ⟨f₁ ∘ eZ, f₂ ∘ eZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro z₁ z₂ h
          dsimp [f₁] at h
          by_cases c1 : (eZ z₁).val = 0 <;> by_cases c2 : (eZ z₂).val = 0
          · exact eZ.injective (Fin.ext (c1.trans c2.symm))
          · simp only [dif_pos c1, dif_neg c2] at h; exact False.elim (hKL_ne _ _ h)
          · simp only [dif_neg c1, dif_pos c2] at h; exact False.elim (hKL_ne _ _ h.symm)
          · simp only [dif_neg c1, dif_neg c2] at h
            have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val
            exact eZ.injective (Fin.ext (by omega))
        · intro z₁ z₂ h
          dsimp [f₂] at h
          have l1 := (eZ z₁).isLt; have l2 := (eZ z₂).isLt
          rcases (show (eZ z₁).val = 0 ∨ (eZ z₁).val = 1 ∨ (eZ z₁).val = 2 by omega) with a1 | a1 | a1 <;>
            rcases (show (eZ z₂).val = 0 ∨ (eZ z₂).val = 1 ∨ (eZ z₂).val = 2 by omega) with a2 | a2 | a2
          all_goals simp only [a1, a2] at h
          all_goals try exact eZ.injective (Fin.ext (a1.trans a2.symm))
          all_goals try exact False.elim (hKL_ne _ _ h)
          all_goals try exact False.elim (hKL_ne _ _ h.symm)
          all_goals (have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val; omega)
        · intro z; dsimp [f₁]; split_ifs <;> [exact mem_union_left _ (eK _).2; exact mem_union_right _ (eL _).2]
        · intro z; dsimp [f₂]; split_ifs
          · exact mem_union_right _ (eL _).2
          · exact mem_union_left _ (eK _).2
          · exact mem_union_right _ (eL _).2
        · intro z h
          dsimp [f₁, f₂] at h
          have lz := (eZ z).isLt
          rcases (show (eZ z).val = 0 ∨ (eZ z).val = 1 ∨ (eZ z).val = 2 by omega) with a | a | a
          · simp only [a, dite_true, if_true] at h; exact hKL_ne _ _ h
          · simp only [a] at h; exact hKL_ne _ _ h.symm
          · simp only [a] at h
            have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val; omega
        · intro z₁ z₂ h
          dsimp [f₁, f₂] at h
          have l1 := (eZ z₁).isLt; have l2 := (eZ z₂).isLt
          by_cases c1 : (eZ z₁).val = 0
          · simp only [dif_pos c1] at h ⊢; exact (eK _).2
          · exfalso
            simp only [dif_neg c1] at h
            rcases (show (eZ z₂).val = 0 ∨ (eZ z₂).val = 1 ∨ (eZ z₂).val = 2 by omega) with a2 | a2 | a2
            · simp only [a2, if_true] at h
              have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val; omega
            · simp only [a2] at h; exact hKL_ne _ _ h.symm
            · simp only [a2] at h
              have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val; omega
      · have hm_eq3 : m = 3 := by omega
        have hK_eq2 : K.card = 2 := by omega
        have hL_ge2 : 2 ≤ L.card := by omega
        let f₁ : Fin m → Fin n := fun i ↦
          if i.val = 0 then (eK ⟨0, by omega⟩).1
          else if i.val = 1 then (eK ⟨1, by omega⟩).1
          else (eL ⟨0, by omega⟩).1
        let f₂ : Fin m → Fin n := fun i ↦
          if i.val = 0 then (eK ⟨1, by omega⟩).1
          else if i.val = 1 then (eK ⟨0, by omega⟩).1
          else (eL ⟨1, by omega⟩).1
        refine ⟨f₁ ∘ eZ, f₂ ∘ eZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro z₁ z₂ h
          dsimp [f₁] at h
          have l1 := (eZ z₁).isLt; have l2 := (eZ z₂).isLt
          rcases (show (eZ z₁).val = 0 ∨ (eZ z₁).val = 1 ∨ (eZ z₁).val = 2 by omega) with a1 | a1 | a1 <;>
            rcases (show (eZ z₂).val = 0 ∨ (eZ z₂).val = 1 ∨ (eZ z₂).val = 2 by omega) with a2 | a2 | a2
          all_goals simp only [a1, a2] at h
          all_goals try exact eZ.injective (Fin.ext (a1.trans a2.symm))
          all_goals try exact False.elim (hKL_ne _ _ h)
          all_goals try exact False.elim (hKL_ne _ _ h.symm)
          all_goals (have hi := Subtype.ext_iff.mpr h |> eK.injective |> congrArg Fin.val; omega)
        · intro z₁ z₂ h
          dsimp [f₂] at h
          have l1 := (eZ z₁).isLt; have l2 := (eZ z₂).isLt
          rcases (show (eZ z₁).val = 0 ∨ (eZ z₁).val = 1 ∨ (eZ z₁).val = 2 by omega) with a1 | a1 | a1 <;>
            rcases (show (eZ z₂).val = 0 ∨ (eZ z₂).val = 1 ∨ (eZ z₂).val = 2 by omega) with a2 | a2 | a2
          all_goals simp only [a1, a2] at h
          all_goals try exact eZ.injective (Fin.ext (a1.trans a2.symm))
          all_goals try exact False.elim (hKL_ne _ _ h)
          all_goals try exact False.elim (hKL_ne _ _ h.symm)
          all_goals (have hi := Subtype.ext_iff.mpr h |> eK.injective |> congrArg Fin.val; omega)
        · intro z; dsimp [f₁]; split_ifs
          · exact mem_union_left _ (eK _).2
          · exact mem_union_left _ (eK _).2
          · exact mem_union_right _ (eL _).2
        · intro z; dsimp [f₂]; split_ifs
          · exact mem_union_left _ (eK _).2
          · exact mem_union_left _ (eK _).2
          · exact mem_union_right _ (eL _).2
        · intro z h
          dsimp [f₁, f₂] at h
          have lz := (eZ z).isLt
          rcases (show (eZ z).val = 0 ∨ (eZ z).val = 1 ∨ (eZ z).val = 2 by omega) with a | a | a
          · simp only [a] at h; have hi := Subtype.ext_iff.mpr h |> eK.injective |> congrArg Fin.val; omega
          · simp only [a] at h; have hi := Subtype.ext_iff.mpr h |> eK.injective |> congrArg Fin.val; omega
          · simp only [a] at h; have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val; omega
        · intro z₁ z₂ h
          dsimp [f₁, f₂] at h
          have l1 := (eZ z₁).isLt; have l2 := (eZ z₂).isLt
          rcases (show (eZ z₁).val = 0 ∨ (eZ z₁).val = 1 ∨ (eZ z₁).val = 2 by omega) with a1 | a1 | a1
          · simp only [a1] at h ⊢; exact (eK _).2
          · simp only [a1] at h ⊢; exact (eK _).2
          · exfalso
            simp only [a1] at h
            rcases (show (eZ z₂).val = 0 ∨ (eZ z₂).val = 1 ∨ (eZ z₂).val = 2 by omega) with a2 | a2 | a2
            · simp only [a2] at h; exact hKL_ne _ _ h.symm
            · simp only [a2] at h; exact hKL_ne _ _ h.symm
            · simp only [a2] at h
              have hi := Subtype.ext_iff.mpr h |> eL.injective |> congrArg Fin.val; omega

/-- Reusable scaling lemma for all 5 averaging constructions (`1 / (|U| - 2)`, `1 / (n - 2)`, `1 / m`)
across Cases 2, 3, and 4: divides a valid `D`-scaled triangle weight sum `W` by `D > 0`. -/
lemma isBoundedUncoveredPacking_of_scaled_sum {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D β uMax : ℝ} (hD : 0 < D) (W : Finset (Fin n) → ℝ≥0)
    (hsupp : ∀ T : Finset (Fin n), W T ≠ 0 → G.IsNClique 3 T)
    (hheavy : ∀ T : Finset (Fin n), (W T : ℝ) ≤ D * β)
    (hload : ∀ e : Sym2 (Fin n), (edgeLoad W e : ℝ) ≤ D)
    (huncov : ∑ e ∈ G.edgeFinset, (D - (edgeLoad W e : ℝ)) ≤ D * uMax) :
    IsBoundedUncoveredPacking G β uMax (fun T ↦ Real.toNNReal (1 / D) * W T) := by
  have h1D_pos : 0 < 1 / D := one_div_pos.mpr hD
  have hcoe : ∀ T, ((Real.toNNReal (1 / D) * W T : ℝ≥0) : ℝ) = (1 / D) * (W T : ℝ) := by
    intro T; push_cast; rw [Real.coe_toNNReal _ h1D_pos.le]
  have hload_scale : ∀ e, (edgeLoad (fun T ↦ Real.toNNReal (1 / D) * W T) e : ℝ) =
      (1 / D) * (edgeLoad W e : ℝ) := by
    intro e
    unfold edgeLoad
    rw [NNReal.coe_sum]
    simp_rw [hcoe, ← Finset.mul_sum, NNReal.coe_sum]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro T hne
    exact hsupp T (right_ne_zero_of_mul hne)
  · intro e
    have hR : (edgeLoad (fun T ↦ Real.toNNReal (1 / D) * W T) e : ℝ) ≤ 1 := by
      rw [hload_scale e]
      exact (div_le_one hD).mpr (by simpa [one_mul, div_eq_mul_inv, mul_comm] using hload e) |> fun _ ↦ by
        have := mul_le_mul_of_nonneg_left (hload e) h1D_pos.le
        rwa [one_div_mul_cancel hD.ne'] at this
    exact_mod_cast hR
  · intro T
    rw [hcoe T]
    have := mul_le_mul_of_nonneg_left (hheavy T) h1D_pos.le
    rwa [← mul_assoc, one_div_mul_cancel hD.ne', one_mul] at this
  · unfold uncoveredWeight
    simp_rw [hload_scale]
    have hEq : ∑ e ∈ G.edgeFinset, (1 - (1 / D) * (edgeLoad W e : ℝ)) =
        (1 / D) * ∑ e ∈ G.edgeFinset, (D - (edgeLoad W e : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by field_simp; ring
    rw [hEq]
    have := mul_le_mul_of_nonneg_left huncov h1D_pos.le
    rwa [← mul_assoc, one_div_mul_cancel hD.ne', one_mul] at this

/-- **Case 2 Claim 2 (`n-four.tex` L498–L527)**:
$\sum_{u \in U} \min\{a,\; \operatorname{codeg}(u) - 1 - d_1(u) - d_2(u)\} \ge 2 a$ whenever
$n \ge 14$, $a \le 4$, $m = |Z| \le 3$, $\sum_{u \in U} d_1(u) = \sum_{u \in U} d_2(u) = m$, and
$1 + d_1(u) + d_2(u) \le \operatorname{codeg}(u) \le (n + a) / 3$ for all $u \in U$. -/
lemma claim_case2_sum_r {n a : ℕ} (hn : (12 ≤ n ∧ 2 ≤ a) ∨ 13 ≤ n) (ha : a ≤ 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (hmax : ∀ u : Fin n, 3 * codeg G u ≤ n + a)
    (d₁ d₂ : Fin n → ℕ)
    (hZ : ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card ≤ 3)
    (hd1_sum : ∑ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u), d₁ u =
        ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card)
    (hd2_sum : ∑ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u), d₂ u =
        ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card)
    (hvalid : ∀ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u),
        1 + d₁ u + d₂ u ≤ codeg G u) :
    let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
    2 * a ≤ ∑ u ∈ U, min a (codeg G u - 1 - d₁ u - d₂ u) := by
  intro U
  by_cases ha0 : a = 0
  · simp [ha0]
  let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
  have hUZ_card : U.card + Z.card = n := by
    have h := Finset.card_filter_add_card_filter_not (fun u : Fin n ↦ 0 < codeg G u) (s := Finset.univ)
    have hZeq : (Finset.univ : Finset (Fin n)).filter (fun u ↦ ¬ 0 < codeg G u) = Z := by
      ext u; simp [Z]
    rw [hZeq, card_univ, Fintype.card_fin] at h
    exact h
  have hsum_codeg_U : ∑ u ∈ U, codeg G u = 2 * (n - 4 + a) := by
    rw [← hmiss, ← sum_codeg_eq_two_mul_numMissingEdges G]
    refine Finset.sum_subset (subset_univ _) fun u _ hnot ↦ ?_
    simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hnot
    exact hnot
  by_contra! hlt
  have ha1 : 1 ≤ a := by omega
  let High := U.filter (fun u ↦ a + 2 + d₁ u + d₂ u ≤ codeg G u)
  by_cases hH0 : High.card = 0
  · -- Every u ∈ U satisfies codeg G u - 1 - d₁ u - d₂ u ≤ a!
    have hEq : ∑ u ∈ U, min a (codeg G u - 1 - d₁ u - d₂ u) =
        ∑ u ∈ U, (codeg G u - (1 + d₁ u + d₂ u)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hnot : u ∉ High := by rw [Finset.card_eq_zero.mp hH0]; simp
      simp only [High, mem_filter, hu, true_and, not_le] at hnot
      have hv := hvalid u hu
      omega
    rw [hEq] at hlt
    have hsum_sub : (∑ u ∈ U, (codeg G u - (1 + d₁ u + d₂ u))) +
        ∑ u ∈ U, (1 + d₁ u + d₂ u) = ∑ u ∈ U, codeg G u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hvalid u hu)
    have hsum_1d : ∑ u ∈ U, (1 + d₁ u + d₂ u) = U.card + 2 * Z.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hd1_sum, hd2_sum]
      omega
    omega
  · by_cases hH2 : 2 ≤ High.card
    · -- At least two vertices contribute a each => sum ≥ 2 * a, contradiction!
      obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < High.card)
      have hsub2 : ({v₁, v₂} : Finset (Fin n)) ⊆ U := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (mem_filter.mp ‹_›).1
      have hge2 : 2 * a ≤ ∑ u ∈ ({v₁, v₂} : Finset (Fin n)), min a (codeg G u - 1 - d₁ u - d₂ u) := by
        rw [sum_pair hv12]
        have b1 := (mem_filter.mp hv₁).2
        have b2 := (mem_filter.mp hv₂).2
        omega
      have hleU := Finset.sum_le_sum_of_subset hsub2 (f := fun u ↦ min a (codeg G u - 1 - d₁ u - d₂ u))
      omega
    · -- Exactly one vertex v₀ ∈ High (n-four.tex L517–L526)!
      have hH1 : High.card = 1 := by omega
      obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hH1
      have hv₀_H : v₀ ∈ High := by rw [hv₀_eq]; simp
      have hv₀_U : v₀ ∈ U := (mem_filter.mp hv₀_H).1
      have hrv₀ : min a (codeg G v₀ - 1 - d₁ v₀ - d₂ v₀) = a := by
        have := (mem_filter.mp hv₀_H).2; omega
      have her := Finset.add_sum_erase U (fun u ↦ min a (codeg G u - 1 - d₁ u - d₂ u)) hv₀_U
      have hrest : ∑ u ∈ U.erase v₀, min a (codeg G u - 1 - d₁ u - d₂ u) =
          ∑ u ∈ U.erase v₀, (codeg G u - (1 + d₁ u + d₂ u)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [mem_erase] at hu
        have hnot : u ∉ High := by rw [hv₀_eq, mem_singleton]; exact hu.1
        simp only [High, mem_filter, hu.2, true_and, not_le] at hnot
        omega
      rw [hrv₀, hrest] at her
      have hadd_er : (∑ u ∈ U.erase v₀, (codeg G u - (1 + d₁ u + d₂ u))) +
          ∑ u ∈ U.erase v₀, (1 + d₁ u + d₂ u) = ∑ u ∈ U.erase v₀, codeg G u := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hvalid u (mem_of_mem_erase hu))
      have hc_er := Finset.add_sum_erase U (codeg G) hv₀_U
      have hd_er := Finset.add_sum_erase U (fun u ↦ 1 + d₁ u + d₂ u) hv₀_U
      have hsum_1d : ∑ u ∈ U, (1 + d₁ u + d₂ u) = U.card + 2 * Z.card := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hd1_sum, hd2_sum]
        omega
      have h3v₀ := hmax v₀
      have hv₀_ge : 1 + d₁ v₀ + d₂ v₀ ≥ 1 := by omega
      omega

/-- **Case 3 & Case 4 Claim (`claim:m-four` L544 & `claim:sum-r` L766)**:
1. For all $n \ge 14$, $a \le 4$, $m \ge 4$: $\sum_{u \in U} \min(a, \operatorname{codeg}(u) - 1) \ge 2 a$.
2. Moreover, when $a = 4$ and $n - 7 \le 3 m$: $\sum_{u \in U} \min(4, \operatorname{codeg}(u) - 1) \ge 14$. -/
lemma claim_case34_sum_r {n a : ℕ} (hn : 14 ≤ n) (ha : a ≤ 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (hmax : ∀ u : Fin n, 3 * codeg G u ≤ n + a)
    (hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card) :
    let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
    let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
    (2 * a ≤ ∑ u ∈ U, min a (codeg G u - 1)) ∧
    (a = 4 → n - 7 ≤ 3 * Z.card → 14 ≤ ∑ u ∈ U, min a (codeg G u - 1)) := by
  intro U Z
  have hUZ_card : U.card + Z.card = n := by
    have h := Finset.card_filter_add_card_filter_not (fun u : Fin n ↦ 0 < codeg G u) (s := Finset.univ)
    have hZeq : (Finset.univ : Finset (Fin n)).filter (fun u ↦ ¬ 0 < codeg G u) = Z := by
      ext u; simp [Z]
    rw [hZeq, card_univ, Fintype.card_fin] at h
    exact h
  have hsum_codeg_U : ∑ u ∈ U, codeg G u = 2 * (n - 4 + a) := by
    rw [← hmiss, ← sum_codeg_eq_two_mul_numMissingEdges G]
    refine Finset.sum_subset (subset_univ _) fun u _ hnot ↦ ?_
    simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hnot
    exact hnot
  let Big := U.filter (fun u ↦ a + 1 ≤ codeg G u)
  -- Universal lower bound: 3 * ∑ min(a, codeg u - 1) ≥ 3 * (Big.card * a) + 3 * ∑_{U \ Big} (codeg u - 1)
  have h3bound :
      Big.card * (3 * a + 3) + 3 * (2 * (n - 4 + a) - U.card) ≤
        Big.card * (n + a) + 3 * ∑ u ∈ U, min a (codeg G u - 1) := by
    have hsplit_r : ∑ u ∈ U, min a (codeg G u - 1) =
        Big.card * a + ∑ u ∈ U.filter (fun u ↦ ¬ a + 1 ≤ codeg G u), (codeg G u - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun u ↦ a + 1 ≤ codeg G u)]
      congr 1
      · trans ∑ _u ∈ Big, a
        · refine Finset.sum_congr rfl fun u hu ↦ min_eq_left (by have := (mem_filter.mp hu).2; omega)
        · simp [smul_eq_mul]
      · refine Finset.sum_congr rfl fun u hu ↦ min_eq_right (by have := (mem_filter.mp hu).2; omega)
    have hsplit_c : ∑ u ∈ U, (codeg G u - 1) =
        (∑ u ∈ Big, (codeg G u - 1)) + ∑ u ∈ U.filter (fun u ↦ ¬ a + 1 ≤ codeg G u), (codeg G u - 1) :=
      (Finset.sum_filter_add_sum_filter_not U (fun u ↦ a + 1 ≤ codeg G u) _).symm
    have hsum_c1 : (∑ u ∈ U, (codeg G u - 1)) + U.card = 2 * (n - 4 + a) := by
      rw [← hsum_codeg_U]
      have h1 : U.card = ∑ _u ∈ U, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (mem_filter.mp hu).2
    have hBig_max : 3 * ∑ u ∈ Big, (codeg G u - 1) + 3 * Big.card ≤ Big.card * (n + a) := by
      have h1 : 3 * Big.card = ∑ _u ∈ Big, 3 := by simp [mul_comm]
      rw [Finset.mul_sum, h1, ← Finset.sum_add_distrib]
      trans ∑ _u ∈ Big, (n + a)
      · refine Finset.sum_le_sum fun u hu ↦ ?_
        have hpos := (mem_filter.mp (mem_filter.mp hu).1).2
        have hm := hmax u
        omega
      · simp [smul_eq_mul]
    omega
  refine ⟨?_, ?_⟩
  · by_contra! hlt1
    have ha_pos : 1 ≤ a := by omega
    by_cases hB2 : 2 ≤ Big.card
    · have hsubB : Big ⊆ U := filter_subset _ _
      have hgeB : Big.card * a ≤ ∑ u ∈ Big, min a (codeg G u - 1) := by
        trans ∑ _u ∈ Big, a
        · simp [smul_eq_mul]
        · refine Finset.sum_le_sum fun u hu ↦ ?_
          have := (mem_filter.mp hu).2; omega
      have hleU := Finset.sum_le_sum_of_subset hsubB (f := fun u ↦ min a (codeg G u - 1))
      have : 2 * a ≤ Big.card * a := Nat.mul_le_mul_right a hB2
      omega
    · rcases (show Big.card = 0 ∨ Big.card = 1 by omega) with hb | hb <;>
        { rw [hb] at h3bound; omega }
  · intro ha4 h3Z
    subst ha4
    by_contra! hlt2
    by_cases hB4 : 4 ≤ Big.card
    · have hsubB : Big ⊆ U := filter_subset _ _
      have hgeB : Big.card * 4 ≤ ∑ u ∈ Big, min 4 (codeg G u - 1) := by
        trans ∑ _u ∈ Big, 4
        · simp [smul_eq_mul]
        · refine Finset.sum_le_sum fun u hu ↦ ?_
          have := (mem_filter.mp hu).2; omega
      have hleU := Finset.sum_le_sum_of_subset hsubB (f := fun u ↦ min 4 (codeg G u - 1))
      omega
    · rcases (show Big.card = 0 ∨ Big.card = 1 ∨ Big.card = 2 ∨ Big.card = 3 by omega) with
        hb | hb | hb | hb <;>
        { rw [hb] at h3bound; omega }

/-- **Repaired Case 4 ($\rho = 6$) $\sigma$-Lower-Bound Budget Lemma (Fixing `n-four.tex` L879–L883!)**:
At $a = 4$ and $n \ge 14$ outside Case 1 ($\forall u,\; 3 \operatorname{codeg}(u) \le n + 4$),
setting `lo u := codeg G u - (n - 10)` satisfies BOTH:
1. `∀ u ∈ U, lo u ≤ min 4 (codeg G u - 1)`, and
2. `∑ u ∈ U, lo u ≤ 14` (in fact `≤ 9`: `= 0` for $n \ge 16$, `≤ 5` at $n = 15$, `≤ 9` at $n = 14$!),
while guaranteeing `codeg G u - σ u ≤ n - 10` so $\tau(Y \setminus \{u_1\}) \ge \tau(u_0)$ holds unconditionally! -/
lemma claim_case4_repaired_sigma_budget {n : ℕ} (hn : 14 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + 4)
    (hmax : ∀ u : Fin n, 3 * codeg G u ≤ n + 4) :
    let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
    (∀ u ∈ U, codeg G u - (n - 10) ≤ min 4 (codeg G u - 1)) ∧
    (∑ u ∈ U, (codeg G u - (n - 10)) ≤ 14) := by
  intro U
  have hsumU : ∑ u ∈ U, codeg G u = 2 * n := by
    have h := sum_codeg_eq_two_mul_numMissingEdges G
    have hm : n - 4 + 4 = n := by omega
    rw [hmiss, hm] at h
    rw [← h]
    refine Finset.sum_subset (subset_univ _) fun u _ hnot ↦ ?_
    simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hnot
    exact hnot
  refine ⟨?_, ?_⟩
  · intro u hu
    have hpos : 0 < codeg G u := (mem_filter.mp hu).2
    have h3 := hmax u
    omega
  · by_cases hn16 : 16 ≤ n
    · -- For n ≥ 16, 3 * codeg u ≤ n + 4 => codeg u ≤ n - 10, so every term is 0!
      have hz : ∑ u ∈ U, (codeg G u - (n - 10)) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have h3 := hmax u
        omega
      omega
    · -- n ∈ {14, 15}: in both cases 3 * (codeg u - (n - 10)) ≤ codeg G u for EVERY u ∈ U!
      have h3le : 3 * ∑ u ∈ U, (codeg G u - (n - 10)) ≤ ∑ u ∈ U, codeg G u := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have h3 := hmax u
        rcases (show n = 14 ∨ n = 15 by omega) with rfl | rfl <;> omega
      rw [hsumU] at h3le
      omega

/-- **Case 2 (`n-four.tex` §4.2, L452–L527, with Repaired L480 $M_1$-Edge Deletion)**:
When $n \ge 14$, $a \le 4$, $\mathrm{missing}(G) = n - 4 + a$, $\forall u,\; 3 \operatorname{codeg}(u) \le n + a$,
and $m = |Z| \le 3$, averaging the subgraphs $G_u$ ($u \in U$) over $|U| - 2$ produces a fractional
triangle packing of $G$ with no heavy triangles and uncovered weight $\le a$. -/
theorem thm_n_four_a_case2 {n a : ℕ} (hn : (12 ≤ n ∧ 2 ≤ a) ∨ 13 ≤ n) (ha : a ≤ 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (hmax : ∀ u : Fin n, 3 * codeg G u ≤ n + a)
    (ih1 : ∀ a' ≤ a, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 1) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (ih2 : ∀ a' ≤ a, ∀ (H : SimpleGraph (Fin (n - 2))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 2) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (hm3 : ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card ≤ 3) :
    ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
  classical
  let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
  let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
  let K := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 3 ≤ codeg G u)
  let L := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 2)
  have hZK : Disjoint Z K := disjoint_filter.mpr fun _ _ h0 h3 ↦ by omega
  have hZL : Disjoint Z L := disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega
  have hKL : Disjoint K L := disjoint_filter.mpr fun _ _ h3 h2 ↦ by omega
  have hvar := claim_case2_matching_var hn ha G hmiss hmax hm3
  obtain ⟨μ₁, μ₂, hμ₁_inj, hμ₂_inj, hμ₁_KL, hμ₂_KL, hμ_ne, hμ_L⟩ :=
    exists_case2_disjoint_injections Z K L hZK hZL hKL hm3 hvar
  -- Degrees d₁(u), d₂(u) ∈ {0, 1} of u ∈ U in matchings μ₁ and μ₂
  let d₁ : Fin n → ℕ := fun u ↦ (Finset.univ.filter (fun z : {z // z ∈ Z} ↦ μ₁ z = u)).card
  let d₂ : Fin n → ℕ := fun u ↦ (Finset.univ.filter (fun z : {z // z ∈ Z} ↦ μ₂ z = u)).card
  have hd1_le1 : ∀ u, d₁ u ≤ 1 := fun u ↦
    Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦
      hμ₁_inj ((mem_filter.mp hz₁).2.trans (mem_filter.mp hz₂).2.symm)
  have hd2_le1 : ∀ u, d₂ u ≤ 1 := fun u ↦
    Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦
      hμ₂_inj ((mem_filter.mp hz₁).2.trans (mem_filter.mp hz₂).2.symm)
  have hμ₁_U : ∀ z, μ₁ z ∈ U := fun z ↦ by
    rcases mem_union.mp (hμ₁_KL z) with hK | hL
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hK).2; omega⟩
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hL).2; omega⟩
  have hμ₂_U : ∀ z, μ₂ z ∈ U := fun z ↦ by
    rcases mem_union.mp (hμ₂_KL z) with hK | hL
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hK).2; omega⟩
    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hL).2; omega⟩
  have hd1_sum : ∑ u ∈ U, d₁ u = Z.card := by
    dsimp [d₁]
    have hfib := @Finset.card_eq_sum_card_fiberwise {z // z ∈ Z} (Fin n) _ μ₁ Finset.univ U
      (fun z _ ↦ hμ₁_U z)
    simpa [Fintype.card_coe] using hfib.symm
  have hd2_sum : ∑ u ∈ U, d₂ u = Z.card := by
    dsimp [d₂]
    have hfib := @Finset.card_eq_sum_card_fiberwise {z // z ∈ Z} (Fin n) _ μ₂ Finset.univ U
      (fun z _ ↦ hμ₂_U z)
    simpa [Fintype.card_coe] using hfib.symm
  have hvalid : ∀ u ∈ U, 1 + d₁ u + d₂ u ≤ codeg G u := by
    intro u hu
    have hc_pos : 0 < codeg G u := (mem_filter.mp hu).2
    by_cases h10 : d₁ u = 0
    · by_cases h20 : d₂ u = 0
      · omega
      · obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp (by omega : 0 < d₂ u)
        have hmu2 : μ₂ z₂ = u := (mem_filter.mp hz₂).2
        rcases mem_union.mp (hμ₂_KL z₂) with hK | hL
        · have : 3 ≤ codeg G u := hmu2 ▸ (mem_filter.mp hK).2
          have := hd2_le1 u; omega
        · have : codeg G u = 2 := hmu2 ▸ (mem_filter.mp hL).2
          have := hd2_le1 u; omega
    · obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < d₁ u)
      have hmu1 : μ₁ z₁ = u := (mem_filter.mp hz₁).2
      by_cases h20 : d₂ u = 0
      · rcases mem_union.mp (hμ₁_KL z₁) with hK | hL
        · have : 3 ≤ codeg G u := hmu1 ▸ (mem_filter.mp hK).2
          have := hd1_le1 u; omega
        · have : codeg G u = 2 := hmu1 ▸ (mem_filter.mp hL).2
          have := hd1_le1 u; omega
      · obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp (by omega : 0 < d₂ u)
        have hmu2 : μ₂ z₂ = u := (mem_filter.mp hz₂).2
        have huK : u ∈ K := hmu1 ▸ hμ_L z₁ z₂ (hmu1.trans hmu2.symm)
        have : 3 ≤ codeg G u := (mem_filter.mp huK).2
        have := hd1_le1 u; have := hd2_le1 u; omega
  have hsum_r := claim_case2_sum_r hn ha G hmiss hmax d₁ d₂ hm3 hd1_sum hd2_sum hvalid
  -- For each u ∈ U, build G_u (removing u, removing z if μ₁ z = u, and deleting edge s(μ₁ z, z) if μ₂ z = u)
  -- and obtain w_u pushed to G with uncovered weight on G_u ≤ a - r(u)!
  let r : Fin n → ℕ := fun u ↦ min a (codeg G u - 1 - d₁ u - d₂ u)
  -- Active edge set E_u ⊆ G.edgeFinset of G_u inside G:
  let V_u : Fin n → Finset (Fin n) := fun u ↦
    (Finset.univ.erase u) \ (Z.filter (fun z ↦ ∃ hz : z ∈ Z, μ₁ ⟨z, hz⟩ = u))
  let delEdge_u : Fin n → Finset (Sym2 (Fin n)) := fun u ↦
    (Finset.univ.filter (fun z : {z // z ∈ Z} ↦ μ₂ z = u)).image (fun z ↦ s(μ₁ z, z.1))
  let E_u : Fin n → Finset (Sym2 (Fin n)) := fun u ↦
    (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ V_u u)) \ delEdge_u u
  -- Universal vertex property: every z ∈ Z is adjacent in G to all v ≠ z!
  have hZ_univ : ∀ z ∈ Z, ∀ v : Fin n, v ≠ z → G.Adj z v := by
    intro z hz v hvz
    have hc0 : codeg G z = 0 := (mem_filter.mp hz).2
    by_contra hnot
    have hmem : v ∈ (Gᶜ.neighborFinset z) := by
      rw [mem_neighborFinset]; exact ⟨hvz.symm, hnot⟩
    have hpos : 0 < codeg G z := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  -- Key invariant (repaired L490!): EVERY edge e ∈ G.edgeFinset belongs to EXACTLY U.card - 2 sets E_u (u ∈ U)!
  have hU_card_ge : 11 ≤ U.card := by
    have h := Finset.card_filter_add_card_filter_not (fun u : Fin n ↦ 0 < codeg G u) (s := Finset.univ)
    have hZeq : (Finset.univ : Finset (Fin n)).filter (fun u ↦ ¬ 0 < codeg G u) = Z := by
      ext x; simp [Z]
    rw [hZeq, card_univ, Fintype.card_fin] at h
    omega
  have hEdge_mult : ∀ e ∈ G.edgeFinset, (U.filter (fun u ↦ e ∈ E_u u)).card = U.card - 2 := by
    intro e heG
    -- Equivalently, (U.filter (fun u => e ∉ E_u u)).card = 2!
    suffices hmiss2 : (U.filter (fun u ↦ e ∉ E_u u)).card = 2 by
      have htot := Finset.card_filter_add_card_filter_not (fun u ↦ e ∈ E_u u) (s := U)
      omega
    induction e using Sym2.ind with
    | _ x y =>
      have hxy_adj : G.Adj x y := mem_edgeFinset.mp heG
      have hxy_ne : x ≠ y := hxy_adj.ne
      by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · -- Both x, y ∈ U: e ∉ E_u u ↔ u = x ∨ u = y
        have hEq2 : U.filter (fun u ↦ s(x, y) ∉ E_u u) = {x, y} := by
          ext u
          simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨huU, hnotE⟩
            by_contra! hne_xy
            apply hnotE
            simp only [E_u, mem_sdiff, mem_filter, heG, true_and]
            refine ⟨?_, ?_⟩
            · intro w hw
              rw [Sym2.mem_iff] at hw
              simp only [V_u, mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, not_and]
              rcases hw with rfl | rfl
              · exact ⟨hne_xy.1.symm, fun hzZ ↦ False.elim (Finset.disjoint_left.mp
                  (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega) hxU hzZ)⟩
              · exact ⟨hne_xy.2.symm, fun hzZ ↦ False.elim (Finset.disjoint_left.mp
                  (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega) hyU hzZ)⟩
            · simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and, not_exists]
              rintro z ⟨_, hEqS⟩
              rw [Sym2.eq_iff] at hEqS
              have hz_notU : z.1 ∉ U := fun hzU ↦ by
                have c0 := (mem_filter.mp z.2).2
                have cp := (mem_filter.mp hzU).2
                omega
              rcases hEqS with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact hz_notU hyU
              · exact hz_notU hxU
          · rintro (rfl | rfl)
            · refine ⟨hxU, fun hE ↦ ?_⟩
              have := (mem_filter.mp (mem_sdiff.mp hE).1).2 x (by simp)
              simp [V_u] at this
            · refine ⟨hyU, fun hE ↦ ?_⟩
              have := (mem_filter.mp (mem_sdiff.mp hE).1).2 y (by simp)
              simp [V_u] at this
        rw [hEq2, card_pair hxy_ne]
      · -- x ∈ U, y ∉ U => y ∈ Z!
        have hyZ : y ∈ Z := by
          simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hyU
          exact mem_filter.mpr ⟨mem_univ _, hyU⟩
        let zy : {z // z ∈ Z} := ⟨y, hyZ⟩
        by_cases hx_mu1 : x = μ₁ zy
        · -- s(x, y) is an M₁-edge: missing for u ∈ {μ₁ zy, μ₂ zy}!
          have hEq2 : U.filter (fun u ↦ s(x, y) ∉ E_u u) = {μ₁ zy, μ₂ zy} := by
            ext u
            simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨huU, hnotE⟩
              by_contra! hne_m
              apply hnotE
              simp only [E_u, mem_sdiff, mem_filter, heG, true_and]
              refine ⟨?_, ?_⟩
              · intro w hw
                rw [Sym2.mem_iff] at hw
                simp only [V_u, mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, not_and]
                rcases hw with rfl | rfl
                · exact ⟨(hx_mu1 ▸ hne_m.1).symm, fun hzZ ↦ False.elim (by
                    have c0 := (mem_filter.mp hzZ).2; have cp := (mem_filter.mp hxU).2; omega)⟩
                · refine ⟨fun hyu ↦ by
                    have c0 := (mem_filter.mp hyZ).2; have cp := (mem_filter.mp (hyu ▸ huU)).2; omega, ?_⟩
                  intro _ ⟨_, hmu⟩; exact hne_m.1 hmu.symm
              · simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and, not_exists]
                rintro z ⟨hmu2, hEqS⟩
                rw [Sym2.eq_iff] at hEqS
                rcases hEqS with ⟨_, hzy⟩ | ⟨hxz, _⟩
                · have hz_eq : z = zy := Subtype.ext hzy
                  exact hne_m.2 (hz_eq ▸ hmu2).symm
                · have c0 := (mem_filter.mp z.2).2
                  have cp := (mem_filter.mp (hxz ▸ hxU)).2
                  omega
            · rintro (rfl | rfl)
              · refine ⟨hμ₁_U zy, fun hE ↦ ?_⟩
                have := (mem_filter.mp (mem_sdiff.mp hE).1).2 y (by simp)
                simp [V_u, hyZ, zy] at this
              · refine ⟨hμ₂_U zy, fun hE ↦ ?_⟩
                apply (mem_sdiff.mp hE).2
                simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and]
                exact ⟨zy, rfl, by simp [hx_mu1]⟩
          rw [hEq2, card_pair (hμ_ne zy)]
        · -- s(x, y) is a non-M₁ U-Z edge: missing for u ∈ {x, μ₁ zy}!
          have hEq2 : U.filter (fun u ↦ s(x, y) ∉ E_u u) = {x, μ₁ zy} := by
            ext u
            simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨huU, hnotE⟩
              by_contra! hne_m
              apply hnotE
              simp only [E_u, mem_sdiff, mem_filter, heG, true_and]
              refine ⟨?_, ?_⟩
              · intro w hw
                rw [Sym2.mem_iff] at hw
                simp only [V_u, mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, not_and]
                rcases hw with rfl | rfl
                · exact ⟨hne_m.1.symm, fun hzZ ↦ False.elim (by
                    have c0 := (mem_filter.mp hzZ).2; have cp := (mem_filter.mp hxU).2; omega)⟩
                · refine ⟨fun hyu ↦ by
                    have c0 := (mem_filter.mp hyZ).2; have cp := (mem_filter.mp (hyu ▸ huU)).2; omega, ?_⟩
                  intro _ ⟨_, hmu⟩; exact hne_m.2 hmu.symm
              · simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and, not_exists]
                rintro z ⟨_, hEqS⟩
                rw [Sym2.eq_iff] at hEqS
                rcases hEqS with ⟨hmx, hzy⟩ | ⟨hxz, _⟩
                · have hz_eq : z = zy := Subtype.ext hzy
                  exact hx_mu1 (hz_eq ▸ hmx.symm)
                · have c0 := (mem_filter.mp z.2).2
                  have cp := (mem_filter.mp (hxz ▸ hxU)).2
                  omega
            · rintro (rfl | rfl)
              · refine ⟨hxU, fun hE ↦ ?_⟩
                have := (mem_filter.mp (mem_sdiff.mp hE).1).2 x (by simp)
                simp [V_u] at this
              · refine ⟨hμ₁_U zy, fun hE ↦ ?_⟩
                have := (mem_filter.mp (mem_sdiff.mp hE).1).2 y (by simp)
                simp [V_u, hyZ, zy] at this
          rw [hEq2, card_pair hx_mu1]
      · by_cases hyU' : y ∈ U
        · -- Symmetric to x ∈ U, y ∉ U (swap s(x, y) = s(y, x))
          have hxZ : x ∈ Z := by
            simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hxU
            exact mem_filter.mpr ⟨mem_univ _, hxU⟩
          let zx : {z // z ∈ Z} := ⟨x, hxZ⟩
          rw [Sym2.eq_swap]
          by_cases hy_mu1 : y = μ₁ zx
          · have hEq2 : U.filter (fun u ↦ s(y, x) ∉ E_u u) = {μ₁ zx, μ₂ zx} := by
              ext u
              simp only [mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨huU, hnotE⟩
                by_contra! hne_m
                apply hnotE
                have heG' : s(y, x) ∈ G.edgeFinset := by rwa [Sym2.eq_swap]
                simp only [E_u, mem_sdiff, mem_filter, heG', true_and]
                refine ⟨?_, ?_⟩
                · intro w hw
                  rw [Sym2.mem_iff] at hw
                  simp only [V_u, mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, not_and]
                  rcases hw with rfl | rfl
                  · exact ⟨(hy_mu1 ▸ hne_m.1).symm, fun hzZ ↦ False.elim (by
                      have c0 := (mem_filter.mp hzZ).2; have cp := (mem_filter.mp hyU').2; omega)⟩
                  · refine ⟨fun hxu ↦ by
                      have c0 := (mem_filter.mp hxZ).2; have cp := (mem_filter.mp (hxu ▸ huU)).2; omega, ?_⟩
                    intro _ ⟨_, hmu⟩; exact hne_m.1 hmu.symm
                · simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and, not_exists]
                  rintro z ⟨hmu2, hEqS⟩
                  rw [Sym2.eq_iff] at hEqS
                  rcases hEqS with ⟨_, hzx⟩ | ⟨hyz, _⟩
                  · have hz_eq : z = zx := Subtype.ext hzx
                    exact hne_m.2 (hz_eq ▸ hmu2).symm
                  · have c0 := (mem_filter.mp z.2).2
                    have cp := (mem_filter.mp (hyz ▸ hyU')).2
                    omega
              · rintro (rfl | rfl)
                · refine ⟨hμ₁_U zx, fun hE ↦ ?_⟩
                  have := (mem_filter.mp (mem_sdiff.mp hE).1).2 x (by simp)
                  simp [V_u, hxZ, zx] at this
                · refine ⟨hμ₂_U zx, fun hE ↦ ?_⟩
                  apply (mem_sdiff.mp hE).2
                  simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and]
                  exact ⟨zx, rfl, by simp [hy_mu1]⟩
            rw [hEq2, card_pair (hμ_ne zx)]
          · have hEq2 : U.filter (fun u ↦ s(y, x) ∉ E_u u) = {y, μ₁ zx} := by
              ext u
              simp only [mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨huU, hnotE⟩
                by_contra! hne_m
                apply hnotE
                have heG' : s(y, x) ∈ G.edgeFinset := by rwa [Sym2.eq_swap]
                simp only [E_u, mem_sdiff, mem_filter, heG', true_and]
                refine ⟨?_, ?_⟩
                · intro w hw
                  rw [Sym2.mem_iff] at hw
                  simp only [V_u, mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, not_and]
                  rcases hw with rfl | rfl
                  · exact ⟨hne_m.1.symm, fun hzZ ↦ False.elim (by
                      have c0 := (mem_filter.mp hzZ).2; have cp := (mem_filter.mp hyU').2; omega)⟩
                  · refine ⟨fun hxu ↦ by
                      have c0 := (mem_filter.mp hxZ).2; have cp := (mem_filter.mp (hxu ▸ huU)).2; omega, ?_⟩
                    intro _ ⟨_, hmu⟩; exact hne_m.2 hmu.symm
                · simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and, not_exists]
                  rintro z ⟨_, hEqS⟩
                  rw [Sym2.eq_iff] at hEqS
                  rcases hEqS with ⟨hmy, hzx⟩ | ⟨hyz, _⟩
                  · have hz_eq : z = zx := Subtype.ext hzx
                    exact hy_mu1 (hz_eq ▸ hmy.symm)
                  · have c0 := (mem_filter.mp z.2).2
                    have cp := (mem_filter.mp (hyz ▸ hyU')).2
                    omega
              · rintro (rfl | rfl)
                · refine ⟨hyU', fun hE ↦ ?_⟩
                  have := (mem_filter.mp (mem_sdiff.mp hE).1).2 y (by simp)
                  simp [V_u] at this
                · refine ⟨hμ₁_U zx, fun hE ↦ ?_⟩
                  have := (mem_filter.mp (mem_sdiff.mp hE).1).2 x (by simp)
                  simp [V_u, hxZ, zx] at this
            rw [hEq2, card_pair hy_mu1]
        · -- Both x, y ∈ Z: missing for u ∈ {μ₁ zx, μ₁ zy}!
          have hxZ : x ∈ Z := by
            simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hxU
            exact mem_filter.mpr ⟨mem_univ _, hxU⟩
          have hyZ : y ∈ Z := by
            simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hyU
            exact mem_filter.mpr ⟨mem_univ _, hyU⟩
          let zx : {z // z ∈ Z} := ⟨x, hxZ⟩
          let zy : {z // z ∈ Z} := ⟨y, hyZ⟩
          have hEq2 : U.filter (fun u ↦ s(x, y) ∉ E_u u) = {μ₁ zx, μ₁ zy} := by
            ext u
            simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨huU, hnotE⟩
              by_contra! hne_m
              apply hnotE
              simp only [E_u, mem_sdiff, mem_filter, heG, true_and]
              refine ⟨?_, ?_⟩
              · intro w hw
                rw [Sym2.mem_iff] at hw
                simp only [V_u, mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, not_and]
                rcases hw with rfl | rfl
                · refine ⟨fun hxu ↦ by
                    have c0 := (mem_filter.mp hxZ).2; have cp := (mem_filter.mp (hxu ▸ huU)).2; omega, ?_⟩
                  intro _ ⟨_, hmu⟩; exact hne_m.1 hmu.symm
                · refine ⟨fun hyu ↦ by
                    have c0 := (mem_filter.mp hyZ).2; have cp := (mem_filter.mp (hyu ▸ huU)).2; omega, ?_⟩
                  intro _ ⟨_, hmu⟩; exact hne_m.2 hmu.symm
              · simp only [delEdge_u, mem_image, mem_filter, mem_univ, true_and, not_exists]
                rintro z ⟨_, hEqS⟩
                rw [Sym2.eq_iff] at hEqS
                have hmuU := hμ₁_U z
                rcases hEqS with ⟨hmx, _⟩ | ⟨hmy, _⟩
                · have c0 := (mem_filter.mp hxZ).2; have cp := (mem_filter.mp (hmx ▸ hmuU)).2; omega
                · have c0 := (mem_filter.mp hyZ).2; have cp := (mem_filter.mp (hmy ▸ hmuU)).2; omega
            · rintro (rfl | rfl)
              · refine ⟨hμ₁_U zx, fun hE ↦ ?_⟩
                have := (mem_filter.mp (mem_sdiff.mp hE).1).2 x (by simp)
                simp [V_u, hxZ, zx] at this
              · refine ⟨hμ₁_U zy, fun hE ↦ ?_⟩
                have := (mem_filter.mp (mem_sdiff.mp hE).1).2 y (by simp)
                simp [V_u, hyZ, zy] at this
          rw [hEq2, card_pair (fun h ↦ hxy_ne (Subtype.ext_iff.mp (hμ₁_inj h)))]
  -- For each u ∈ U, apply ih1 (if d₁ u = 0) or ih2 (if d₁ u = 1) to get pushed packing ω_u on G
  have hex_ω_u : ∀ u ∈ U, ∃ ω_u : Finset (Fin n) → ℝ≥0,
      (∀ T, ω_u T ≠ 0 → G.IsNClique 3 T ∧ ∀ e ∈ triangleEdges T, e ∈ E_u u) ∧
      (∀ T, (ω_u T : ℝ) ≤ 1 / 2) ∧
      (∀ e, (edgeLoad ω_u e : ℝ) ≤ if e ∈ E_u u then 1 else 0) ∧
      (∑ e ∈ E_u u, (1 - (edgeLoad ω_u e : ℝ))) ≤ ((a - r u : ℕ) : ℝ) := by
    intro u hu
    -- V_u u has cardinality n - 1 - d₁ u (since d₁ u ∈ {0, 1})
    have hVu_card : (V_u u).card = n - 1 - d₁ u := by
      let Z_u := Z.filter (fun z ↦ ∃ hz : z ∈ Z, μ₁ ⟨z, hz⟩ = u)
      have hZu_sub : Z_u ⊆ Finset.univ.erase u := by
        intro z hz
        rw [mem_erase]
        refine ⟨fun hzu ↦ ?_, mem_univ _⟩
        have c0 := (mem_filter.mp (mem_filter.mp hz).1).2
        have cp := (mem_filter.mp (hzu ▸ hu)).2
        omega
      have hZu_card : Z_u.card = d₁ u := by
        dsimp [d₁, Z_u]
        refine Finset.card_bij (fun z hz ↦ ⟨z, (mem_filter.mp hz).1⟩)
          (fun z hz ↦ by obtain ⟨_, _, hm⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨mem_univ _, hm⟩)
          (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun z hz ↦ ⟨z.1, mem_filter.mpr ⟨z.2, z.2, (mem_filter.mp hz).2⟩, Subtype.ext rfl⟩)
      change ((Finset.univ.erase u) \ Z_u).card = n - 1 - d₁ u
      rw [card_sdiff_of_subset hZu_sub, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, hZu_card]
    -- Number of missing edges on V_u u with edge set E_u u is n - 4 + a - codeg G u + d₂ u ≤ (n - 1 - d₁ u) - 4 + (a - r u)!
    let m_u := n - 1 - d₁ u
    let eVu : Fin m_u ≃ {v // v ∈ V_u u} := ((V_u u).equivFin.trans (finCongr hVu_card)).symm
    let emb_u : Fin m_u ↪ Fin n := ⟨fun j ↦ (eVu j).1, fun j₁ j₂ h ↦ eVu.injective (Subtype.ext h)⟩
    let Gu : SimpleGraph (Fin m_u) := SimpleGraph.fromEdgeSet
      {e : Sym2 (Fin m_u) | Sym2.map emb_u e ∈ E_u u}
    have hGu_edges_bij : Gu.edgeFinset.card = (E_u u).card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map emb_u e)
        (fun e he ↦ by
          rw [mem_edgeFinset] at he
          induction e using Sym2.ind with | _ j₁ j₂ => exact he.1)
        (fun _ _ _ _ h ↦ Sym2.map.injective emb_u.injective h)
        (fun e he ↦ ?_)
      have he1 := (mem_sdiff.mp he).1 |> mem_filter.mp
      induction e using Sym2.ind with
      | _ v₁ v₂ =>
        have hv1 : v₁ ∈ V_u u := he1.2 v₁ (by simp)
        have hv2 : v₂ ∈ V_u u := he1.2 v₂ (by simp)
        let j₁ := eVu.symm ⟨v₁, hv1⟩
        let j₂ := eVu.symm ⟨v₂, hv2⟩
        have hmap : Sym2.map emb_u s(j₁, j₂) = s(v₁, v₂) := by simp [emb_u, j₁, j₂]
        refine ⟨s(j₁, j₂), ?_, hmap⟩
        rw [mem_edgeFinset]
        refine ⟨by simpa [hmap] using he, fun hEq ↦ (mem_edgeFinset.mp he1.1).ne ?_⟩
        have := congrArg emb_u hEq; simpa [emb_u, j₁, j₂] using this
    -- Every missing edge of G NOT incident to u survives outside V_u u? Every missing edge of G has BOTH endpoints in U (since Z has codeg 0!),
    -- so removing u removes EXACTLY codeg G u missing edges, removing Z_u removes 0 missing edges, and deleting delEdge_u u (card = d₂ u, subset of E_u_raw!) adds d₂ u missing edges!
    have hGu_miss : numMissingEdges Gu ≤ m_u - 4 + (a - r u) := by
      -- Bound #Gu.edgeFinset ≥ m_u.choose 2 - (n - 4 + a - codeg G u + d₂ u)
      let E_u_raw := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ V_u u)
      have hEu_sdiff : (E_u u).card ≥ E_u_raw.card - d₂ u := by
        have hdel_card : (delEdge_u u).card ≤ d₂ u := Finset.card_image_le
        have := Finset.le_card_sdiff (delEdge_u u) E_u_raw
        change E_u_raw.card - (delEdge_u u).card ≤ (E_u u).card at this
        omega
      -- Every off-diagonal pair in V_u u is either in E_u_raw OR in Gᶜ.edgeFinset \ {incident to u}!
      let Non_u_compl := Gᶜ.edgeFinset.filter (fun e ↦ u ∉ e)
      have hNon_u_card : Non_u_compl.card + codeg G u = numMissingEdges G := by
        have h := Finset.card_filter_add_card_filter_not (fun e ↦ u ∉ e)
          (s := Gᶜ.edgeFinset)
        have hInc : (Gᶜ.edgeFinset.filter (fun e ↦ ¬ u ∉ e)).card =
            codeg G u := by
          have hEqI : (Gᶜ.edgeFinset.filter (fun e ↦ ¬ u ∉ e)) =
              ((Gᶜ.neighborFinset u)).image (fun v ↦ s(u, v)) := by
            ext e; induction e using Sym2.ind with
            | _ v₁ v₂ =>
              simp only [mem_filter, mem_edgeFinset, mem_edgeSet, not_not, Sym2.mem_iff,
                mem_image, mem_neighborFinset, Sym2.eq_iff]
              constructor
              · rintro ⟨hadj, rfl | rfl⟩
                · exact ⟨v₂, hadj, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨v₁, hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
              · rintro ⟨v, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact ⟨hadj, Or.inl rfl⟩
                · exact ⟨hadj.symm, Or.inr rfl⟩
          rw [hEqI, Finset.card_image_of_injective _ (fun v₁ v₂ h' ↦ by
            rw [Sym2.eq_iff] at h'; rcases h' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
          rfl
        rw [hInc] at h
        simpa [numMissingEdges] using h
      have hRaw_compl : m_u.choose 2 ≤ E_u_raw.card + Non_u_compl.card := by
        have h1 : m_u.choose 2 = (offDiagSym2 (Fin m_u)).card := by
          rw [card_offDiagSym2, Fintype.card_fin]
        rw [h1]
        let MappedOff := (offDiagSym2 (Fin m_u)).map ⟨Sym2.map emb_u, Sym2.map.injective emb_u.injective⟩
        have hsubM : MappedOff ⊆ E_u_raw ∪ Non_u_compl := by
          intro e he
          obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
          rw [mem_offDiagSym2_iff] at he₀
          induction e₀ using Sym2.ind with
          | _ j₁ j₂ =>
            have hne_v : emb_u j₁ ≠ emb_u j₂ := fun h ↦ he₀ (Sym2.mk_isDiag_iff.mpr (emb_u.injective h))
            rw [mem_union]
            by_cases hadj : G.Adj (emb_u j₁) (emb_u j₂)
            · left
              refine mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, ?_⟩
              intro x hx; rw [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl <;> [exact (eVu j₁).2; exact (eVu j₂).2]
            · right
              refine mem_filter.mpr ⟨?_, ?_⟩
              · rw [mem_edgeFinset]; exact ⟨hne_v, hadj⟩
              · simp only [Sym2.map_pair_eq, Sym2.mem_iff, not_or]
                exact ⟨((mem_erase.mp (mem_sdiff.mp (eVu j₁).2).1).1).symm,
                       ((mem_erase.mp (mem_sdiff.mp (eVu j₂).2).1).1).symm⟩
        have hcM := (Finset.card_le_card hsubM).trans (card_union_le _ _)
        simpa [MappedOff] using hcM
      have sGu := card_edgeFinset_add_numMissingEdges Gu
      rw [Fintype.card_fin, hGu_edges_bij] at sGu
      have hv := hvalid u hu
      have hr_def : r u = min a (codeg G u - 1 - d₁ u - d₂ u) := rfl
      omega
    -- Apply ih1 (when d₁ u = 0, so m_u = n - 1) or ih2 (when d₁ u = 1, so m_u = n - 2)!
    have hex_Gu : ∃ w' : Finset (Fin m_u) → ℝ≥0,
        IsBoundedUncoveredPacking Gu (1 / 2) ((a - r u : ℕ) : ℝ) w' := by
      have hd1_01 : d₁ u = 0 ∨ d₁ u = 1 := by have := hd1_le1 u; omega
      rcases hd1_01 with h0 | h1
      · have hmu_eq : m_u = n - 1 := by dsimp [m_u]; omega
        subst hmu_eq
        exact ih1 (a - r u) (by omega) Gu hGu_miss
      · have hmu_eq : m_u = n - 2 := by dsimp [m_u]; omega
        let castE : Fin m_u ≃ Fin (n - 2) := finCongr hmu_eq
        let Gu2 : SimpleGraph (Fin (n - 2)) := Gu.comap castE.symm
        have hmiss2 : numMissingEdges Gu2 = numMissingEdges Gu := by
          have c1 := card_edgeFinset_add_numMissingEdges Gu
          have c2 := card_edgeFinset_add_numMissingEdges Gu2
          rw [Fintype.card_fin] at c1 c2
          have hcardE2 : Gu2.edgeFinset.card = Gu.edgeFinset.card := by
            refine Finset.card_bij (Sym2.map castE.symm)
              (fun e he ↦ by rw [mem_edgeFinset] at he ⊢; induction e using Sym2.ind with | _ a b => exact he)
              (fun _ _ _ _ h ↦ Sym2.map.injective castE.symm.injective h)
              (fun e he ↦ ⟨Sym2.map castE e, by
                rw [mem_edgeFinset] at he ⊢; induction e using Sym2.ind with | _ a b => simpa [Gu2] using he,
                by induction e using Sym2.ind with | _ a b => simp⟩)
          omega
        obtain ⟨w2, hw2⟩ := ih2 (a - r u) (by omega) Gu2 (by omega)
        -- Transport w2 back along castE!
        let w' : Finset (Fin m_u) → ℝ≥0 := fun S ↦ w2 (S.map castE.toEmbedding)
        have hload_tr : ∀ e : Sym2 (Fin m_u), edgeLoad w' e = edgeLoad w2 (Sym2.map castE e) := by
          intro e
          unfold edgeLoad
          refine Finset.sum_bij (fun S _ ↦ S.map castE.toEmbedding)
            (fun S hS ↦ by
              rw [mem_filter] at hS ⊢
              refine ⟨mem_univ _, ?_⟩
              induction e using Sym2.ind with
              | _ j₁ j₂ =>
                rw [mem_triangleEdges_iff] at hS ⊢
                exact ⟨fun h ↦ hS.2.1 (castE.injective h),
                  mem_map_of_mem _ hS.2.2.1, mem_map_of_mem _ hS.2.2.2⟩)
            (fun _ _ _ _ h ↦ Finset.map_injective castE.toEmbedding h)
            (fun S₂ hS₂ ↦ ⟨S₂.map castE.symm.toEmbedding, ?_, by ext x; simp⟩)
            (fun _ _ ↦ rfl)
          rw [mem_filter] at hS₂ ⊢
          refine ⟨mem_univ _, ?_⟩
          induction e using Sym2.ind with
          | _ j₁ j₂ =>
            simp only [Sym2.map_pair_eq, mem_triangleEdges_iff] at hS₂ ⊢
            exact ⟨fun h ↦ hS₂.2.1 (congrArg castE h),
              by simpa using mem_map_of_mem castE.symm.toEmbedding hS₂.2.2.1,
              by simpa using mem_map_of_mem castE.symm.toEmbedding hS₂.2.2.2⟩
        refine ⟨w', ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
        · intro S hS
          have hc2 := hw2.1.1 _ hS
          rw [isNClique_iff]
          refine ⟨fun j₁ hj₁ j₂ hj₂ hne ↦ ?_, by simpa using hc2.card_eq⟩
          have hadj2 := hc2.isClique (mem_map_of_mem _ hj₁) (mem_map_of_mem _ hj₂)
            (fun h ↦ hne (castE.injective h))
          simpa [Gu2] using hadj2
        · intro e; rw [hload_tr e]; exact hw2.1.2 _
        · intro S; exact hw2.2.1 _
        · unfold uncoveredWeight
          have hsum_tr : ∑ e ∈ Gu.edgeFinset, (1 - (edgeLoad w' e : ℝ)) = uncoveredWeight Gu2 w2 := by
            unfold uncoveredWeight
            refine Finset.sum_bij (fun e _ ↦ Sym2.map castE e)
              (fun e he ↦ by
                rw [mem_edgeFinset] at he ⊢
                induction e using Sym2.ind with | _ a b => simpa [Gu2] using he)
              (fun _ _ _ _ h ↦ Sym2.map.injective castE.injective h)
              (fun e₂ he₂ ↦ ⟨Sym2.map castE.symm e₂,
                by rw [mem_edgeFinset] at he₂ ⊢; induction e₂ using Sym2.ind with | _ a b => exact he₂,
                by induction e₂ using Sym2.ind with | _ a b => simp⟩)
              (fun e _ ↦ by rw [hload_tr e])
          rw [hsum_tr]; exact hw2.2.2
    obtain ⟨w', hw'⟩ := hex_Gu
    refine ⟨pushPacking emb_u w', ?_, fun T ↦ pushPacking_le emb_u hw'.2.1 (by norm_num) T, ?_, ?_⟩
    · intro T hT
      dsimp [pushPacking] at hT
      split_ifs at hT with hsub
      have hcl' := hw'.1.1 _ hT
      have hmapT : (T.preimage emb_u (Set.injOn_of_injective emb_u.injective)).map emb_u = T := by
        ext x; simp only [mem_map, mem_preimage]
        refine ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hx ↦ ?_⟩
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hsub hx); exact ⟨k, hx, rfl⟩
      have hEu_all : ∀ e ∈ triangleEdges T, e ∈ E_u u := by
        intro e he
        induction e using Sym2.ind with
        | _ v₁ v₂ =>
          rw [mem_triangleEdges_iff] at he
          obtain ⟨k₁, hk₁, rfl⟩ := mem_map.mp (hmapT ▸ he.2.1)
          obtain ⟨k₂, hk₂, rfl⟩ := mem_map.mp (hmapT ▸ he.2.2)
          have hne_k : k₁ ≠ k₂ := fun h ↦ he.1 (congrArg emb_u h)
          have hadj_Gu : Gu.Adj k₁ k₂ := hcl'.isClique hk₁ hk₂ hne_k
          exact hadj_Gu.1
      refine ⟨?_, hEu_all⟩
      rw [isNClique_iff]
      refine ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, by rw [← hmapT, card_map]; exact hcl'.card_eq⟩
      have he_in := hEu_all s(v₁, v₂) (mem_triangleEdges_iff.mpr ⟨hne, hv₁, hv₂⟩)
      exact mem_edgeFinset.mp (mem_filter.mp (mem_sdiff.mp he_in).1).1
    · intro e
      induction e using Sym2.ind with
      | _ v₁ v₂ =>
        by_cases heEu : s(v₁, v₂) ∈ E_u u
        · rw [if_pos heEu]
          have he1 := (mem_sdiff.mp heEu).1 |> mem_filter.mp
          let j₁ := eVu.symm ⟨v₁, he1.2 v₁ (by simp)⟩
          let j₂ := eVu.symm ⟨v₂, he1.2 v₂ (by simp)⟩
          have hm1 : emb_u j₁ = v₁ := by simp [emb_u, j₁]
          have hm2 : emb_u j₂ = v₂ := by simp [emb_u, j₂]
          rw [← hm1, ← hm2, pushPacking_edgeLoad_map]
          exact_mod_cast hw'.1.2 s(j₁, j₂)
        · rw [if_neg heEu]
          by_cases hboth : v₁ ∈ Finset.univ.image emb_u ∧ v₂ ∈ Finset.univ.image emb_u
          · obtain ⟨j₁, _, rfl⟩ := mem_image.mp hboth.1
            obtain ⟨j₂, _, rfl⟩ := mem_image.mp hboth.2
            rw [pushPacking_edgeLoad_map]
            have hnotGu : s(j₁, j₂) ∉ Gu.edgeSet := fun h ↦ heEu h.1
            simp [edgeLoad_eq_zero_of_not_mem_edgeSet hw'.1.1 hnotGu]
          · rw [not_and_or] at hboth
            simp [pushPacking_edgeLoad_outside emb_u w' hboth]
    · -- Uncovered weight on E_u u equals uncoveredWeight Gu w' ≤ a - r u!
      have hEqUnc : ∑ e ∈ E_u u, (1 - (edgeLoad (pushPacking emb_u w') e : ℝ)) =
          uncoveredWeight Gu w' := by
        unfold uncoveredWeight
        symm
        refine Finset.sum_bij (fun e _ ↦ Sym2.map emb_u e)
          (fun e he ↦ by rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ a b => exact he.1)
          (fun _ _ _ _ h ↦ Sym2.map.injective emb_u.injective h)
          (fun e he ↦ ?_)
          (fun e _ ↦ by
            induction e using Sym2.ind with
            | _ j₁ j₂ => simp [pushPacking_edgeLoad_map])
        have he1 := (mem_sdiff.mp he).1 |> mem_filter.mp
        induction e using Sym2.ind with
        | _ v₁ v₂ =>
          let j₁ := eVu.symm ⟨v₁, he1.2 v₁ (by simp)⟩
          let j₂ := eVu.symm ⟨v₂, he1.2 v₂ (by simp)⟩
          have hmap : Sym2.map emb_u s(j₁, j₂) = s(v₁, v₂) := by simp [emb_u, j₁, j₂]
          refine ⟨s(j₁, j₂), ?_, hmap⟩
          rw [mem_edgeFinset]
          refine ⟨by simpa [hmap] using he, fun hEq ↦ (mem_edgeFinset.mp he1.1).ne ?_⟩
          have := congrArg emb_u hEq; simpa [emb_u, j₁, j₂] using this
      rw [hEqUnc]
      exact hw'.2.2
  choose ω_sub hω_supp hω_heavy hω_load hω_uncov using fun (u : {u // u ∈ U}) ↦ hex_ω_u u.1 u.2
  -- Sum W T := ∑ u : U, ω_sub u T and scale by D := (U.card - 2 : ℝ) > 0 via isBoundedUncoveredPacking_of_scaled_sum!
  let W : Finset (Fin n) → ℝ≥0 := fun T ↦ ∑ u : {u // u ∈ U}, ω_sub u T
  let D : ℝ := ((U.card - 2 : ℕ) : ℝ)
  have hD_pos : 0 < D := by exact_mod_cast (show 0 < U.card - 2 by omega)
  refine ⟨fun T ↦ Real.toNNReal (1 / D) * W T,
    isBoundedUncoveredPacking_of_scaled_sum G hD_pos W ?_ ?_ ?_ ?_⟩
  · intro T hne
    obtain ⟨u, _, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hω_supp u T hu_ne).1
  · -- Every triangle T is active in at most U.card - 2 subgraphs (since every triangle of G contains an edge e ∈ G.edgeFinset, which is in U.card - 2 sets E_u u!)
    intro T
    dsimp [W]
    rw [NNReal.coe_sum]
    by_cases hT0 : ∀ u : {u // u ∈ U}, ω_sub u T = 0
    · simp only [hT0, NNReal.coe_zero, sum_const_zero]
      positivity
    · push Not at hT0
      obtain ⟨u₀, hu₀⟩ := hT0
      have hclT := (hω_supp u₀ T hu₀).1
      obtain ⟨x, y, z, hxy, _, _, rfl⟩ := is3Clique_iff.mp hclT
      have he_in : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr hxy
      have he_T : s(x, y) ∈ triangleEdges ({x, y, z} : Finset (Fin n)) := by
        rw [mem_triangleEdges_iff]; exact ⟨hxy.ne, by simp, by simp⟩
      let Active := (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ s(x, y) ∈ E_u u.1)
      have hAct_card : Active.card = U.card - 2 := by
        rw [← hEdge_mult s(x, y) he_in]
        refine Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, (mem_filter.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)
      have hsum_Act : ∑ u : {u // u ∈ U}, (ω_sub u {x, y, z} : ℝ) =
          ∑ u ∈ Active, (ω_sub u {x, y, z} : ℝ) := by
        refine Finset.sum_subset (subset_univ _) fun u _ hnot ↦ ?_
        simp only [Active, mem_filter, mem_univ, true_and] at hnot
        by_contra hne
        have hne' : ω_sub u {x, y, z} ≠ 0 := NNReal.coe_ne_zero.mp hne
        exact hnot ((hω_supp u {x, y, z} hne').2 s(x, y) he_T)
      rw [hsum_Act]
      calc
        ∑ u ∈ Active, (ω_sub u {x, y, z} : ℝ) ≤ ∑ _u ∈ Active, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ hω_heavy u _
        _ = D * (1 / 2) := by simp [D, hAct_card, nsmul_eq_mul]
  · intro e
    have hloadW : (edgeLoad W e : ℝ) = ∑ u : {u // u ∈ U}, (edgeLoad (ω_sub u) e : ℝ) := by
      unfold edgeLoad W
      push_cast
      rw [Finset.sum_comm]
    rw [hloadW]
    by_cases heG : e ∈ G.edgeFinset
    · calc
        ∑ u : {u // u ∈ U}, (edgeLoad (ω_sub u) e : ℝ)
          ≤ ∑ u : {u // u ∈ U}, (if e ∈ E_u u.1 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun u _ ↦ hω_load u e
        _ = ((U.filter (fun u ↦ e ∈ E_u u)).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
            congr 1
            refine Finset.card_bij (fun u _ ↦ u.1)
              (fun u hu ↦ mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun u hu ↦ ⟨⟨u, (mem_filter.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)
        _ = D := by rw [hEdge_mult e heG]
    · have hz : ∑ u : {u // u ∈ U}, (edgeLoad (ω_sub u) e : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hnotEu : e ∉ E_u u.1 := fun h ↦ heG (mem_filter.mp (mem_sdiff.mp h).1).1
        have hle0 := hω_load u e
        rw [if_neg hnotEu] at hle0
        linarith [NNReal.coe_nonneg (edgeLoad (ω_sub u) e)]
      rw [hz]; exact hD_pos.le
  · -- Total uncovered weight: ∑_{e ∈ E(G)} (D - load_W(e)) = ∑_{u ∈ U} ∑_{e ∈ E_u u} (1 - load_{ω_u}(e)) ≤ ∑_{u ∈ U} (a - r u) ≤ (|U| - 2) * a!
    have hloadW : ∀ e, (edgeLoad W e : ℝ) = ∑ u : {u // u ∈ U}, (edgeLoad (ω_sub u) e : ℝ) := by
      intro e; unfold edgeLoad W; push_cast; rw [Finset.sum_comm]
    have hswap : ∑ e ∈ G.edgeFinset, (D - (edgeLoad W e : ℝ)) =
        ∑ u : {u // u ∈ U}, ∑ e ∈ E_u u.1, (1 - (edgeLoad (ω_sub u) e : ℝ)) := by
      trans ∑ e ∈ G.edgeFinset, ∑ u : {u // u ∈ U},
          ((if e ∈ E_u u.1 then (1 : ℝ) else 0) - (edgeLoad (ω_sub u) e : ℝ))
      · refine Finset.sum_congr rfl fun e heG ↦ ?_
        rw [Finset.sum_sub_distrib, ← hloadW e]
        congr 1
        have hm := hEdge_mult e heG
        have hc : ∑ u : {u // u ∈ U}, (if e ∈ E_u u.1 then (1 : ℝ) else 0) =
            ((U.filter (fun u ↦ e ∈ E_u u)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
          congr 1
          refine Finset.card_bij (fun u _ ↦ u.1)
            (fun u hu ↦ mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun u hu ↦ ⟨⟨u, (mem_filter.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)
        rw [hc, hm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hsubE : E_u u.1 ⊆ G.edgeFinset := fun e he ↦ (mem_filter.mp (mem_sdiff.mp he).1).1
        rw [← Finset.sum_subset hsubE]
        · refine Finset.sum_congr rfl fun e he ↦ by simp [he]
        · intro e _ hnot
          have hle0 := hω_load u e
          rw [if_neg hnot] at hle0
          have h0 : (edgeLoad (ω_sub u) e : ℝ) = 0 :=
            le_antisymm hle0 (NNReal.coe_nonneg _)
          simp [hnot, h0]
    rw [hswap]
    calc
      ∑ u : {u // u ∈ U}, ∑ e ∈ E_u u.1, (1 - (edgeLoad (ω_sub u) e : ℝ))
        ≤ ∑ u : {u // u ∈ U}, ((a - r u.1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ hω_uncov u
      _ = ∑ u ∈ U, ((a - r u : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ⟨⟨u, hu⟩, mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
      _ ≤ D * (a : ℝ) := by
          have hr_le : ∀ u ∈ U, r u ≤ a := fun u _ ↦ min_le_left _ _
          have hsum_nat : (∑ u ∈ U, (a - r u)) + ∑ u ∈ U, r u = U.card * a := by
            rw [← Finset.sum_add_distrib]
            trans ∑ _u ∈ U, a
            · refine Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hr_le u hu)
            · simp [smul_eq_mul]
          have hle_nat : ∑ u ∈ U, (a - r u) ≤ (U.card - 2) * a := by
            have h2a : 2 * a ≤ ∑ u ∈ U, r u := hsum_r
            have hmul : (U.card - 2) * a + 2 * a = U.card * a := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ U.card)]
            omega
          have hle_R : ((∑ u ∈ U, (a - r u) : ℕ) : ℝ) ≤ (((U.card - 2) * a : ℕ) : ℝ) :=
            Nat.cast_le.mpr hle_nat
          simpa [D, Nat.cast_sum, Nat.cast_mul] using hle_R

/-- $S_Z$-symmetric decomposition package produced from the inductive hypothesis on $G \setminus \{z\}$

end FourCaseInduction

end Erdos76
