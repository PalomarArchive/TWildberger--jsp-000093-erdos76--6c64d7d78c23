module

public import Erdos76.NFour1_PrelimsAndOre

/-!
# Companion Paper Formalization (`arXiv:2008.05313` §4.1): Case 1 High Co-Degree Wheel Reduction
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section Case1Helpers

lemma sum_le_sum_of_injOn' {α β R : Type*} [DecidableEq β] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {s : Finset α} {t : Finset β} {f : α → R} {g : β → R}
    (e : α → β) (hmem : ∀ x ∈ s, e x ∈ t)
    (hinj : ∀ x₁ ∈ s, ∀ x₂ ∈ s, e x₁ = e x₂ → x₁ = x₂)
    (hle : ∀ x ∈ s, f x ≤ g (e x)) (hnn : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  classical
  refine Finset.sum_le_sum_of_injOn (e := e)
    (fun x₁ hx₁ x₂ hx₂ h ↦ hinj x₁ (mem_coe.mp hx₁) x₂ (mem_coe.mp hx₂) h)
    (Finset.image_subset_iff.mpr hmem)
    hle
    (fun y hy _ ↦ hnn y hy)

lemma card_compl_adj_filter_eq_codeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ((Finset.univ : Finset V).filter (fun v ↦ Gᶜ.Adj u v)).card = codeg G u := by
  simp [codeg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset]

end Case1Helpers

/-! ### 7. Four-Case Inductive Proof of Theorem 2.1 (`thm_n_four_a`, `arXiv:2008.05313` §4) -/

section FourCaseInduction

/-- Induced neighborhood graph $G[N_G(u)]$, transported to `Fin (G.degree u)` via `equivFin`. -/
noncomputable def neighborSubgraphFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : SimpleGraph (Fin (G.degree u)) :=
  (G.induce (G.neighborFinset u : Set (Fin n))).comap
    ((G.neighborFinset u).equivFin.trans
      (finCongr (G.card_neighborFinset_eq_degree u))).symm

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
        exact card_compl_adj_filter_eq_codeg G u
      have hMGN_card : M_GN.card = numMissingEdges GN :=
        Finset.card_image_of_injective _ hf_inj
      have hdisj : Disjoint M_GN M_u := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp he₁
        obtain ⟨v, hv, hev⟩ := mem_image.mp he₂
        induction e₀ using Sym2.ind with
        | _ i j =>
          simp only [fEmb, Sym2.map_mk, Sym2.eq_iff] at hev
          have hi : G.Adj u (eN i).1 := (G.mem_neighborFinset _ _).mp (eN i).2
          have hj : G.Adj u (eN j).1 := (G.mem_neighborFinset _ _).mp (eN j).2
          rcases hev with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact (hi.ne h1).elim
          · exact (hj.ne h2).elim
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
        rfl
      omega
    obtain ⟨cyc, α, hα_le, hα_card⟩ := cor_hamilton_defect hd3 GN hGN_miss
    -- Map cycle vertices x i := (eN (cyc i)).1 ∈ N_G(u) and transport G \ {u} to Fin (n - 1)
    let x : Fin d → Fin n := fun i ↦ (eN (cyc i)).1
    have hx_inj : Function.Injective x := fun i j h ↦ cyc.injective (eN.injective (Subtype.ext h))
    have hx_adj_u : ∀ i : Fin d, G.Adj u (x i) := fun i ↦ (G.mem_neighborFinset _ _).mp (eN (cyc i)).2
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
    let embV : Fin (n - 1) ↪ Fin n := eV.toEmbedding.trans (Function.Embedding.subtype _)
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
              simp only [fMap, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at hev
              have h1 : (eV j₁).1 ≠ u := (mem_erase.mp (eV j₁).2).1
              have h2 : (eV j₂).1 ≠ u := (mem_erase.mp (eV j₂).2).1
              rcases hev with ⟨e1, _⟩ | ⟨e2, _⟩
              · exact h1 e1.symm
              · exact h2 e2.symm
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
                    simp only [Sym2.map_mk, Sym2.eq_iff] at ha
                    rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact (mem_erase.mp (eV j₁).2).1 h1
                    · exact (mem_erase.mp (eV j₂).2).1 h2
                simp only [hnot1, false_or, M_u, mem_image, mem_filter, mem_univ, true_and]
                constructor
                · rintro ⟨w, hw, hwEq⟩
                  rw [Sym2.eq_iff] at hwEq
                  rcases hwEq with ⟨_, rfl⟩ | ⟨_, h2⟩
                  · exact hw
                  · exact False.elim (hw.1 h2.symm)
                · intro hc; exact ⟨v₂, hc, rfl⟩
              · by_cases hv2 : v₂ = u
                · subst hv2
                  have hnot1 : ¬ ∃ a ∈ GUᶜ.edgeFinset,
                      Sym2.map embV a = s(v₁, v₂) := by
                    rintro ⟨a, _, ha⟩
                    induction a using Sym2.ind with
                    | _ j₁ j₂ =>
                      simp only [Sym2.map_mk, Sym2.eq_iff] at ha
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
                    rcases hEq with ⟨h1, _⟩ | ⟨h2, _⟩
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
                      simp only [Sym2.map_mk, Sym2.eq_iff] at haEq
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
            exact card_compl_adj_filter_eq_codeg G u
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
              have hnotE : Sym2.map embV e ∉ G.edgeFinset := he.2
              simp only [φ', hd, hnotE, ↓reduceIte, sub_zero]
            · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hEqSet]
              rfl
          have hedge : ∑ e ∈ (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ Sym2.map embV e ∈ G.edgeFinset),
              (1 - φ' e) = (cycEdges.card : ℝ) / 2 := by
            let E_in := (offDiagSym2 (Fin (n - 1))).filter (fun e ↦ Sym2.map embV e ∈ G.edgeFinset)
            rw [← Finset.sum_filter_add_sum_filter_not E_in (fun e ↦ Sym2.map embV e ∈ cycEdges)]
            have hz : ∑ e ∈ E_in.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges), (1 - φ' e) = 0 := by
              refine Finset.sum_eq_zero fun e he ↦ ?_
              simp only [E_in, mem_filter, mem_offDiagSym2_iff] at he
              simp only [φ', he.1.1, he.1.2, he.2, ↓reduceIte, sub_self]
            rw [hz, add_zero]
            have hhalf : ∑ e ∈ E_in.filter (fun e ↦ Sym2.map embV e ∈ cycEdges), (1 - φ' e) =
                ((E_in.filter (fun e ↦ Sym2.map embV e ∈ cycEdges)).card : ℝ) * (1 / 2 : ℝ) := by
              trans ∑ _e ∈ E_in.filter (fun e ↦ Sym2.map embV e ∈ cycEdges), (1 / 2 : ℝ)
              · refine Finset.sum_congr rfl fun e he ↦ ?_
                simp only [E_in, mem_filter, mem_offDiagSym2_iff] at he
                simp only [φ', he.1.1, he.1.2, he.2, ↓reduceIte]
                norm_num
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
      (if u ∉ T then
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
      · simp only [w, hwheel, ↓reduceIte, add_zero] at hT
        have huT : u ∉ T := fun h ↦ hT (by simp [h])

        simp only [huT, not_false_eq_true, ↓reduceIte] at hT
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
        by_contra hnot
        have hnotE : Sym2.map embV s(j₁, j₂) ∉ G.edgeFinset := by
          simpa [mem_edgeFinset] using hnot
        simp only [φ', hnotE, ↓reduceIte] at hφ_pos
        split_ifs at hφ_pos <;> linarith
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
          rw [hz]; exact zero_le
        · -- Both cases load ≤ 1 hold directly from hw'.2.1 and wheel degree ≤ 2
          by_cases hu_inc : u = v₁ ∨ u = v₂
          · -- Incident to u: w' contributes 0, wheelTris contributes at most 2 * (1/2) = 1
            have hw'_zero : ∀ T : Finset (Fin n), s(v₁, v₂) ∈ triangleEdges T →
                (if u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0) = 0 := by
              intro T hTe
              rw [mem_triangleEdges_iff] at hTe
              have huT : u ∈ T := by rcases hu_inc with rfl | rfl <;> [exact hTe.2.1; exact hTe.2.2]
              simp [huT]
            unfold edgeLoad
            simp only [w]
            calc
              ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T,
                  ((if u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0) +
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
                  · simp [v_other, Ne.symm hdiag_e, Sym2.eq_swap]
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
                  · obtain ⟨k, hk_eq⟩ := hex_i
                    let k_prev : Fin d := ⟨(k.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
                    have hsub2 : S_wheel ⊆ ({({u, x k, x (finNext (by omega) k)} : Finset (Fin n)),
                        ({u, x k_prev, x (finNext (by omega) k_prev)} : Finset (Fin n))} : Finset _) := by
                      intro T hT
                      simp only [S_wheel, wheelTris, mem_filter, mem_image, mem_triangleEdges_iff,
                        ← hk_eq] at hT
                      obtain ⟨⟨i, _, rfl⟩, _, _, hxk⟩ := hT
                      simp only [mem_insert, mem_singleton] at hxk ⊢
                      rcases hxk with hux | h1 | h2
                      · exact False.elim ((hx_adj_u k).ne hux.symm)
                      · left; rw [hx_inj h1.symm]
                      · right
                        have hik : i = k_prev := by
                          have hi_lt := i.isLt
                          have hv : (i.val + 1) % d = k.val := congrArg Fin.val (hx_inj h2.symm)
                          ext; dsimp [k_prev]
                          by_cases hlast : i.val + 1 = d
                          · rw [hlast, Nat.mod_self] at hv
                            rw [← hv, zero_add, Nat.mod_eq_of_lt (by omega)]
                            omega
                          · have hlt1 : i.val + 1 < d := by omega
                            rw [Nat.mod_eq_of_lt hlt1] at hv
                            rw [← hv]
                            have hsum : i.val + 1 + d - 1 = i.val + d := by omega
                            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
                        rw [hik]
                    exact (Finset.card_le_card hsub2).trans
                      ((card_insert_le _ _).trans (by simp))
                  · push Not at hex_i
                    have hemp : S_wheel = ∅ := by
                      ext T
                      simp only [S_wheel, wheelTris, mem_filter, mem_image, notMem_empty,
                        iff_false, mem_triangleEdges_iff]
                      rintro ⟨⟨i, _, rfl⟩, hne_uv, _, hmem⟩
                      simp only [mem_insert, mem_singleton] at hmem
                      rcases hmem with h0 | h1 | h2
                      · exact hne_uv h0.symm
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
            let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm hu_inc.1), mem_univ _⟩⟩
            let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm hu_inc.2), mem_univ _⟩⟩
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
                    ((if u ∉ T then w' (T.preimage embV (Set.injOn_of_injective embV.injective)) else 0 : ℝ≥0) : ℝ) =
                    ∑ T ∈ S₁, (w' (T.preimage embV (Set.injOn_of_injective embV.injective)) : ℝ) := by
                  rw [Finset.sum_filter]
                  symm
                  rw [Finset.sum_filter, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun T _ ↦ ?_
                  by_cases hs : s(v₁, v₂) ∈ triangleEdges T
                  · simp only [hs, ↓reduceIte]
                    by_cases huT : u ∉ T
                    · by_cases hc3 : T.card = 3
                      · simp [huT, hc3]
                      · simp only [huT, not_false_eq_true, hc3, and_false, ↓reduceIte]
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
                refine sum_le_sum_of_injOn'
                  (fun T ↦ T.preimage embV (Set.injOn_of_injective embV.injective))
                  (fun T hT ↦ ?_)
                  (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
                  (fun _ _ ↦ le_rfl)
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
                · simp only [hcyc, ↓reduceIte]
                  -- Only T = {u, v₁, v₂} can be in wheelTris and contain s(v₁, v₂)
                  let Sw := wheelTris.filter (fun T ↦ s(v₁, v₂) ∈ triangleEdges T)
                  have hsub1 : Sw ⊆ {({u, v₁, v₂} : Finset (Fin n))} := by
                    intro T hT
                    simp only [Sw, wheelTris, mem_filter, mem_image, mem_triangleEdges_iff] at hT
                    obtain ⟨⟨i, _, rfl⟩, _, hv1T, hv2T⟩ := hT
                    rw [mem_singleton]
                    ext z
                    simp only [mem_insert, mem_singleton] at hv1T hv2T ⊢
                    have hv1' : v₁ = x i ∨ v₁ = x (finNext (by omega) i) := hv1T.resolve_left (Ne.symm hu_inc.1)
                    have hv2' : v₂ = x i ∨ v₂ = x (finNext (by omega) i) := hv2T.resolve_left (Ne.symm hu_inc.2)
                    rcases hv1' with rfl | rfl <;> rcases hv2' with h | h
                    · exact False.elim (hdiag_e h.symm)
                    · rw [h]
                    · rw [← h]
                      constructor <;>
                      · rintro (h0 | h0 | h0)
                        · exact Or.inl h0
                        · exact Or.inr (Or.inr h0)
                        · exact Or.inr (Or.inl h0)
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
                · simp only [hcyc, ↓reduceIte]
                  refine le_of_eq (Finset.sum_eq_zero fun T hT ↦ ?_)
                  rw [mem_filter, mem_triangleEdges_iff] at hT
                  have hnotW : T ∉ wheelTris := by
                    intro hwT
                    obtain ⟨i, hi, rfl⟩ := mem_image.mp hwT
                    apply hcyc
                    rw [mem_image]
                    refine ⟨i, hi, ?_⟩
                    simp only [mem_insert, mem_singleton] at hT
                    have h1 := hT.2.2.1.resolve_left (Ne.symm hu_inc.1)
                    have h2 := hT.2.2.2.resolve_left (Ne.symm hu_inc.2)
                    rw [Sym2.eq_iff]
                    rcases h1 with rfl | rfl <;> rcases h2 with h | h
                    · exact False.elim (hdiag_e h.symm)
                    · left; exact ⟨rfl, h.symm⟩
                    · right; exact ⟨h.symm, rfl⟩
                    · exact False.elim (hdiag_e h.symm)
                  simp [hnotW]
            have hbound' := hw'.2.1 s(j₁, j₂)
            have hnot_diag_j : ¬ s(j₁, j₂).IsDiag := by
              rw [Sym2.mk_isDiag_iff]
              intro h; exact hdiag_e (by have := congrArg embV h; simpa [embV, j₁, j₂] using this)
            dsimp only [φ'] at hbound'
            simp only [hnot_diag_j, ↓reduceIte] at hbound'
            have h1R : (edgeLoad w s(v₁, v₂) : ℝ) ≤ 1 := by
              by_cases hG : Sym2.map embV s(j₁, j₂) ∈ G.edgeFinset
              · simp only [hG, ↓reduceIte] at hbound'
                rw [hmap_e] at hbound'
                split_ifs at hbound' with hC
                · simp only [hC, ↓reduceIte] at hload_bound; linarith
                · simp only [hC, ↓reduceIte] at hload_bound; linarith
              · simp only [hG, ↓reduceIte] at hbound'
                have hnotC : s(v₁, v₂) ∉ cycEdges := by
                  intro hc
                  obtain ⟨i, hi, heq⟩ := mem_image.mp hc
                  exact hG (hmap_e.symm ▸ heq ▸ mem_edgeFinset.mpr (mem_filter.mp hi).2)
                simp only [hnotC, ↓reduceIte] at hload_bound; linarith
            exact_mod_cast h1R
    · -- No heavy triangles: u ∉ T gives w'(preimage) ≤ 1/2, u ∈ T gives wheel weight ≤ 1/2!
      intro T
      dsimp [w]
      by_cases huT : u ∉ T
      · have hnotW : T ∉ wheelTris := by
          intro hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw; exact huT (by simp)
        simp only [huT, not_false_eq_true, hnotW, ↓reduceIte, NNReal.coe_zero, add_zero]
        exact hw'.2.2.1 _
      · simp only [huT, ↓reduceIte, NNReal.coe_zero, zero_add]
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
        · simp only [w, hwT, ↓reduceIte, add_zero] at hT
          have huT : u ∉ T := fun h ↦ hT (by simp [h])
          simp only [huT, not_false_eq_true, ↓reduceIte] at hT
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
          refine sum_le_sum_of_injOn' (fun S ↦ S.map embV)
            (fun _ _ ↦ mem_univ _)
            (fun S₁ _ S₂ _ h ↦ Finset.map_injective embV h)
            (fun S _ ↦ ?_)
            (fun _ _ ↦ NNReal.coe_nonneg _)
          have hu_not : u ∉ S.map embV := by
            simp only [mem_map, not_exists, not_and]
            intro j _ hEq
            exact (mem_erase.mp (eV j).2).1 hEq
          simp only [hu_not, not_false_eq_true, ↓reduceIte]
          have hpre : ((S.map embV).preimage embV (Set.injOn_of_injective embV.injective)) = S := by
            ext j; simp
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
              exact finNext_two_cycle_false hd3 (hx_inj h2) (hx_inj h1).symm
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
              exact finNext_two_cycle_false hd3 (hx_inj h2) (hx_inj h1).symm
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
          simp only [φ', hnot, ↓reduceIte] at hle0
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
              simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
              exact ⟨((mem_erase.mp (eV j₁).2).1).symm, ((mem_erase.mp (eV j₂).2).1).symm⟩
          · simp only [E_non_u, mem_filter, mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ v₁ v₂ =>
              simp only [Sym2.mem_iff, not_or] at he
              let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm he.2.1), mem_univ _⟩⟩
              let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm he.2.2), mem_univ _⟩⟩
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
              simp only [φ', he.1.1, he.1.2, he.2, ↓reduceIte]
            · simp [nsmul_eq_mul]
          have h2 : ∑ e ∈ preE.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges), φ' e =
              ((preE.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges)).card : ℝ) := by
            trans ∑ _e ∈ preE.filter (fun e ↦ ¬ Sym2.map embV e ∈ cycEdges), (1 : ℝ)
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              simp only [preE, mem_filter, mem_offDiagSym2_iff] at he
              simp only [φ', he.1.1, he.1.2, he.2, ↓reduceIte]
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
          · simp only [w, hwT, ↓reduceIte, add_zero] at hT
            have huT : u ∉ T := fun h ↦ hT (by simp [h])
            simp only [huT, not_false_eq_true, ↓reduceIte] at hT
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
            by_contra hnot
            have hnotE : Sym2.map embV s(j₁, j₂) ∉ G.edgeFinset := by
              simpa [mem_edgeFinset] using hnot
            simp only [φ', hnotE, ↓reduceIte] at hp
            split_ifs at hp <;> linarith
        simp [edgeLoad_eq_zero_of_not_mem_edgeSet hsuppG hnot]
      rw [huncov]
      rw [Nat.cast_sub hα_le] at h3w'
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
        exact card_compl_adj_filter_eq_codeg G u
      rw [← hc]
      exact (Finset.card_le_card hsub).trans (by rfl)
    have h3_sub_d_le_a : 3 - d ≤ a := by omega
    let Vrem := (Finset.univ : Finset (Fin n)).erase u
    let eV : Fin (n - 1) ≃ {v // v ∈ Vrem} :=
      (Vrem.equivFin.trans (finCongr (by simp [Vrem]))).symm
    let embV : Fin (n - 1) ↪ Fin n := eV.toEmbedding.trans (Function.Embedding.subtype _)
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
            simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
            exact ⟨((mem_erase.mp (eV j₁).2).1).symm, ((mem_erase.mp (eV j₂).2).1).symm⟩
        · simp only [E_non_u, mem_filter, mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ v₁ v₂ =>
            simp only [Sym2.mem_iff, not_or] at he
            let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm he.2.1), mem_univ _⟩⟩
            let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm he.2.2), mem_univ _⟩⟩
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
        have huT : u ∉ T := fun h ↦ hT (by simp [h])

        simp only [huT, not_false_eq_true, ↓reduceIte] at hT
        have hcl' := hw'.1.1 _ hT
        have hmapT : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
          ext z; simp only [mem_map, mem_preimage]
          refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hz ↦ ?_⟩
          have hzne : z ≠ u := fun h ↦ huT (h ▸ hz)
          exact ⟨eV.symm ⟨z, mem_erase.mpr ⟨hzne, mem_univ _⟩⟩, by simp [embV, hz], by simp [embV]⟩
        rw [← hmapT, isNClique_iff]
        refine ⟨fun x₁ hx₁ x₂ hx₂ hne ↦ ?_, by rw [card_map]; exact hcl'.card_eq⟩
        obtain ⟨k₁, hk₁, rfl⟩ := mem_map.mp hx₁
        obtain ⟨k₂, hk₂, rfl⟩ := mem_map.mp hx₂
        exact hcl'.isClique hk₁ hk₂ (fun h ↦ hne (congrArg embV h))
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
            rw [hz]; exact zero_le
          · push Not at hu_inc
            let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm hu_inc.1), mem_univ _⟩⟩
            let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm hu_inc.2.1), mem_univ _⟩⟩
            have hle : edgeLoad w s(v₁, v₂) ≤ edgeLoad w' s(j₁, j₂) := by
              unfold edgeLoad
              let S₁ := ((Finset.univ : Finset (Finset (Fin n))).filter
                (fun T ↦ s(v₁, v₂) ∈ triangleEdges T)).filter (fun T ↦ u ∉ T)
              have h1 : ∑ T : Finset (Fin n) with s(v₁, v₂) ∈ triangleEdges T, w T =
                  ∑ T ∈ S₁, w' (T.preimage embV (Set.injOn_of_injective embV.injective)) := by
                rw [Finset.sum_filter]
                symm
                rw [Finset.sum_filter, Finset.sum_filter]
              rw [h1]
              refine sum_le_sum_of_injOn'
                (fun T ↦ T.preimage embV (Set.injOn_of_injective embV.injective))
                (fun T hT ↦ ?_)
                (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
                (fun _ _ ↦ le_rfl)
                (fun _ _ ↦ by positivity)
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
      · intro T; dsimp [w]; split_ifs <;> [norm_num; exact hw'.2.1 _]
      · rw [uncoveredWeight_eq_card_sub_three_mul hpack]
        have hfw : fractionalWeight w' ≤ fractionalWeight w := by
          unfold fractionalWeight
          refine sum_le_sum_of_injOn' (fun S ↦ S.map embV)
            (fun _ _ ↦ mem_univ _)
            (fun S₁ _ S₂ _ h ↦ Finset.map_injective embV h)
            (fun S _ ↦ ?_)
            (fun _ _ ↦ NNReal.coe_nonneg _)
          have hu_not : u ∉ S.map embV := by
            simp only [mem_map, not_exists, not_and]
            intro j _ hEq; exact (mem_erase.mp (eV j).2).1 hEq
          dsimp [w]
          simp only [hu_not, not_false_eq_true, ↓reduceIte]
          have hpre : (S.map embV).preimage embV (Set.injOn_of_injective embV.injective) = S := by
            ext j; simp
          rw [hpre]
        have hu0 := hw'.2.2
        rw [uncoveredWeight_eq_card_sub_three_mul hw'.1] at hu0
        push_cast at hu0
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
      have hv1_adj_u : G.Adj u v₁ := (G.mem_neighborFinset _ _).mp (show v₁ ∈ G.neighborFinset u by rw [hN_eq]; simp)
      have hv2_adj_u : G.Adj u v₂ := (G.mem_neighborFinset _ _).mp (show v₂ ∈ G.neighborFinset u by rw [hN_eq]; simp)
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
        · simp only [w, hEq, ↓reduceIte, add_zero] at hT
          have huT : u ∉ T := fun h ↦ hT (by simp [h])

          simp only [huT, not_false_eq_true, ↓reduceIte] at hT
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
            rw [hz]; exact zero_le
          · by_cases hu_inc : u = x₁ ∨ u = x₂
            · unfold edgeLoad
              have hle : ∑ T : Finset (Fin n) with s(x₁, x₂) ∈ triangleEdges T, w T ≤ (1 : ℝ≥0) / 2 := by
                calc
                  ∑ T : Finset (Fin n) with s(x₁, x₂) ∈ triangleEdges T, w T
                    ≤ ∑ T : Finset (Fin n), (if T = T₀ then ((1 : ℝ≥0) / 2) else 0) := by
                      rw [Finset.sum_filter]
                      refine Finset.sum_le_sum fun T _ ↦ ?_
                      by_cases hs : s(x₁, x₂) ∈ triangleEdges T
                      · simp only [hs, ↓reduceIte]
                        have huT : u ∈ T := by
                          rw [mem_triangleEdges_iff] at hs
                          rcases hu_inc with rfl | rfl <;> [exact hs.2.1; exact hs.2.2]
                        simp [w, huT]
                      · simp [hs]
                  _ = (1 : ℝ≥0) / 2 := by simp
              exact hle.trans (by norm_num)
            · push Not at hu_inc
              let k₁ := eV.symm ⟨x₁, mem_erase.mpr ⟨(Ne.symm hu_inc.1), mem_univ _⟩⟩
              let k₂ := eV.symm ⟨x₂, mem_erase.mpr ⟨(Ne.symm hu_inc.2), mem_univ _⟩⟩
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
                  refine sum_le_sum_of_injOn'
                    (fun T ↦ T.preimage embV (Set.injOn_of_injective embV.injective))
                    (fun T hT ↦ ?_)
                    (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_)
                    (fun _ _ ↦ le_rfl)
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
                  · simp only [hEqK, ↓reduceIte]
                    calc
                      ∑ T : Finset (Fin n) with s(x₁, x₂) ∈ triangleEdges T,
                          ((if T = T₀ then ((1 : ℝ≥0) / 2) else 0 : ℝ≥0) : ℝ)
                        ≤ ∑ T : Finset (Fin n), (if T = T₀ then (1 / 2 : ℝ) else 0) := by
                          rw [Finset.sum_filter]
                          refine Finset.sum_le_sum fun T _ ↦ ?_
                          split_ifs <;> norm_num
                      _ = 1 / 2 := by simp
                  · simp only [hEqK, ↓reduceIte]
                    refine le_of_eq (Finset.sum_eq_zero fun T hT ↦ ?_)
                    rw [mem_filter, mem_triangleEdges_iff] at hT
                    have hneT₀ : T ≠ T₀ := by
                      intro hEqT
                      subst hEqT
                      apply hEqK
                      simp only [T₀, mem_insert, mem_singleton] at hT
                      have a1 := hT.2.2.1.resolve_left (Ne.symm hu_inc.1)
                      have a2 := hT.2.2.2.resolve_left (Ne.symm hu_inc.2)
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
              simp only [hnd_k, ↓reduceIte] at hb'
              have h1R : (edgeLoad w s(x₁, x₂) : ℝ) ≤ 1 := by
                split_ifs at hb' with hEqK
                · simp only [hEqK, ↓reduceIte] at hload_le; rw [hEqK] at hb'; linarith
                · simp only [hEqK, ↓reduceIte] at hload_le; linarith
              exact_mod_cast h1R
      refine ⟨w, hpack, ?_, ?_⟩
      · intro T
        dsimp [w]
        by_cases huT : u ∉ T
        · have hneT₀ : T ≠ T₀ := fun h ↦ huT (h ▸ by simp [T₀])
          simp only [huT, not_false_eq_true, hneT₀, ↓reduceIte, NNReal.coe_zero, add_zero]
          exact hw'.2.2.1 _
        · simp only [huT, ↓reduceIte, NNReal.coe_zero, zero_add]
          split_ifs <;> norm_num
      · rw [uncoveredWeight_eq_card_sub_three_mul hpack, ha1, Nat.cast_one]
        have hfw : fractionalWeight w' + (1 / 2 : ℝ) ≤ fractionalWeight w := by
          unfold fractionalWeight
          simp only [w, NNReal.coe_add]
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · refine sum_le_sum_of_injOn' (fun S ↦ S.map embV)
              (fun _ _ ↦ mem_univ _)
              (fun S₁ _ S₂ _ h ↦ Finset.map_injective embV h)
              (fun S _ ↦ ?_)
              (fun _ _ ↦ NNReal.coe_nonneg _)
            have hu_not : u ∉ S.map embV := by
              simp only [mem_map, not_exists, not_and]
              intro j _ hEq; exact (mem_erase.mp (eV j).2).1 hEq
            simp only [hu_not, not_false_eq_true, ↓reduceIte]
            have hpre : (S.map embV).preimage embV (Set.injOn_of_injective embV.injective) = S := by
              ext j; simp
            rw [hpre]
          · have hite : ∀ T : Finset (Fin n),
                ((if T = T₀ then ((1 : ℝ≥0) / 2) else 0 : ℝ≥0) : ℝ) =
                if T = T₀ then (1 / 2 : ℝ) else 0 := fun T ↦ by split_ifs <;> push_cast <;> rfl
            simp_rw [hite]
            simp
        have hu' := hw'.2.2.2
        rw [Finset.sum_sub_distrib] at hu'
        push_cast at hu'
        have hfe : ∑ e ∈ offDiagSym2 (Fin (n - 1)), (edgeLoad w' e : ℝ) = 3 * fractionalWeight w' := by
          rw [← fractionalEdgeSize_eq_three_mul_weight (fun T hT ↦ (hw'.1 T hT).1)]
          unfold fractionalEdgeSize
          refine Finset.sum_subset (subset_univ _) fun e _ hnot ↦ ?_
          rw [mem_offDiagSym2_iff, not_not] at hnot
          have hle0 := hw'.2.1 e
          simp only [φ', hnot, ↓reduceIte] at hle0
          linarith [NNReal.coe_nonneg (edgeLoad w' e)]
        have htot_φ' : ∑ e ∈ offDiagSym2 (Fin (n - 1)), φ' e = (GU.edgeFinset.card : ℝ) - (1 / 2 : ℝ) := by
          have hGU_card : GU.edgeFinset.card = (offDiagSym2 (Fin (n - 1))).card := by
            have s2 := card_edgeFinset_add_numMissingEdges GU
            rw [hGU0, add_zero, ← card_offDiagSym2 (V := Fin (n - 1))] at s2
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


end FourCaseInduction

end Erdos76
