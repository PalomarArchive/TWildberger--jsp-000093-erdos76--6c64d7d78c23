module

public import Erdos76.NFour2b_Case2AndClaims

/-!
# Companion Paper Formalization (`arXiv:2008.05313` §4.3–§4.4): `S_Z`-Symmetric Decompositions
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section TwinSymmetricDecompositions

/-- $S_Z$-symmetric decomposition package produced from the inductive hypothesis on $G \setminus \{z\}$
(Case 3, `n-four.tex` L531–L536) or $(G \setminus \{z\}) \cup \{x_0 y_0\}$ (Case 4, `n-four.tex` L739–L753). -/
structure TwinSymmetricState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℕ) where
  ω_z : Fin n → Finset (Fin n) → ℝ≥0
  ψ_z : Fin n → Sym2 (Fin n) → ℝ
  γ : ℝ
  α_u : Fin n → ℝ
  β_e : Sym2 (Fin n) → ℝ
  hω_supp : ∀ z ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0),
    ∀ T, ω_z z T ≠ 0 → G.IsNClique 3 T ∧ z ∉ T
  hω_heavy : ∀ z ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0),
    ∀ T, (ω_z z T : ℝ) ≤ 1 / 2
  hψ_nn : ∀ z e, 0 ≤ ψ_z z e
  hψ_sum : ∀ z ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0),
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e), ψ_z z e ≤ (a : ℝ)
  hγ_nn : 0 ≤ γ
  hα_nn : ∀ u, 0 ≤ α_u u
  hα_zero_Z : ∀ z ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0), α_u z = 0
  hβ_nn : ∀ e, 0 ≤ β_e e
  hβ_supp : ∀ e, β_e e ≠ 0 → e ∈ G.edgeFinset ∧
    ∀ z ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0), z ∉ e
  hβ_deg_le1 : ∀ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u),
    ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u), β_e s(u, v) ≤ 1
  hpart : ∀ z ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0),
    ∀ x y : Fin n, G.Adj x y → x ≠ z → y ≠ z →
      (edgeLoad (ω_z z) s(x, y) : ℝ) + ψ_z z s(x, y) +
        (if codeg G x = 0 ∧ codeg G y = 0 then γ
         else if 0 < codeg G x ∧ codeg G y = 0 then α_u x
         else if codeg G x = 0 ∧ 0 < codeg G y then α_u y
         else β_e s(x, y)) = 1

/-- Constructs the `S_Z`-symmetric state for **Case 3** ($a < 4$, $m = |Z| \ge 4$, `n-four.tex` L531–L536)
with exact total missing-weight budget $\binom{m-1}{2}\gamma + \alpha + \beta \le 1$ (by carving off
up to `1` unit of uncovered weight from an $(a + 1)$-uncovered inductive packing on $G \setminus \{z_0\}$
and averaging over all permutations of `Z` fixing `U = V \ Z`). -/
lemma exists_twinSymmetricState_case3 {n a : ℕ} (hn : 14 ≤ n) (ha3 : a < 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (ih1 : ∀ a' ≤ 4, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 1) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card) :
    let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
    let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
    ∃ S : TwinSymmetricState G a,
      ((Z.card - 1).choose 2 : ℝ) * S.γ +
      ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u) +
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e), S.β_e e) ≤ 1 := by
  intro Z U
  classical
  have hZ_ge4 : 4 ≤ Z.card := hm4
  -- Pick z₀ ∈ Z; since codeg G z₀ = 0, G \ {z₀} has n - 4 + a = (n - 1) - 4 + (a + 1) missing edges!
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  let Vrem := (Finset.univ : Finset (Fin n)).erase z₀
  let eV : Fin (n - 1) ≃ {v // v ∈ Vrem} := (Vrem.equivFin.trans (finCongr (by simp [Vrem]))).symm
  let embV : Fin (n - 1) ↪ Fin n := eV.toEmbedding.trans (Function.Embedding.subtype _)
  let Gz₀ : SimpleGraph (Fin (n - 1)) := G.comap embV
  have hGz₀_miss : numMissingEdges Gz₀ ≤ (n - 1) - 4 + (a + 1) := by
    have hsub : Gz₀ᶜ.edgeFinset.map
        ⟨Sym2.map embV, Sym2.map.injective embV.injective⟩ ⊆
        Gᶜ.edgeFinset := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
      rw [mem_edgeFinset] at he₀ ⊢
      induction e₀ using Sym2.ind with
      | _ j₁ j₂ => exact ⟨fun h ↦ he₀.1 (embV.injective h), he₀.2⟩
    have hc := Finset.card_le_card hsub
    rw [card_map] at hc
    have hGc : Gᶜ.edgeFinset.card = n - 4 + a := by
      rw [← hmiss]; rfl
    have hGz : Gz₀ᶜ.edgeFinset.card =
        numMissingEdges Gz₀ := by rfl
    omega
  obtain ⟨w₀', hw₀'⟩ := ih1 (a + 1) (by omega) Gz₀ hGz₀_miss
  let ω₀ := pushPacking embV w₀'
  -- Uncovered weight u₀(e) = 1 - edgeLoad ω₀ e ≥ 0 on E₀ = G.edgeFinset.filter (z₀ ∉ ·) has sum S_u ≤ a + 1!
  let E₀ := G.edgeFinset.filter (fun e ↦ z₀ ∉ e)
  let u₀ : Sym2 (Fin n) → ℝ := fun e ↦ if e ∈ E₀ then 1 - (edgeLoad ω₀ e : ℝ) else 0
  have hu₀_nn : ∀ e, 0 ≤ u₀ e := by
    intro e; dsimp [u₀]; split_ifs with he
    · induction e using Sym2.ind with
      | _ v₁ v₂ =>
        have hv1 : v₁ ≠ z₀ := fun h ↦ (mem_filter.mp he).2 (h ▸ by simp)
        have hv2 : v₂ ≠ z₀ := fun h ↦ (mem_filter.mp he).2 (h ▸ by simp)
        let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨hv1, mem_univ _⟩⟩
        let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨hv2, mem_univ _⟩⟩
        have hm1 : embV j₁ = v₁ := by simp [embV, j₁]
        have hm2 : embV j₂ = v₂ := by simp [embV, j₂]
        rw [← hm1, ← hm2, pushPacking_edgeLoad_map]
        exact sub_nonneg.mpr (by exact_mod_cast hw₀'.1.2 _)
    · exact le_rfl
  have hu₀_sum : ∑ e ∈ E₀, u₀ e ≤ ((a + 1 : ℕ) : ℝ) := by
    have hEq : ∑ e ∈ E₀, u₀ e = uncoveredWeight Gz₀ w₀' := by
      unfold uncoveredWeight
      symm
      refine Finset.sum_bij (fun e _ ↦ Sym2.map embV e)
        (fun e he ↦ by
          rw [mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ j₁ j₂ =>
            refine mem_filter.mpr ⟨mem_edgeFinset.mpr he, ?_⟩
            simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
            exact ⟨((mem_erase.mp (eV j₁).2).1).symm, ((mem_erase.mp (eV j₂).2).1).symm⟩)
        (fun _ _ _ _ h ↦ Sym2.map.injective embV.injective h)
        (fun e he ↦ by
          obtain ⟨heG, hnz⟩ := mem_filter.mp he
          induction e using Sym2.ind with
          | _ v₁ v₂ =>
            simp only [Sym2.mem_iff, not_or] at hnz
            let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm hnz.1), mem_univ _⟩⟩
            let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm hnz.2), mem_univ _⟩⟩
            refine ⟨s(j₁, j₂), ?_, by simp [embV, j₁, j₂]⟩
            rw [mem_edgeFinset]; simpa [Gz₀, embV, j₁, j₂] using mem_edgeFinset.mp heG)
        (fun e he ↦ by
          induction e using Sym2.ind with
          | _ j₁ j₂ =>
            have hmemE : Sym2.map embV s(j₁, j₂) ∈ E₀ := by
              rw [mem_edgeFinset] at he
              refine mem_filter.mpr ⟨mem_edgeFinset.mpr he, ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
              exact ⟨((mem_erase.mp (eV j₁).2).1).symm, ((mem_erase.mp (eV j₂).2).1).symm⟩
            dsimp only [u₀, ω₀]
            rw [Sym2.map_mk] at hmemE
            simp only [Sym2.map_mk, hmemE, ↓reduceIte, pushPacking_edgeLoad_map])
    rw [hEq]; exact hw₀'.2.2
  -- Split u₀ = φ₀ + ψ₀ with ∑ φ₀ ≤ 1 and ∑ ψ₀ ≤ a: take φ₀(e) := (min 1 S_u / S_u) * u₀(e), ψ₀(e) := u₀(e) - φ₀(e)!
  let Su := ∑ e ∈ E₀, u₀ e
  let frac_φ : ℝ := if Su ≤ 1 then 1 else 1 / Su
  have hfrac_01 : 0 ≤ frac_φ ∧ frac_φ ≤ 1 := by
    dsimp [frac_φ]
    split_ifs with hle1
    · exact ⟨zero_le_one, le_rfl⟩
    · push Not at hle1
      exact ⟨by positivity, (div_le_one (by linarith)).mpr hle1.le⟩
  let φ₀ : Sym2 (Fin n) → ℝ := fun e ↦ frac_φ * u₀ e
  let ψ₀ : Sym2 (Fin n) → ℝ := fun e ↦ (1 - frac_φ) * u₀ e
  have hφ₀_sum : ∑ e ∈ E₀, φ₀ e ≤ 1 := by
    dsimp [φ₀]; rw [← Finset.mul_sum]; change frac_φ * Su ≤ 1
    dsimp [frac_φ]; split_ifs with hle1
    · linarith
    · push Not at hle1; rw [one_div_mul_cancel (by linarith)]
  have hψ₀_sum : ∑ e ∈ E₀, ψ₀ e ≤ (a : ℝ) := by
    dsimp [ψ₀]; rw [← Finset.mul_sum]; change (1 - frac_φ) * Su ≤ (a : ℝ)
    dsimp [frac_φ]; split_ifs with hle1
    · simp
    · push Not at hle1
      have hne : Su ≠ 0 := by linarith
      have : (1 - 1 / Su) * Su = Su - 1 := by field_simp
      rw [this]
      push_cast at hu₀_sum
      linarith
  -- Symmetrize over all permutations π ∈ Equiv.Perm {z // z ∈ Z \ {z₀}} (fixing U and z₀), then swap z₀ ↔ z!
  let Z' := Z.erase z₀
  have hz0_notZ' : z₀ ∉ Z' := notMem_erase z₀ Z
  let PermZ' := Equiv.Perm {z // z ∈ Z'}
  let Np : ℝ := (Fintype.card PermZ' : ℝ)
  have hNp_pos : 0 < Np := Nat.cast_pos.mpr (Fintype.card_pos (α := PermZ'))
  -- Extend π : PermZ' to Fin n by fixing everything outside Z'
  let extPerm (π : PermZ') : Equiv.Perm (Fin n) :=
    { toFun := fun v ↦ if hv : v ∈ Z' then (π ⟨v, hv⟩).1 else v
      invFun := fun v ↦ if hv : v ∈ Z' then (π.symm ⟨v, hv⟩).1 else v
      left_inv := fun v ↦ by
        by_cases hv : v ∈ Z'
        · simp only [hv, ↓reduceDIte, (π ⟨v, hv⟩).2, Subtype.coe_eta]
          rw [Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ Z'
        · simp only [hv, ↓reduceDIte, (π.symm ⟨v, hv⟩).2, Subtype.coe_eta]
          rw [Equiv.apply_symm_apply]
        · simp only [hv, ↓reduceDIte] }
  -- Every permutation preserving Z (hence fixing U pointwise if it only permutes Z!) is an automorphism of G!
  have hAut_Z : ∀ σ : Equiv.Perm (Fin n), (∀ u ∉ Z, σ u = u) →
      ∀ x y : Fin n, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
    intro σ hfix x y
    have hσZ : ∀ z ∈ Z, σ z ∈ Z := by
      intro z hz
      by_contra hnot
      have h1 := hfix (σ z) hnot
      have h2 := σ.injective h1
      exact hnot (h2.symm ▸ hz)
    by_cases hxZ : x ∈ Z
    · constructor
      · intro hadj
        have hne : x ≠ y := fun h ↦ hadj.ne (congrArg σ h)
        have hc0 : codeg G x = 0 := (mem_filter.mp hxZ).2
        by_contra hnot
        have hm : y ∈ (Gᶜ.neighborFinset x) :=
          (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩
        have : 0 < codeg G x := Finset.card_pos.mpr ⟨y, hm⟩
        omega
      · intro hadj
        have hne : σ x ≠ σ y := fun h ↦ hadj.ne (σ.injective h)
        have hc0 : codeg G (σ x) = 0 := (mem_filter.mp (hσZ x hxZ)).2
        by_contra hnot
        have hm : σ y ∈ (Gᶜ.neighborFinset (σ x)) :=
          (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩
        have : 0 < codeg G (σ x) := Finset.card_pos.mpr ⟨σ y, hm⟩
        omega
    · by_cases hyZ : y ∈ Z
      · rw [G.adj_comm (σ x), G.adj_comm x]
        constructor
        · intro hadj
          have hne : y ≠ x := fun h ↦ hadj.ne (congrArg σ h)
          have hc0 : codeg G y = 0 := (mem_filter.mp hyZ).2
          by_contra hnot
          have hm : x ∈ (Gᶜ.neighborFinset y) :=
            (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩
          have : 0 < codeg G y := Finset.card_pos.mpr ⟨x, hm⟩
          omega
        · intro hadj
          have hne : σ y ≠ σ x := fun h ↦ hadj.ne (σ.injective h)
          have hc0 : codeg G (σ y) = 0 := (mem_filter.mp (hσZ y hyZ)).2
          by_contra hnot
          have hm : σ x ∈ (Gᶜ.neighborFinset (σ y)) :=
            (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩
          have : 0 < codeg G (σ y) := Finset.card_pos.mpr ⟨σ x, hm⟩
          omega
      · rw [hfix x hxZ, hfix y hyZ]
  -- Symmetrized base functions at z₀, then transported to any z ∈ Z via Equiv.swap z₀ z!
  let ω_sym₀ : Finset (Fin n) → ℝ≥0 := fun T ↦
    Real.toNNReal (1 / Np) * ∑ π : PermZ', ω₀ (T.map (extPerm π).toEmbedding)
  let φ_sym₀ : Sym2 (Fin n) → ℝ := fun e ↦
    (1 / Np) * ∑ π : PermZ', φ₀ (Sym2.map (extPerm π) e)
  let ψ_sym₀ : Sym2 (Fin n) → ℝ := fun e ↦
    (1 / Np) * ∑ π : PermZ', ψ₀ (Sym2.map (extPerm π) e)
  -- Pick two fixed distinct vertices z₁ ≠ z₂ in Z' = Z.erase z₀ (exists since Z.card ≥ 4 => Z'.card ≥ 3!)
  have hZ'_card : 3 ≤ Z'.card := by rw [card_erase_of_mem hz₀]; omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < Z'.card)
  let γ_val : ℝ := φ_sym₀ s(z₁, z₂)
  let α_val : Fin n → ℝ := fun u ↦ if 0 < codeg G u then φ_sym₀ s(u, z₁) else 0
  let β_val : Sym2 (Fin n) → ℝ := fun e ↦
    if e ∈ G.edgeFinset ∧ (∀ z ∈ Z, z ∉ e) then φ_sym₀ e else 0
  -- Transport to arbitrary z ∈ Z via swap z₀ z
  let ω_z_fun : Fin n → Finset (Fin n) → ℝ≥0 := fun z T ↦
    ω_sym₀ (T.map (Equiv.swap z₀ z).toEmbedding)
  let ψ_z_fun : Fin n → Sym2 (Fin n) → ℝ := fun z e ↦
    ψ_sym₀ (Sym2.map (Equiv.swap z₀ z) e)
  -- Key invariance of φ_sym₀ under any permutation of Z': PermZ' acts transitively on ordered pairs of distinct elements of Z'!
  have hφ_sym₀_Z2 : ∀ a ∈ Z', ∀ b ∈ Z', a ≠ b → φ_sym₀ s(a, b) = γ_val := by
    intro a ha b hb hab
    -- Construct τ ∈ PermZ' mapping ⟨a, ha⟩ ↦ ⟨z₁, hz₁⟩ and ⟨b, hb⟩ ↦ ⟨z₂, hz₂⟩!
    have hex_τ : ∃ τ : PermZ', τ ⟨a, ha⟩ = ⟨z₁, hz₁⟩ ∧ τ ⟨b, hb⟩ = ⟨z₂, hz₂⟩ := by
      let τ₁ := Equiv.swap (⟨a, ha⟩ : {z // z ∈ Z'}) ⟨z₁, hz₁⟩
      let b' := τ₁ ⟨b, hb⟩
      have hb'_ne : b' ≠ ⟨z₁, hz₁⟩ := by
        intro h
        have := τ₁.injective (h.trans (Equiv.swap_apply_left _ _).symm)
        exact hab (Subtype.ext_iff.mp this).symm
      let τ₂ := Equiv.swap b' ⟨z₂, hz₂⟩
      refine ⟨τ₁.trans τ₂, ?_, by dsimp [τ₂, b']; exact Equiv.swap_apply_left _ _⟩
      dsimp [τ₁, τ₂]
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb'_ne.symm]
      exact fun h ↦ hz12 (Subtype.ext_iff.mp h)
    obtain ⟨τ, hτa, hτb⟩ := hex_τ
    dsimp [γ_val, φ_sym₀]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ fun π ↦ ?_
    have h1 : extPerm (π * τ.symm) z₁ = extPerm π a := by
      have hτ1 : τ.symm ⟨z₁, hz₁⟩ = ⟨a, ha⟩ := τ.symm_apply_eq.mpr hτa.symm
      dsimp [extPerm]
      simp only [hz₁, ha, ↓reduceDIte]
      exact congrArg Subtype.val (by rw [Equiv.Perm.mul_apply, hτ1])
    have h2 : extPerm (π * τ.symm) z₂ = extPerm π b := by
      have hτ2 : τ.symm ⟨z₂, hz₂⟩ = ⟨b, hb⟩ := τ.symm_apply_eq.mpr hτb.symm
      dsimp [extPerm]
      simp only [hz₂, hb, ↓reduceDIte]
      exact congrArg Subtype.val (by rw [Equiv.Perm.mul_apply, hτ2])
    change φ₀ s(extPerm π a, extPerm π b) = φ₀ s(extPerm (π * τ.symm) z₁, extPerm (π * τ.symm) z₂)
    rw [h1, h2]
  have hφ_sym₀_UZ : ∀ u ∈ U, ∀ b ∈ Z', φ_sym₀ s(u, b) = α_val u := by
    intro u hu b hb
    let τ : PermZ' := Equiv.swap ⟨b, hb⟩ ⟨z₁, hz₁⟩
    have hu_pos : 0 < codeg G u := (mem_filter.mp hu).2
    have hu_notZ' : u ∉ Z' := fun h ↦ by
      have c0 := (mem_filter.mp (mem_of_mem_erase h)).2; omega
    dsimp [α_val, φ_sym₀]
    simp only [hu_pos, ↓reduceIte]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π ↦ ?_
    have h1 : extPerm (π * τ) u = extPerm π u := by simp [extPerm, hu_notZ']
    have h2 : extPerm (π * τ) z₁ = extPerm π b := by
      have hτ1 : τ ⟨z₁, hz₁⟩ = ⟨b, hb⟩ := Equiv.swap_apply_right _ _
      dsimp [extPerm]
      simp only [hz₁, hb, ↓reduceDIte]
      exact congrArg Subtype.val (by rw [Equiv.Perm.mul_apply, hτ1])
    change φ₀ s(extPerm π u, extPerm π b) = φ₀ s(extPerm (π * τ) u, extPerm (π * τ) z₁)
    rw [h1, h2]
  have hφ_sym₀_UU : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → φ_sym₀ s(x, y) = β_val s(x, y) := by
    intro x hx y hy hxy
    have hcond : s(x, y) ∈ G.edgeFinset ∧ ∀ z ∈ Z, z ∉ s(x, y) := by
      refine ⟨mem_edgeFinset.mpr hxy, fun z hz hmem ↦ ?_⟩
      rw [Sym2.mem_iff] at hmem
      have c0 := (mem_filter.mp hz).2
      rcases hmem with rfl | rfl
      · have cp := (mem_filter.mp hx).2; omega
      · have cp := (mem_filter.mp hy).2; omega
    dsimp only [β_val]
    split_ifs; rfl
  -- Assemble TwinSymmetricState and verify its total φ-budget ≤ 1!
  refine ⟨{
    ω_z := ω_z_fun
    ψ_z := ψ_z_fun
    γ := γ_val
    α_u := α_val
    β_e := β_val
    hω_supp := fun z hz T hT ↦ by
      dsimp [ω_z_fun, ω_sym₀] at hT
      obtain ⟨π, _, hπ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hT)
      let σ := (Equiv.swap z₀ z).trans (extPerm π)
      have hmap_σ : (T.map (Equiv.swap z₀ z).toEmbedding).map (extPerm π).toEmbedding =
          T.map σ.toEmbedding := by rw [Finset.map_map]; rfl
      rw [hmap_σ] at hπ_ne
      dsimp [ω₀, pushPacking] at hπ_ne
      have hsub : T.map σ.toEmbedding ⊆ Finset.univ.image embV := by
        by_contra hns; simp [hns] at hπ_ne
      simp only [hsub, ↓reduceIte] at hπ_ne
      have hcl' := hw₀'.1.1 _ hπ_ne
      have hfixU : ∀ u ∉ Z, σ u = u := by
        intro u huZ
        have hu0 : u ≠ z₀ := fun h ↦ huZ (h ▸ hz₀)
        have huz : u ≠ z := fun h ↦ huZ (h ▸ hz)
        have huZ' : u ∉ Z' := fun h ↦ huZ (mem_of_mem_erase h)
        dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne hu0 huz]; simp [extPerm, huZ']
      have hmapT : ((T.map σ.toEmbedding).preimage embV (Set.injOn_of_injective embV.injective)).map embV =
          T.map σ.toEmbedding := by
        ext w; rw [mem_map]; simp only [mem_preimage]
        refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hw ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := mem_image.mp (hsub hw)
        exact ⟨j, hw, rfl⟩
      have hcl_map : G.IsNClique 3 (T.map σ.toEmbedding) := by
        rw [isNClique_iff]
        refine ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, by rw [← hmapT, card_map]; exact hcl'.card_eq⟩
        rw [← hmapT] at hv₁ hv₂
        obtain ⟨j₁, hj₁, rfl⟩ := mem_map.mp hv₁
        obtain ⟨j₂, hj₂, rfl⟩ := mem_map.mp hv₂
        exact hcl'.isClique hj₁ hj₂ (fun h ↦ hne (congrArg embV h))
      refine ⟨?_, fun hzT ↦ ?_⟩
      · rw [isNClique_iff]
        refine ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, by have := hcl_map.card_eq; rwa [card_map] at this⟩
        rw [← hAut_Z σ hfixU]
        exact hcl_map.isClique (mem_map_of_mem _ hv₁) (mem_map_of_mem _ hv₂) (fun h ↦ hne (σ.injective h))
      · have hσz : σ z = z₀ := by
          dsimp [σ]; rw [Equiv.swap_apply_right]
          simp [extPerm, hz0_notZ']
        have hz0_in : z₀ ∈ T.map σ.toEmbedding := by rw [← hσz]; exact mem_map_of_mem _ hzT
        obtain ⟨j, _, hjEq⟩ := mem_image.mp (hsub hz0_in)
        exact (mem_erase.mp (eV j).2).1 hjEq
    hω_heavy := fun z _ T ↦ by
      dsimp only [ω_z_fun, ω_sym₀]
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (one_div_pos.mpr hNp_pos).le, NNReal.coe_sum]
      have hsum_le : ∑ π : PermZ', (ω₀ ((T.map (Equiv.swap z₀ z).toEmbedding).map (extPerm π).toEmbedding) : ℝ) ≤
          Np * (1 / 2) := by
        calc
          _ ≤ ∑ _π : PermZ', (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun π _ ↦ pushPacking_le embV hw₀'.2.1 (by norm_num) _
          _ = Np * (1 / 2) := by simp [Np, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hNp_pos).le
      rwa [← mul_assoc, one_div_mul_cancel hNp_pos.ne', one_mul] at this
    hψ_nn := fun z e ↦ by
      dsimp [ψ_z_fun, ψ_sym₀]
      refine mul_nonneg (one_div_nonneg.mpr hNp_pos.le) (Finset.sum_nonneg fun π _ ↦ ?_)
      exact mul_nonneg (by linarith [hfrac_01.2]) (hu₀_nn _)
    hψ_sum := fun z hz ↦ by
      dsimp [ψ_z_fun, ψ_sym₀]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hper_π : ∀ π : PermZ',
          ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e),
            ψ₀ (Sym2.map (extPerm π) (Sym2.map (Equiv.swap z₀ z) e)) ≤ (a : ℝ) := by
        intro π
        let σ := (Equiv.swap z₀ z).trans (extPerm π)
        have hfixU : ∀ u ∉ Z, σ u = u := by
          intro u huZ
          have hu0 : u ≠ z₀ := fun h ↦ huZ (h ▸ hz₀)
          have huz : u ≠ z := fun h ↦ huZ (h ▸ hz)
          have huZ' : u ∉ Z' := fun h ↦ huZ (mem_of_mem_erase h)
          dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne hu0 huz]; simp [extPerm, huZ']
        have hσz : σ z = z₀ := by
          dsimp [σ]; rw [Equiv.swap_apply_right]; simp [extPerm, hz0_notZ']
        have hEqS : ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e),
            ψ₀ (Sym2.map (extPerm π) (Sym2.map (Equiv.swap z₀ z) e)) = ∑ e' ∈ E₀, ψ₀ e' := by
          refine Finset.sum_bij (fun e _ ↦ Sym2.map σ e)
            (fun e he ↦ by
              obtain ⟨heG, hnz⟩ := mem_filter.mp he
              induction e using Sym2.ind with
              | _ x y =>
                refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((hAut_Z σ hfixU x y).mpr (mem_edgeFinset.mp heG)), ?_⟩
                simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                simp only [Sym2.mem_iff, not_or] at hnz
                exact ⟨fun h ↦ hnz.1 (σ.injective (hσz.trans h)),
                       fun h ↦ hnz.2 (σ.injective (hσz.trans h))⟩)
            (fun _ _ _ _ h ↦ Sym2.map.injective σ.injective h)
            (fun e' he' ↦ ⟨Sym2.map σ.symm e', ?_, by induction e' using Sym2.ind with | _ x y => simp⟩)
            (fun e _ ↦ by induction e using Sym2.ind with | _ x y => rfl)
          obtain ⟨heG', hnz0⟩ := mem_filter.mp he'
          induction e' using Sym2.ind with
          | _ x y =>
            have hinv : G.Adj (σ.symm x) (σ.symm y) := by
              rw [← hAut_Z σ hfixU, σ.apply_symm_apply, σ.apply_symm_apply]
              exact mem_edgeFinset.mp heG'
            refine mem_filter.mpr ⟨mem_edgeFinset.mpr hinv, ?_⟩
            simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
            simp only [Sym2.mem_iff, not_or] at hnz0
            exact ⟨fun h ↦ hnz0.1 (by rw [← hσz, h, σ.apply_symm_apply]),
                   fun h ↦ hnz0.2 (by rw [← hσz, h, σ.apply_symm_apply])⟩
        rw [hEqS]; exact hψ₀_sum
      have hsum_le : ∑ π : PermZ', ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e),
          ψ₀ (Sym2.map (extPerm π) (Sym2.map (Equiv.swap z₀ z) e)) ≤ Np * (a : ℝ) := by
        calc
          _ ≤ ∑ _π : PermZ', (a : ℝ) := Finset.sum_le_sum fun π _ ↦ hper_π π
          _ = Np * (a : ℝ) := by simp [Np, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hNp_pos).le
      rwa [← mul_assoc, one_div_mul_cancel hNp_pos.ne', one_mul] at this
    hγ_nn := mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hfrac_01.1 (hu₀_nn _))
    hα_nn := fun u ↦ by
      dsimp [α_val]; split_ifs
      · exact mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hfrac_01.1 (hu₀_nn _))
      · exact le_rfl
    hα_zero_Z := fun z hz ↦ by
      have c0 := (mem_filter.mp hz).2; simp [α_val, c0]
    hβ_nn := fun e ↦ by
      dsimp [β_val]; split_ifs
      · exact mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hfrac_01.1 (hu₀_nn _))
      · exact le_rfl
    hβ_supp := fun e hne ↦ by
      dsimp [β_val] at hne; split_ifs at hne with hc
      · exact hc
      · exact False.elim (hne rfl)
    hβ_deg_le1 := fun u hu ↦ by
      -- ∑_{v ∈ U} β_val s(u, v) ≤ ∑_{e ∈ E_U} β_val e ≤ ∑_{e ∈ E₀} φ_sym₀ e ≤ 1!
      let EU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
      have hle_EU : ∑ v ∈ U, β_val s(u, v) ≤ ∑ e ∈ EU, β_val e := by
        rw [← Finset.sum_filter_ne_zero (s := U)]
        refine sum_le_sum_of_injOn' (fun v ↦ s(u, v))
          (fun v hv ↦ by
            have hne := (mem_filter.mp hv).2
            dsimp [β_val] at hne; split_ifs at hne with hc
            · exact mem_filter.mpr hc
            · exact False.elim (hne rfl))
          (fun v₁ _ v₂ _ hEq ↦ by
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
          (fun _ _ ↦ le_rfl)
          (fun e _ ↦ by
            dsimp [β_val]; split_ifs
            · exact mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hfrac_01.1 (hu₀_nn _))
            · exact le_rfl)
      have hEU_sub : EU ⊆ E₀ := fun e he ↦
        mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2 z₀ hz₀⟩
      have hEU_le1 : ∑ e ∈ EU, β_val e ≤ 1 := by
        calc
          ∑ e ∈ EU, β_val e = ∑ e ∈ EU, φ_sym₀ e :=
              Finset.sum_congr rfl fun e he ↦ by
                have hc : e ∈ G.edgeFinset ∧ ∀ z ∈ Z, z ∉ e := ⟨(mem_filter.mp he).1, (mem_filter.mp he).2⟩
                dsimp only [β_val]
                split_ifs; rfl
          _ ≤ ∑ e ∈ E₀, φ_sym₀ e :=
              Finset.sum_le_sum_of_subset_of_nonneg hEU_sub fun _ _ _ ↦
                mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
                  (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hfrac_01.1 (hu₀_nn _))
          _ ≤ 1 := by
              dsimp [φ_sym₀]
              rw [← Finset.mul_sum, Finset.sum_comm]
              have hper : ∀ π : PermZ', ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) ≤ 1 := by
                intro π
                have hfixU : ∀ w ∉ Z, extPerm π w = w := fun w hw ↦ by
                  have : w ∉ Z' := fun h ↦ hw (mem_of_mem_erase h)
                  simp [extPerm, this]
                have hEq0 : ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) = ∑ e' ∈ E₀, φ₀ e' := by
                  refine Finset.sum_bij (fun e _ ↦ Sym2.map (extPerm π) e)
                    (fun e he ↦ by
                      obtain ⟨heG, hnz0⟩ := mem_filter.mp he
                      induction e using Sym2.ind with
                      | _ x y =>
                        refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((hAut_Z (extPerm π) hfixU x y).mpr (mem_edgeFinset.mp heG)), ?_⟩
                        simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                        simp only [Sym2.mem_iff, not_or] at hnz0
                        have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
                        exact ⟨fun h ↦ hnz0.1 ((extPerm π).injective (hz0f.trans h)),
                               fun h ↦ hnz0.2 ((extPerm π).injective (hz0f.trans h))⟩)
                    (fun _ _ _ _ h ↦ Sym2.map.injective (extPerm π).injective h)
                    (fun e' he' ↦ ⟨Sym2.map (extPerm π).symm e', ?_, by induction e' using Sym2.ind with | _ x y => simp⟩)
                    (fun _ _ ↦ rfl)
                  obtain ⟨heG', hnz0⟩ := mem_filter.mp he'
                  induction e' using Sym2.ind with
                  | _ x y =>
                    have hinv : G.Adj ((extPerm π).symm x) ((extPerm π).symm y) := by
                      rw [← hAut_Z (extPerm π) hfixU, (extPerm π).apply_symm_apply, (extPerm π).apply_symm_apply]
                      exact mem_edgeFinset.mp heG'
                    refine mem_filter.mpr ⟨mem_edgeFinset.mpr hinv, ?_⟩
                    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                    simp only [Sym2.mem_iff, not_or] at hnz0
                    have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
                    exact ⟨fun h ↦ hnz0.1 (by rw [← hz0f, h, (extPerm π).apply_symm_apply]),
                           fun h ↦ hnz0.2 (by rw [← hz0f, h, (extPerm π).apply_symm_apply])⟩
                rw [hEq0]; exact hφ₀_sum
              have hs : ∑ π : PermZ', ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) ≤ Np := by
                calc
                  _ ≤ ∑ _π : PermZ', (1 : ℝ) := Finset.sum_le_sum fun π _ ↦ hper π
                  _ = Np := by simp [Np]
              have := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hNp_pos).le
              rwa [one_div_mul_cancel hNp_pos.ne'] at this
      exact hle_EU.trans hEU_le1
    hpart := fun z hz x y hxy hxz hyz ↦ by
      -- Transport s(x, y) via sw = Equiv.swap z₀ z into E₀!
      let sw := Equiv.swap z₀ z
      have hx' : sw x ≠ z₀ := fun h ↦ hxz (sw.injective (h.trans (Equiv.swap_apply_right z₀ z).symm))
      have hy' : sw y ≠ z₀ := fun h ↦ hyz (sw.injective (h.trans (Equiv.swap_apply_right z₀ z).symm))
      have hfixU_sw : ∀ u ∉ Z, sw u = u := fun u huZ ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ huZ (h ▸ hz₀)) (fun h ↦ huZ (h ▸ hz))
      have hadj' : G.Adj (sw x) (sw y) := (hAut_Z sw hfixU_sw x y).mpr hxy
      have he'_in : s(sw x, sw y) ∈ E₀ :=
        mem_filter.mpr ⟨mem_edgeFinset.mpr hadj', by simp [Sym2.mem_iff, hx'.symm, hy'.symm]⟩
      -- edgeLoad (ω_z_fun z) s(x, y) = (1/Np) ∑_π edgeLoad ω₀ (Sym2.map (extPerm π) s(sw x, sw y))
      have hload_eq : (edgeLoad (ω_z_fun z) s(x, y) : ℝ) =
          (1 / Np) * ∑ π : PermZ', (edgeLoad ω₀ (Sym2.map (extPerm π) s(sw x, sw y)) : ℝ) := by
        unfold edgeLoad ω_z_fun ω_sym₀
        simp_rw [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (one_div_pos.mpr hNp_pos).le,
          NNReal.coe_sum]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        let σ := sw.trans (extPerm π)
        refine Finset.sum_bij (fun T _ ↦ T.map σ.toEmbedding)
          (fun T hT ↦ by
            simp only [Sym2.map_mk, mem_filter, mem_triangleEdges_iff] at hT ⊢
            exact ⟨mem_univ _, fun h ↦ hT.2.1 (σ.injective h),
              mem_map_of_mem _ hT.2.2.1, mem_map_of_mem _ hT.2.2.2⟩)
          (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h)
          (fun S hS ↦ ⟨S.map σ.symm.toEmbedding, ?_, by ext w; simp⟩)
          (fun T _ ↦ by congr 2; rw [Finset.map_map]; rfl)
        simp only [Sym2.map_mk, mem_filter, mem_triangleEdges_iff] at hS ⊢
        exact ⟨mem_univ _, fun h ↦ hS.2.1 (congrArg σ h),
          by simpa [σ] using mem_map_of_mem σ.symm.toEmbedding hS.2.2.1,
          by simpa [σ] using mem_map_of_mem σ.symm.toEmbedding hS.2.2.2⟩
      -- And for every π, edgeLoad ω₀ e_π + ψ₀ e_π + φ₀ e_π = 1 since e_π ∈ E₀!
      have hsum_one : (edgeLoad (ω_z_fun z) s(x, y) : ℝ) + ψ_z_fun z s(x, y) +
          φ_sym₀ s(sw x, sw y) = 1 := by
        rw [hload_eq]
        dsimp only [ψ_z_fun, ψ_sym₀, φ_sym₀]
        have hmap_sw : Sym2.map sw s(x, y) = s(sw x, sw y) := rfl
        rw [hmap_sw, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have h1_each : ∀ π : PermZ',
            (edgeLoad ω₀ (Sym2.map (extPerm π) s(sw x, sw y)) : ℝ) +
            ψ₀ (Sym2.map (extPerm π) s(sw x, sw y)) +
            φ₀ (Sym2.map (extPerm π) s(sw x, sw y)) = 1 := by
          intro π
          have hfix_π : ∀ w ∉ Z, extPerm π w = w := fun w hw ↦ by
            have : w ∉ Z' := fun h ↦ hw (mem_of_mem_erase h)
            simp [extPerm, this]
          have he_π : Sym2.map (extPerm π) s(sw x, sw y) ∈ E₀ := by
            refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((hAut_Z (extPerm π) hfix_π _ _).mpr hadj'), ?_⟩
            simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
            have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
            exact ⟨fun h ↦ hx' ((extPerm π).injective (hz0f.trans h)).symm,
                   fun h ↦ hy' ((extPerm π).injective (hz0f.trans h)).symm⟩
          dsimp only [ψ₀, φ₀, u₀]
          simp only [he_π, ↓reduceIte]
          ring
        have hsumN : ∑ π : PermZ',
            ((edgeLoad ω₀ (Sym2.map (extPerm π) s(sw x, sw y)) : ℝ) +
             ψ₀ (Sym2.map (extPerm π) s(sw x, sw y)) +
             φ₀ (Sym2.map (extPerm π) s(sw x, sw y))) = Np := by
          trans ∑ _π : PermZ', (1 : ℝ)
          · refine Finset.sum_congr rfl fun π _ ↦ h1_each π
          · simp [Np]
        rw [hsumN, one_div_mul_cancel hNp_pos.ne']
      -- Match φ_sym₀ s(sw x, sw y) to the 4-branch symmetric formula!
      have hsw_Z : ∀ w : Fin n, w ≠ z → (codeg G w = 0 ↔ sw w ∈ Z') := by
        intro w hwz
        constructor
        · intro hc0
          have hwZ : w ∈ Z := mem_filter.mpr ⟨mem_univ _, hc0⟩
          refine mem_erase.mpr ⟨?_, ?_⟩
          · by_cases hw0 : w = z₀
            · subst hw0; dsimp [sw]; rw [Equiv.swap_apply_left]; exact fun h ↦ hwz h.symm
            · dsimp [sw]; rw [Equiv.swap_apply_of_ne_of_ne hw0 hwz]; exact hw0
          · by_cases hw0 : w = z₀
            · subst hw0; dsimp [sw]; rw [Equiv.swap_apply_left]; exact hz
            · dsimp [sw]; rw [Equiv.swap_apply_of_ne_of_ne hw0 hwz]; exact hwZ
        · intro hmem
          have hwZ := mem_of_mem_erase hmem
          by_cases hw0 : sw w = z
          · have : w = z₀ := sw.injective (hw0.trans (Equiv.swap_apply_left z₀ z).symm)
            rw [this]; exact (mem_filter.mp hz₀).2
          · have hw_eq : sw w = w := by
              by_contra hne_sw
              by_cases c1 : w = z₀
              · exact hw0 (c1 ▸ Equiv.swap_apply_left z₀ z)
              · exact hne_sw (Equiv.swap_apply_of_ne_of_ne c1 hwz)
            rw [← hw_eq]; exact (mem_filter.mp hwZ).2
      have hφ_match : φ_sym₀ s(sw x, sw y) =
          (if codeg G x = 0 ∧ codeg G y = 0 then γ_val
           else if 0 < codeg G x ∧ codeg G y = 0 then α_val x
           else if codeg G x = 0 ∧ 0 < codeg G y then α_val y
           else β_val s(x, y)) := by
        by_cases cx : codeg G x = 0 <;> by_cases cy : codeg G y = 0
        · simp only [cx, cy, and_self, ↓reduceIte]
          exact hφ_sym₀_Z2 (sw x) ((hsw_Z x hxz).mp cx) (sw y) ((hsw_Z y hyz).mp cy)
            (fun h ↦ hxy.ne (sw.injective h))
        · have hy_pos : 0 < codeg G y := by omega
          simp only [cx, cy, and_false, hy_pos, and_self, ↓reduceIte]
          have hsw_y : sw y = y := hfixU_sw y (fun h ↦ cy (mem_filter.mp h).2)
          rw [Sym2.eq_swap, hsw_y]
          exact hφ_sym₀_UZ y (mem_filter.mpr ⟨mem_univ _, hy_pos⟩) (sw x) ((hsw_Z x hxz).mp cx)
        · have hx_pos : 0 < codeg G x := by omega
          simp only [cx, cy, hx_pos, and_self, ↓reduceIte]
          have hsw_x : sw x = x := hfixU_sw x (fun h ↦ cx (mem_filter.mp h).2)
          rw [hsw_x]
          exact hφ_sym₀_UZ x (mem_filter.mpr ⟨mem_univ _, hx_pos⟩) (sw y) ((hsw_Z y hyz).mp cy)
        · have hx_pos : 0 < codeg G x := by omega
          have hy_pos : 0 < codeg G y := by omega
          simp only [cx, cy, and_false, ↓reduceIte]
          have hsw_x : sw x = x := hfixU_sw x (fun h ↦ cx (mem_filter.mp h).2)
          have hsw_y : sw y = y := hfixU_sw y (fun h ↦ cy (mem_filter.mp h).2)
          rw [hsw_x, hsw_y]
          exact hφ_sym₀_UU x (mem_filter.mpr ⟨mem_univ _, hx_pos⟩)
            y (mem_filter.mpr ⟨mem_univ _, hy_pos⟩) hxy
      rwa [← hφ_match]
  }, ?_⟩
  -- Total φ-budget: binom(m-1, 2) γ + (m-1) ∑_{u ∈ U} α_u + ∑_{e ∈ E_U} β_e = ∑_{e ∈ E₀} φ_sym₀ e ≤ 1!
  -- Partition E₀ = E_ZZ' ∪ E_UZ' ∪ E_UU
  let E_ZZ' := E₀.filter (fun e ↦ ∀ w ∈ e, w ∈ Z')
  let E_UZ' := E₀.filter (fun e ↦ (∃ u ∈ U, u ∈ e) ∧ (∃ z ∈ Z', z ∈ e))
  let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
  have hdisj12 : Disjoint E_ZZ' E_UZ' := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u, huU, hue⟩ := (mem_filter.mp h2).2.1
    have huZ' := (mem_filter.mp h1).2 u hue
    have c0 := (mem_filter.mp (mem_of_mem_erase huZ')).2
    have cp := (mem_filter.mp huU).2; omega
  have hdisj13 : Disjoint E_ZZ' E_UU := by
    rw [Finset.disjoint_left]
    intro e h1 h3
    induction e using Sym2.ind with
    | _ x y =>
      have hxZ' := (mem_filter.mp h1).2 x (by simp)
      exact (mem_filter.mp h3).2 x (mem_of_mem_erase hxZ') (by simp)
  have hdisj23 : Disjoint E_UZ' E_UU := by
    rw [Finset.disjoint_left]
    intro e h2 h3
    obtain ⟨z, hzZ', hze⟩ := (mem_filter.mp h2).2.2
    exact (mem_filter.mp h3).2 z (mem_of_mem_erase hzZ') hze
  have hsub_all : E_ZZ' ∪ E_UZ' ∪ E_UU ⊆ E₀ := by
    intro e he
    simp only [mem_union] at he
    rcases he with (h1 | h2) | h3
    · exact (mem_filter.mp h1).1
    · exact (mem_filter.mp h2).1
    · exact mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h3).2 z₀ hz₀⟩
  -- 1. ∑_{e ∈ E_ZZ'} φ_sym₀ e = (Z.card - 1).choose 2 * γ_val
  have hcard_EZZ' : E_ZZ'.card = (Z.card - 1).choose 2 := by
    have hZ'c : Z'.card = Z.card - 1 := card_erase_of_mem hz₀
    rw [← hZ'c]
    let eZ' : Z' ≃ Fin Z'.card := Z'.equivFin
    have hc_off : Z'.card.choose 2 = (offDiagSym2 (Fin Z'.card)).card := by
      rw [card_offDiagSym2, Fintype.card_fin]
    rw [hc_off]
    refine Finset.card_bij
      (fun e he ↦ by
        exact Sym2.pmap (fun w hw ↦ eZ' ⟨w, hw⟩) e (fun w hw ↦ (mem_filter.mp he).2 w hw))
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_offDiagSym2_iff]
          have hxy := mem_edgeFinset.mp (mem_filter.mp (mem_filter.mp he).1).1
          simp only [Sym2.pmap_pair, Sym2.mk_isDiag_iff]
          exact fun h ↦ hxy.ne (Subtype.ext_iff.mp (eZ'.injective h)))
      (fun e₁ he₁ e₂ he₂ hEq ↦ by
        induction e₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with
          | _ x₂ y₂ =>
            simp only [Sym2.pmap_pair, Sym2.eq_iff] at hEq ⊢
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨Subtype.ext_iff.mp (eZ'.injective h1), Subtype.ext_iff.mp (eZ'.injective h2)⟩
            · right; exact ⟨Subtype.ext_iff.mp (eZ'.injective h1), Subtype.ext_iff.mp (eZ'.injective h2)⟩)
      (fun e' he' ↦ by
        rw [mem_offDiagSym2_iff] at he'
        induction e' using Sym2.ind with
        | _ i j =>
          let x := (eZ'.symm i).1
          let y := (eZ'.symm j).1
          have hxZ' : x ∈ Z' := (eZ'.symm i).2
          have hyZ' : y ∈ Z' := (eZ'.symm j).2
          have hxy_ne : x ≠ y := fun h ↦ he' (Sym2.mk_isDiag_iff.mpr (by
            have : eZ'.symm i = eZ'.symm j := Subtype.ext h
            exact eZ'.symm.injective this))
          have hadj : G.Adj x y := by
            have hc0 : codeg G x = 0 := (mem_filter.mp (mem_of_mem_erase hxZ')).2
            by_contra hnot
            have hm : y ∈ (Gᶜ.neighborFinset x) :=
              (Gᶜ.mem_neighborFinset _ _).mpr ⟨hxy_ne, hnot⟩
            have : 0 < codeg G x := Finset.card_pos.mpr ⟨y, hm⟩
            omega
          refine ⟨s(x, y), ?_, by simp [Sym2.pmap_pair, x, y]⟩
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, ?_⟩, ?_⟩
          · simp [Sym2.mem_iff, (Ne.symm (mem_erase.mp hxZ').1), (Ne.symm (mem_erase.mp hyZ').1)]
          · intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
  have hsum_ZZ' : ((Z.card - 1).choose 2 : ℝ) * γ_val = ∑ e ∈ E_ZZ', φ_sym₀ e := by
    rw [← hcard_EZZ']
    symm
    trans ∑ _e ∈ E_ZZ', γ_val
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ x y =>
        have hne := (mem_edgeFinset.mp (mem_filter.mp (mem_filter.mp he).1).1).ne
        exact hφ_sym₀_Z2 x ((mem_filter.mp he).2 x (by simp)) y ((mem_filter.mp he).2 y (by simp)) hne
    · simp [nsmul_eq_mul]
  -- 2. ∑_{e ∈ E_UZ'} φ_sym₀ e = (Z.card - 1) * ∑_{u ∈ U} α_val u
  have hsum_UZ' : ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, α_val u) = ∑ e ∈ E_UZ', φ_sym₀ e := by
    have hZ'c : Z'.card = Z.card - 1 := card_erase_of_mem hz₀
    rw [← hZ'c]
    have hprod : (Z'.card : ℝ) * (∑ u ∈ U, α_val u) = ∑ p ∈ U ×ˢ Z', φ_sym₀ s(p.1, p.2) := by
      rw [Finset.sum_product]
      trans ∑ u ∈ U, (Z'.card : ℝ) * α_val u
      · rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        symm
        trans ∑ _z ∈ Z', α_val u
        · refine Finset.sum_congr rfl fun z hz ↦ hφ_sym₀_UZ u hu z hz
        · simp [nsmul_eq_mul]
    rw [hprod]
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ by
        obtain ⟨huU, hzZ'⟩ := mem_product.mp hp
        have hne : p.1 ≠ p.2 := fun h ↦ by
          have c0 := (mem_filter.mp (mem_of_mem_erase hzZ')).2
          have cp := (mem_filter.mp (h ▸ huU)).2; omega
        have hadj : G.Adj p.1 p.2 := by
          rw [G.adj_comm]
          have hc0 : codeg G p.2 = 0 := (mem_filter.mp (mem_of_mem_erase hzZ')).2
          by_contra hnot
          have hm : p.1 ∈ (Gᶜ.neighborFinset p.2) :=
            (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne.symm, hnot⟩
          have : 0 < codeg G p.2 := Finset.card_pos.mpr ⟨p.1, hm⟩
          omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, ?_⟩,
          ⟨p.1, huU, by simp⟩, ⟨p.2, hzZ', by simp⟩⟩
        simp only [Sym2.mem_iff, not_or]
        exact ⟨fun h ↦ by have cp := (mem_filter.mp (h ▸ huU)).2; have c0 := (mem_filter.mp hz₀).2; omega,
               (Ne.symm (mem_erase.mp hzZ').1)⟩)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h1 h2
        · exfalso
          have hu1 := (mem_product.mp hp₁).1
          have hz2 := (mem_product.mp hp₂).2
          have c0 := (mem_filter.mp (mem_of_mem_erase hz2)).2
          have cp := (mem_filter.mp (h1 ▸ hu1)).2; omega)
      (fun e he ↦ by
        obtain ⟨_, ⟨u, huU, hue⟩, ⟨z, hzZ', hze⟩⟩ := mem_filter.mp he
        refine ⟨(u, z), mem_product.mpr ⟨huU, hzZ'⟩, ?_⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hue hze
          rw [Sym2.eq_iff]
          rcases hue with rfl | rfl <;> rcases hze with h | h
          · exfalso
            have c0 := (mem_filter.mp (mem_of_mem_erase (h ▸ hzZ'))).2
            have cp := (mem_filter.mp huU).2; omega
          · left; exact ⟨rfl, h⟩
          · right; exact ⟨rfl, h⟩
          · exfalso
            have c0 := (mem_filter.mp (mem_of_mem_erase (h ▸ hzZ'))).2
            have cp := (mem_filter.mp huU).2; omega)
      (fun _ _ ↦ rfl)
  -- 3. ∑_{e ∈ E_UU} β_val e = ∑_{e ∈ E_UU} φ_sym₀ e
  have hsum_UU : ∑ e ∈ E_UU, β_val e = ∑ e ∈ E_UU, φ_sym₀ e :=
    Finset.sum_congr rfl fun e he ↦ by
      have hc : e ∈ G.edgeFinset ∧ ∀ z ∈ Z, z ∉ e := ⟨(mem_filter.mp he).1, (mem_filter.mp he).2⟩
      dsimp only [β_val]
      split_ifs; rfl
  dsimp only
  rw [hsum_ZZ', hsum_UZ', hsum_UU, ← Finset.sum_union hdisj12,
    ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)]
  calc
    ∑ e ∈ E_ZZ' ∪ E_UZ' ∪ E_UU, φ_sym₀ e ≤ ∑ e ∈ E₀, φ_sym₀ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ ↦
          mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hfrac_01.1 (hu₀_nn _))
    _ ≤ 1 := by
        dsimp [φ_sym₀]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hper : ∀ π : PermZ', ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) ≤ 1 := by
          intro π
          have hfixU : ∀ w ∉ Z, extPerm π w = w := fun w hw ↦ by
            have : w ∉ Z' := fun h ↦ hw (mem_of_mem_erase h)
            simp [extPerm, this]
          have hEq0 : ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) = ∑ e' ∈ E₀, φ₀ e' := by
            refine Finset.sum_bij (fun e _ ↦ Sym2.map (extPerm π) e)
              (fun e he ↦ by
                obtain ⟨heG, hnz0⟩ := mem_filter.mp he
                induction e using Sym2.ind with
                | _ x y =>
                  refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((hAut_Z (extPerm π) hfixU x y).mpr (mem_edgeFinset.mp heG)), ?_⟩
                  simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                  simp only [Sym2.mem_iff, not_or] at hnz0
                  have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
                  exact ⟨fun h ↦ hnz0.1 ((extPerm π).injective (hz0f.trans h)),
                         fun h ↦ hnz0.2 ((extPerm π).injective (hz0f.trans h))⟩)
              (fun _ _ _ _ h ↦ Sym2.map.injective (extPerm π).injective h)
              (fun e' he' ↦ ⟨Sym2.map (extPerm π).symm e', ?_, by induction e' using Sym2.ind with | _ x y => simp⟩)
              (fun _ _ ↦ rfl)
            obtain ⟨heG', hnz0⟩ := mem_filter.mp he'
            induction e' using Sym2.ind with
            | _ x y =>
              have hinv : G.Adj ((extPerm π).symm x) ((extPerm π).symm y) := by
                rw [← hAut_Z (extPerm π) hfixU, (extPerm π).apply_symm_apply, (extPerm π).apply_symm_apply]
                exact mem_edgeFinset.mp heG'
              refine mem_filter.mpr ⟨mem_edgeFinset.mpr hinv, ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
              simp only [Sym2.mem_iff, not_or] at hnz0
              have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
              exact ⟨fun h ↦ hnz0.1 (by rw [← hz0f, h, (extPerm π).apply_symm_apply]),
                     fun h ↦ hnz0.2 (by rw [← hz0f, h, (extPerm π).apply_symm_apply])⟩
          rw [hEq0]; exact hφ₀_sum
        have hs : ∑ π : PermZ', ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) ≤ Np := by
          calc
            _ ≤ ∑ _π : PermZ', (1 : ℝ) := Finset.sum_le_sum fun π _ ↦ hper π
            _ = Np := by simp [Np]
        have := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hNp_pos).le
        rwa [one_div_mul_cancel hNp_pos.ne'] at this

/-- Constructs the `S_Z`-symmetric state for **Case 4** ($a = 4$, $m = |Z| \ge 4$, `n-four.tex` L739–L753)
by adding one missing edge $x_0 y_0$ ($x_0, y_0 \in U$), solving $G_{z_0} = (G \setminus \{z_0\}) \cup \{x_0 y_0\}$
via `ih1 4`, setting $\phi_z(v x_0) = \phi_z(v y_0) = \omega'_z(v x_0 y_0) \le 1/2$, zeroing triangles
on $x_0 y_0$, and symmetrizing over `Perm (Z \ {z₀})` + `swap z₀ z`. Yields $\gamma = 0$,
$\alpha + \beta \le 2$, $\alpha_u \le 1/2$, and $\beta_e \le 1/2$! -/
lemma exists_twinSymmetricState_case4 {n : ℕ} (hn : 14 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + 4)
    (ih1 : ∀ a' ≤ 4, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 1) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card) :
    let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
    let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
    ∃ S : TwinSymmetricState G 4,
      S.γ = 0 ∧
      (∀ u, S.α_u u ≤ 1 / 2) ∧
      (∀ e, S.β_e e ≤ 1 / 2) ∧
      ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u) +
        (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e), S.β_e e) ≤ 2 := by
  intro Z U
  classical
  have hZ_ge4 : 4 ≤ Z.card := hm4
  -- Pick a missing edge s(x₀, y₀) ∈ Gᶜ.edgeFinset (exists since numMissingEdges G = n ≥ 14 > 0!)
  have hpos_miss : 0 < Gᶜ.edgeFinset.card := by change 0 < numMissingEdges G; omega
  obtain ⟨e_xy, he_xy⟩ := Finset.card_pos.mp hpos_miss
  obtain ⟨x₀, y₀, rfl⟩ : ∃ x₀ y₀ : Fin n, s(x₀, y₀) = e_xy :=
    Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e_xy
  rw [mem_edgeFinset] at he_xy
  obtain ⟨hxy_ne, hxy_not⟩ := he_xy
  -- Both x₀, y₀ ∈ U (so x₀, y₀ ∉ Z)!
  have hx₀_notZ : x₀ ∉ Z := fun h ↦ by
    have c0 := (mem_filter.mp h).2
    have hm : y₀ ∈ (Gᶜ.neighborFinset x₀) :=
      (Gᶜ.mem_neighborFinset _ _).mpr ⟨hxy_ne, hxy_not⟩
    have : 0 < codeg G x₀ := Finset.card_pos.mpr ⟨y₀, hm⟩; omega
  have hy₀_notZ : y₀ ∉ Z := fun h ↦ by
    have c0 := (mem_filter.mp h).2
    have hm : x₀ ∈ (Gᶜ.neighborFinset y₀) :=
      (Gᶜ.mem_neighborFinset _ _).mpr ⟨hxy_ne.symm, fun h' ↦ hxy_not h'.symm⟩
    have : 0 < codeg G y₀ := Finset.card_pos.mpr ⟨x₀, hm⟩; omega
  -- Pick z₀ ∈ Z; define Gz₀ := ((G ⊔ fromEdgeSet {s(x₀, y₀)}) \ {z₀}) on Fin (n - 1), which has (n - 1) missing edges = (n - 1) - 4 + 4!
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  let Gplus : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(x₀, y₀)}
  let Vrem := (Finset.univ : Finset (Fin n)).erase z₀
  let eV : Fin (n - 1) ≃ {v // v ∈ Vrem} := (Vrem.equivFin.trans (finCongr (by simp [Vrem]))).symm
  let embV : Fin (n - 1) ↪ Fin n := eV.toEmbedding.trans (Function.Embedding.subtype _)
  let Gz₀ : SimpleGraph (Fin (n - 1)) := Gplus.comap embV
  have hGz₀_miss : numMissingEdges Gz₀ ≤ (n - 1) - 4 + 4 := by
    let MappedC := Gz₀ᶜ.edgeFinset.map
      ⟨Sym2.map embV, Sym2.map.injective embV.injective⟩
    have hsub : MappedC ⊆ Gᶜ.edgeFinset.erase s(x₀, y₀) := by
      intro e he
      obtain ⟨e', he', rfl⟩ := mem_map.mp he
      rw [mem_edgeFinset] at he'
      rw [mem_erase, mem_edgeFinset]
      induction e' using Sym2.ind with
      | _ j₁ j₂ =>
        refine ⟨fun hEq ↦ he'.2 (Or.inr ⟨hEq, fun h ↦ he'.1 (embV.injective h)⟩),
          fun h ↦ he'.1 (embV.injective h), fun h ↦ he'.2 (Or.inl h)⟩
    have hc := Finset.card_le_card hsub
    have hxy_inC : s(x₀, y₀) ∈ Gᶜ.edgeFinset := by
      rw [mem_edgeFinset]; exact ⟨hxy_ne, hxy_not⟩
    rw [card_map, card_erase_of_mem hxy_inC] at hc
    have hGc : Gᶜ.edgeFinset.card = n - 4 + 4 := by
      rw [← hmiss]; rfl
    have hGz : Gz₀ᶜ.edgeFinset.card =
        numMissingEdges Gz₀ := by rfl
    omega
  obtain ⟨w₀', hw₀'⟩ := ih1 4 le_rfl Gz₀ hGz₀_miss
  let ω'_raw := pushPacking embV w₀'
  -- Separate triangles containing s(x₀, y₀): ω₀ zeroes them out, φ₀ records their weight on s(v, x₀) and s(v, y₀)!
  let ω₀ : Finset (Fin n) → ℝ≥0 := fun T ↦
    if s(x₀, y₀) ∈ triangleEdges T then 0 else ω'_raw T
  let E₀ := G.edgeFinset.filter (fun e ↦ z₀ ∉ e)
  let φ₀ : Sym2 (Fin n) → ℝ := fun e ↦
    if e ∈ E₀ then ((edgeLoad ω'_raw e : ℝ) - (edgeLoad ω₀ e : ℝ)) else 0
  let ψ₀ : Sym2 (Fin n) → ℝ := fun e ↦
    if e ∈ E₀ then (1 - (edgeLoad ω'_raw e : ℝ)) else 0
  -- Verify key bounds on (ω₀, φ₀, ψ₀) before Z'-symmetrization:
  have hφ₀_bounds : (∀ e, 0 ≤ φ₀ e ∧ φ₀ e ≤ 1 / 2) ∧
      (∀ e ∈ E₀, (∀ w ∈ e, w ∈ Z.erase z₀) → φ₀ e = 0) ∧
      (∑ e ∈ E₀, φ₀ e ≤ 2) ∧
      (∀ u ∈ U, ∑ v ∈ U, φ₀ s(u, v) ≤ 1) := by
    -- For any e ∈ E₀, edgeLoad ω'_raw e - edgeLoad ω₀ e is the sum of ω'_raw T over T containing BOTH e and s(x₀, y₀)!
    -- If e is not incident to {x₀, y₀}, no 3-element set T can contain both e and s(x₀, y₀), so φ₀ e = 0!
    -- If e = s(v, x₀) (with v ∉ {x₀, y₀}), the ONLY 3-set containing both s(v, x₀) and s(x₀, y₀) is {v, x₀, y₀}, so φ₀ e = ω'_raw {v, x₀, y₀} ≤ 1/2!
    -- Let's prove all 4 items of hφ₀_bounds cleanly via edgeLoad ω'_raw s(x₀, y₀) ≤ 1!
    have hload_xy_le1 : (edgeLoad ω'_raw s(x₀, y₀) : ℝ) ≤ 1 := by
      by_cases hboth : x₀ ∈ Finset.univ.image embV ∧ y₀ ∈ Finset.univ.image embV
      · obtain ⟨j₁, _, rfl⟩ := mem_image.mp hboth.1
        obtain ⟨j₂, _, rfl⟩ := mem_image.mp hboth.2
        rw [pushPacking_edgeLoad_map]
        exact_mod_cast hw₀'.1.2 _
      · rw [not_and_or] at hboth
        simp [ω'_raw, pushPacking_edgeLoad_outside embV w₀' hboth]
    -- Every triangle T containing s(x₀, y₀) has AT MOST 2 other edges (in triangleEdges T \ {s(x₀, y₀)}),
    -- and has weight ω'_raw T ≤ 1/2!
    have hcard3_raw : ∀ T, ω'_raw T ≠ 0 → T.card = 3 := by
      intro T hT
      dsimp [ω'_raw, pushPacking] at hT
      have hsub : T ⊆ Finset.univ.image embV := by by_contra hns; simp [hns] at hT
      simp only [hsub, ↓reduceIte] at hT
      have hc := (hw₀'.1.1 _ hT).card_eq
      have hmapT : (T.preimage embV (Set.injOn_of_injective embV.injective)).map embV = T := by
        ext w; simp only [mem_map, mem_preimage]
        refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hw ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := mem_image.mp (hsub hw); exact ⟨j, hw, rfl⟩
      rw [← hmapT, card_map]; exact hc
    have hφ₀_eq_sum : ∀ e : Sym2 (Fin n), φ₀ e =
        if e ∈ E₀ then
          ∑ T : Finset (Fin n) with e ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T, (ω'_raw T : ℝ)
        else 0 := by
      intro e
      dsimp [φ₀]
      split_ifs with he
      · unfold edgeLoad
        push_cast
        rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        dsimp [ω₀]
        by_cases h1 : e ∈ triangleEdges T <;> by_cases h2 : s(x₀, y₀) ∈ triangleEdges T <;> simp [h1, h2]
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      rw [hφ₀_eq_sum e]
      split_ifs with he
      · refine ⟨Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _, ?_⟩
        -- At most ONE 3-element set T can contain two distinct edges e ∈ E₀ and s(x₀, y₀) ∉ G.edgeFinset!
        have hne_exy : e ≠ s(x₀, y₀) := fun h ↦ by
          have := mem_edgeFinset.mp (mem_filter.mp he).1
          rw [h] at this; exact hxy_not this
        let S_two := ((Finset.univ : Finset (Finset (Fin n))).filter
          (fun T ↦ e ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T)).filter
          (fun T ↦ ω'_raw T ≠ 0)
        have hS_sub1 : S_two.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun T₁ hT₁ T₂ hT₂ ↦ ?_
          simp only [S_two, mem_filter] at hT₁ hT₂
          have c1 := hcard3_raw T₁ hT₁.2
          have c2 := hcard3_raw T₂ hT₂.2
          induction e using Sym2.ind with
          | _ a b =>
            have m1a := mem_triangleEdges_iff.mp hT₁.1.2.1
            have m1b := mem_triangleEdges_iff.mp hT₁.1.2.2
            have m2a := mem_triangleEdges_iff.mp hT₂.1.2.1
            have m2b := mem_triangleEdges_iff.mp hT₂.1.2.2
            -- {a, b} ∪ {x₀, y₀} ⊆ T₁ ∩ T₂ has cardinality ≥ 3 (since s(a,b) ≠ s(x₀,y₀))!
            let U4 : Finset (Fin n) := {a, b, x₀, y₀}
            have hU4_T1 : U4 ⊆ T₁ := by
              intro w hw; simp only [U4, mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact m1a.2.1
              · exact m1a.2.2
              · exact m1b.2.1
              · exact m1b.2.2
            have hU4_T2 : U4 ⊆ T₂ := by
              intro w hw; simp only [U4, mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact m2a.2.1
              · exact m2a.2.2
              · exact m2b.2.1
              · exact m2b.2.2
            have hU4_ge3 : 3 ≤ U4.card := by
              by_contra hlt3
              -- If U4.card ≤ 2, since {x₀, y₀} ⊆ U4 has card 2, U4 = {x₀, y₀}, forcing a, b ∈ {x₀, y₀} and a ≠ b => s(a, b) = s(x₀, y₀)!
              have hxy_sub : ({x₀, y₀} : Finset (Fin n)) ⊆ U4 := by
                intro w hw; simp only [mem_insert, mem_singleton, U4] at hw ⊢
                rcases hw with rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              have hEqU : ({x₀, y₀} : Finset (Fin n)) = U4 :=
                Finset.eq_of_subset_of_card_le hxy_sub (by rw [card_pair hxy_ne]; omega)
              have ha : a ∈ ({x₀, y₀} : Finset (Fin n)) := by rw [hEqU]; simp [U4]
              have hb : b ∈ ({x₀, y₀} : Finset (Fin n)) := by rw [hEqU]; simp [U4]
              simp only [mem_insert, mem_singleton] at ha hb
              apply hne_exy; rw [Sym2.eq_iff]
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact False.elim (m1a.1 rfl)
              · left; exact ⟨rfl, rfl⟩
              · right; exact ⟨rfl, rfl⟩
              · exact False.elim (m1a.1 rfl)
            have hEq1 : U4 = T₁ := Finset.eq_of_subset_of_card_le hU4_T1 (by omega)
            have hEq2 : U4 = T₂ := Finset.eq_of_subset_of_card_le hU4_T2 (by omega)
            exact hEq1.symm.trans hEq2
        have hEqSum : ∑ T : Finset (Fin n) with e ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T,
            (ω'_raw T : ℝ) = ∑ T ∈ S_two, (ω'_raw T : ℝ) := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun T hT hnot ↦ ?_
          simp only [S_two, mem_filter] at hT hnot
          have h0 : ω'_raw T = 0 := Classical.not_not.mp fun hne ↦ hnot ⟨hT, hne⟩
          simp [h0]
        rw [hEqSum]
        calc
          ∑ T ∈ S_two, (ω'_raw T : ℝ) ≤ ∑ _T ∈ S_two, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun T _ ↦ pushPacking_le embV hw₀'.2.1 (by norm_num) T
          _ = (S_two.card : ℝ) * (1 / 2) := by simp [nsmul_eq_mul]
          _ ≤ 1 * (1 / 2) := by
              have : (S_two.card : ℝ) ≤ 1 := by exact_mod_cast hS_sub1
              linarith
          _ = 1 / 2 := one_mul _
      · exact ⟨le_rfl, by norm_num⟩
    · -- Any edge e ∈ E₀ with both endpoints in Z' has φ₀ e = 0 (since x₀, y₀ ∉ Z, e ∪ {x₀, y₀} has 4 vertices!)
      intro e he hZZ
      rw [hφ₀_eq_sum e]; simp only [he, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [mem_filter] at hT
      by_contra hne
      have hc3 := hcard3_raw T (NNReal.coe_ne_zero.mp hne)
      induction e using Sym2.ind with
      | _ z₁ z₂ =>
        have hz1Z : z₁ ∈ Z := mem_of_mem_erase (hZZ z₁ (by simp))
        have hz2Z : z₂ ∈ Z := mem_of_mem_erase (hZZ z₂ (by simp))
        have m1 := mem_triangleEdges_iff.mp hT.2.1
        have m2 := mem_triangleEdges_iff.mp hT.2.2
        have hsub4 : ({z₁, z₂, x₀, y₀} : Finset (Fin n)) ⊆ T := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact m1.2.1
          · exact m1.2.2
          · exact m2.2.1
          · exact m2.2.2
        have hc4 : ({z₁, z₂, x₀, y₀} : Finset (Fin n)).card = 4 := by
          have nz1x : z₁ ≠ x₀ := fun h ↦ hx₀_notZ (h ▸ hz1Z)
          have nz1y : z₁ ≠ y₀ := fun h ↦ hy₀_notZ (h ▸ hz1Z)
          have nz2x : z₂ ≠ x₀ := fun h ↦ hx₀_notZ (h ▸ hz2Z)
          have nz2y : z₂ ≠ y₀ := fun h ↦ hy₀_notZ (h ▸ hz2Z)
          rw [card_insert_of_notMem (by simp [m1.1, nz1x, nz1y]),
              card_insert_of_notMem (by simp [nz2x, nz2y]),
              card_pair hxy_ne]
        have := Finset.card_le_card hsub4; omega
    · -- Double-count ∑_{e ∈ E₀} φ₀ e ≤ 2 * edgeLoad ω'_raw s(x₀, y₀) ≤ 2!
      calc
        ∑ e ∈ E₀, φ₀ e
          = ∑ e ∈ E₀, ∑ T : Finset (Fin n) with e ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T,
              (ω'_raw T : ℝ) :=
            Finset.sum_congr rfl fun e he ↦ by rw [hφ₀_eq_sum e]; simp only [he, ↓reduceIte]
        _ = ∑ T : Finset (Fin n) with s(x₀, y₀) ∈ triangleEdges T,
              ((E₀.filter (fun e ↦ e ∈ triangleEdges T)).card : ℝ) * (ω'_raw T : ℝ) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            by_cases hxyT : s(x₀, y₀) ∈ triangleEdges T
            · simp only [hxyT, and_true, ↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            · simp [hxyT]
        _ ≤ ∑ T : Finset (Fin n) with s(x₀, y₀) ∈ triangleEdges T, 2 * (ω'_raw T : ℝ) := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            by_cases h0 : ω'_raw T = 0
            · simp [h0]
            · have hc3 := hcard3_raw T h0
              -- E₀.filter (· ∈ triangleEdges T) ⊆ (triangleEdges T).erase s(x₀, y₀), which has card 3 - 1 = 2!
              have hsub2 : E₀.filter (fun e ↦ e ∈ triangleEdges T) ⊆
                  (triangleEdges T).erase s(x₀, y₀) := by
                intro e he
                rw [mem_filter] at he
                refine mem_erase.mpr ⟨fun hEq ↦ hxy_not (mem_edgeFinset.mp (mem_filter.mp he.1).1 |> fun h ↦ by rwa [hEq] at h), he.2⟩
              have hc_le2 : (E₀.filter (fun e ↦ e ∈ triangleEdges T)).card ≤ 2 := by
                have := Finset.card_le_card hsub2
                rw [card_erase_of_mem (mem_filter.mp hT).2, triangleEdges_card_of_card_three hc3] at this
                exact this
              have hcR : ((E₀.filter (fun e ↦ e ∈ triangleEdges T)).card : ℝ) ≤ 2 := by
                exact_mod_cast hc_le2
              exact mul_le_mul_of_nonneg_right hcR (NNReal.coe_nonneg _)
        _ = 2 * (edgeLoad ω'_raw s(x₀, y₀) : ℝ) := by
            rw [← Finset.mul_sum]; unfold edgeLoad; push_cast; rfl
        _ ≤ 2 := by linarith
    · -- ∀ u ∈ U, ∑_{v ∈ U} φ₀ s(u, v) ≤ 1 (`n-four.tex` L753)!
      intro u hu
      by_cases huxy : u = x₀ ∨ u = y₀
      · -- Each v ∈ U gives disjoint triangles containing s(x₀, y₀) (via s(u, v) ≠ s(x₀, y₀)), summing to ≤ edgeLoad ω'_raw s(x₀, y₀) ≤ 1!
        calc
          ∑ v ∈ U, φ₀ s(u, v) = ∑ v ∈ U.filter (fun v ↦ s(u, v) ∈ E₀), φ₀ s(u, v) := by
              symm
              refine Finset.sum_subset (filter_subset _ _) fun v _ hnot ↦ ?_
              rw [mem_filter] at hnot
              have hneE : s(u, v) ∉ E₀ := fun h ↦ hnot ⟨‹_›, h⟩
              simp [φ₀, hneE]
          _ = ∑ v ∈ U.filter (fun v ↦ s(u, v) ∈ E₀),
                ∑ T : Finset (Fin n) with s(u, v) ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T,
                  (ω'_raw T : ℝ) :=
              Finset.sum_congr rfl fun v hv ↦ by
                have hmv := (mem_filter.mp hv).2
                rw [hφ₀_eq_sum]; simp only [hmv, ↓reduceIte]
          _ ≤ ∑ T : Finset (Fin n) with s(x₀, y₀) ∈ triangleEdges T, (ω'_raw T : ℝ) := by
              trans ∑ v ∈ U.filter (fun v ↦ s(u, v) ∈ E₀),
                ∑ T : Finset (Fin n),
                  if s(u, v) ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T then (ω'_raw T : ℝ) else 0
              · exact le_of_eq (Finset.sum_congr rfl fun v _ ↦ Finset.sum_filter _ _)
              rw [Finset.sum_comm, Finset.sum_filter]
              refine Finset.sum_le_sum fun T _ ↦ ?_
              by_cases hxyT : s(x₀, y₀) ∈ triangleEdges T
              · by_cases h0 : ω'_raw T = 0
                · simp [h0]
                · simp only [hxyT, and_true, ↓reduceIte]
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  -- At most 1 vertex v ∈ U with s(u, v) ∈ E₀ can satisfy s(u, v) ∈ triangleEdges T (namely the unique vertex in T \ {x₀, y₀})!
                  have hc3 := hcard3_raw T h0
                  have hsub1 : ((U.filter (fun v ↦ s(u, v) ∈ E₀)).filter
                      (fun v ↦ s(u, v) ∈ triangleEdges T)) ⊆ T \ {x₀, y₀} := by
                    intro v hv
                    simp only [mem_filter, mem_triangleEdges_iff] at hv
                    rw [mem_sdiff, mem_insert, mem_singleton, not_or]
                    refine ⟨hv.2.2.2, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
                    · rcases huxy with rfl | rfl
                      · exact hv.2.1 h1.symm
                      · exact hxy_not (h1 ▸ (mem_edgeFinset.mp (mem_filter.mp hv.1.2).1).symm)
                    · rcases huxy with rfl | rfl
                      · exact hxy_not (h2 ▸ mem_edgeFinset.mp (mem_filter.mp hv.1.2).1)
                      · exact hv.2.1 h2.symm
                  have hxy_subT : ({x₀, y₀} : Finset (Fin n)) ⊆ T := by
                    have m := mem_triangleEdges_iff.mp hxyT
                    intro w hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl <;> [exact m.2.1; exact m.2.2]
                  have hcard_le1 : (((U.filter (fun v ↦ s(u, v) ∈ E₀)).filter
                      (fun v ↦ s(u, v) ∈ triangleEdges T)).card : ℝ) ≤ 1 := by
                    have hc := Finset.card_le_card hsub1
                    rw [card_sdiff_of_subset hxy_subT, hc3, card_pair hxy_ne] at hc
                    exact_mod_cast hc
                  nlinarith [NNReal.coe_nonneg (ω'_raw T)]
              · simp [hxyT]
          _ = (edgeLoad ω'_raw s(x₀, y₀) : ℝ) := by unfold edgeLoad; push_cast; rfl
          _ ≤ 1 := hload_xy_le1
      · -- u ∉ {x₀, y₀}: φ₀ s(u, v) can ONLY be non-zero when v ∈ {x₀, y₀} (at most 2 vertices!), and each φ₀ s(u, v) ≤ 1/2 => sum ≤ 2 * (1/2) = 1!!
        push Not at huxy
        have hzero_other : ∀ v ∈ U, v ≠ x₀ → v ≠ y₀ → φ₀ s(u, v) = 0 := by
          intro v _ hvx hvy
          rw [hφ₀_eq_sum]
          split_ifs with he
          · refine Finset.sum_eq_zero fun T hT ↦ ?_
            rw [mem_filter] at hT
            by_contra hne
            have hc3 := hcard3_raw T (NNReal.coe_ne_zero.mp hne)
            have m1 := mem_triangleEdges_iff.mp hT.2.1
            have m2 := mem_triangleEdges_iff.mp hT.2.2
            have hsub4 : ({u, v, x₀, y₀} : Finset (Fin n)) ⊆ T := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact m1.2.1
              · exact m1.2.2
              · exact m2.2.1
              · exact m2.2.2
            have hc4 : ({u, v, x₀, y₀} : Finset (Fin n)).card = 4 := by
              rw [card_insert_of_notMem (by simp [m1.1, huxy.1, huxy.2]),
                  card_insert_of_notMem (by simp [hvx, hvy]),
                  card_pair hxy_ne]
            have := Finset.card_le_card hsub4; omega
          · rfl
        have hle_two : ∑ v ∈ U, φ₀ s(u, v) ≤ φ₀ s(u, x₀) + φ₀ s(u, y₀) := by
          have hsub_xy : U.filter (fun v ↦ v = x₀ ∨ v = y₀) ⊆ {x₀, y₀} := by
            intro v hv; simp only [mem_filter, mem_insert, mem_singleton] at hv ⊢; exact hv.2
          rw [← Finset.sum_filter_add_sum_filter_not U (fun v ↦ v = x₀ ∨ v = y₀)]
          have hz : ∑ v ∈ U.filter (fun v ↦ ¬ (v = x₀ ∨ v = y₀)), φ₀ s(u, v) = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            rw [mem_filter, not_or] at hv
            exact hzero_other v hv.1 hv.2.1 hv.2.2
          have hsp : ∑ v ∈ ({x₀, y₀} : Finset (Fin n)), φ₀ s(u, v) = φ₀ s(u, x₀) + φ₀ s(u, y₀) :=
            sum_pair hxy_ne
          rw [hz, add_zero, ← hsp]
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_xy fun v _ _ ↦ ?_
          rw [hφ₀_eq_sum]; split_ifs
          · exact Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
          · exact le_rfl
        have b1 : φ₀ s(u, x₀) ≤ 1 / 2 := by
          rw [hφ₀_eq_sum]; split_ifs with he
          · let S1 := ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun T ↦ s(u, x₀) ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T)).filter
              (fun T ↦ ω'_raw T ≠ 0)
            have hsub1 : S1 ⊆ {({u, x₀, y₀} : Finset (Fin n))} := by
              intro T hT; simp only [S1, mem_filter] at hT
              rw [mem_singleton]; symm
              have hc_u3 : T.card ≤ ({u, x₀, y₀} : Finset (Fin n)).card := by
                rw [hcard3_raw T hT.2, card_insert_of_notMem (by simp [huxy.1, huxy.2]),
                  card_pair hxy_ne]
              refine Finset.eq_of_subset_of_card_le ?_ hc_u3
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              have m1 := mem_triangleEdges_iff.mp hT.1.2.1
              have m2 := mem_triangleEdges_iff.mp hT.1.2.2
              rcases hw with rfl | rfl | rfl <;> [exact m1.2.1; exact m2.2.1; exact m2.2.2]
            have hEqS : ∑ T : Finset (Fin n) with s(u, x₀) ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T,
                (ω'_raw T : ℝ) = ∑ T ∈ S1, (ω'_raw T : ℝ) := by
              symm; refine Finset.sum_subset (filter_subset _ _) fun T hT hnot ↦ ?_
              simp only [S1, mem_filter] at hT hnot
              have h0 : ω'_raw T = 0 := Classical.not_not.mp fun hne ↦ hnot ⟨hT, hne⟩
              simp [h0]
            rw [hEqS]
            calc
              ∑ T ∈ S1, (ω'_raw T : ℝ) ≤ ∑ _T ∈ S1, (1 / 2 : ℝ) :=
                Finset.sum_le_sum fun T _ ↦ pushPacking_le embV hw₀'.2.1 (by norm_num) T
              _ = (S1.card : ℝ) * (1 / 2) := by simp [nsmul_eq_mul]
              _ ≤ 1 / 2 := by
                have : (S1.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub1).trans (by simp)
                linarith
          · norm_num
        have b2 : φ₀ s(u, y₀) ≤ 1 / 2 := by
          rw [hφ₀_eq_sum]; split_ifs with he
          · let S1 := ((Finset.univ : Finset (Finset (Fin n))).filter
              (fun T ↦ s(u, y₀) ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T)).filter
              (fun T ↦ ω'_raw T ≠ 0)
            have hsub1 : S1 ⊆ {({u, x₀, y₀} : Finset (Fin n))} := by
              intro T hT; simp only [S1, mem_filter] at hT
              rw [mem_singleton]; symm
              have hc_u3 : T.card ≤ ({u, x₀, y₀} : Finset (Fin n)).card := by
                rw [hcard3_raw T hT.2, card_insert_of_notMem (by simp [huxy.1, huxy.2]),
                  card_pair hxy_ne]
              refine Finset.eq_of_subset_of_card_le ?_ hc_u3
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              have m1 := mem_triangleEdges_iff.mp hT.1.2.1
              have m2 := mem_triangleEdges_iff.mp hT.1.2.2
              rcases hw with rfl | rfl | rfl <;> [exact m1.2.1; exact m2.2.1; exact m2.2.2]
            have hEqS : ∑ T : Finset (Fin n) with s(u, y₀) ∈ triangleEdges T ∧ s(x₀, y₀) ∈ triangleEdges T,
                (ω'_raw T : ℝ) = ∑ T ∈ S1, (ω'_raw T : ℝ) := by
              symm; refine Finset.sum_subset (filter_subset _ _) fun T hT hnot ↦ ?_
              simp only [S1, mem_filter] at hT hnot
              have h0 : ω'_raw T = 0 := Classical.not_not.mp fun hne ↦ hnot ⟨hT, hne⟩
              simp [h0]
            rw [hEqS]
            calc
              ∑ T ∈ S1, (ω'_raw T : ℝ) ≤ ∑ _T ∈ S1, (1 / 2 : ℝ) :=
                Finset.sum_le_sum fun T _ ↦ pushPacking_le embV hw₀'.2.1 (by norm_num) T
              _ = (S1.card : ℝ) * (1 / 2) := by simp [nsmul_eq_mul]
              _ ≤ 1 / 2 := by
                have : (S1.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub1).trans (by simp)
                linarith
          · norm_num
        linarith
  -- Now apply the exact same Perm (Z \ {z₀}) + Equiv.swap z₀ z symmetrization as Case 3!
  let Z' := Z.erase z₀
  have hz0_notZ' : z₀ ∉ Z' := notMem_erase z₀ Z
  let PermZ' := Equiv.Perm {z // z ∈ Z'}
  let Np : ℝ := (Fintype.card PermZ' : ℝ)
  have hNp_pos : 0 < Np := Nat.cast_pos.mpr (Fintype.card_pos (α := PermZ'))
  let extPerm (π : PermZ') : Equiv.Perm (Fin n) :=
    { toFun := fun v ↦ if hv : v ∈ Z' then (π ⟨v, hv⟩).1 else v
      invFun := fun v ↦ if hv : v ∈ Z' then (π.symm ⟨v, hv⟩).1 else v
      left_inv := fun v ↦ by
        by_cases hv : v ∈ Z'
        · simp only [hv, ↓reduceDIte, (π ⟨v, hv⟩).2, Subtype.coe_eta]
          rw [Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ Z'
        · simp only [hv, ↓reduceDIte, (π.symm ⟨v, hv⟩).2, Subtype.coe_eta]
          rw [Equiv.apply_symm_apply]
        · simp only [hv, ↓reduceDIte] }
  have hAut_Z : ∀ σ : Equiv.Perm (Fin n), (∀ u ∉ Z, σ u = u) →
      ∀ x y : Fin n, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
    intro σ hfix x y
    have hσZ : ∀ z ∈ Z, σ z ∈ Z := fun z hz ↦ by
      by_contra hnot
      have h2 := σ.injective (hfix (σ z) hnot)
      exact hnot (h2.symm ▸ hz)
    by_cases hxZ : x ∈ Z
    · constructor
      · intro hadj
        have hne : x ≠ y := fun h ↦ hadj.ne (congrArg σ h)
        have hc0 := (mem_filter.mp hxZ).2
        by_contra hnot
        have : 0 < codeg G x := Finset.card_pos.mpr ⟨y, (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩⟩; omega
      · intro hadj
        have hne : σ x ≠ σ y := fun h ↦ hadj.ne (σ.injective h)
        have hc0 := (mem_filter.mp (hσZ x hxZ)).2
        by_contra hnot
        have : 0 < codeg G (σ x) := Finset.card_pos.mpr ⟨σ y, (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩⟩; omega
    · by_cases hyZ : y ∈ Z
      · rw [G.adj_comm (σ x), G.adj_comm x]
        constructor
        · intro hadj
          have hne : y ≠ x := fun h ↦ hadj.ne (congrArg σ h)
          have hc0 := (mem_filter.mp hyZ).2
          by_contra hnot
          have : 0 < codeg G y := Finset.card_pos.mpr ⟨x, (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩⟩; omega
        · intro hadj
          have hne : σ y ≠ σ x := fun h ↦ hadj.ne (σ.injective h)
          have hc0 := (mem_filter.mp (hσZ y hyZ)).2
          by_contra hnot
          have : 0 < codeg G (σ y) := Finset.card_pos.mpr ⟨σ x, (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩⟩; omega
      · rw [hfix x hxZ, hfix y hyZ]
  let ω_sym₀ : Finset (Fin n) → ℝ≥0 := fun T ↦
    Real.toNNReal (1 / Np) * ∑ π : PermZ', ω₀ (T.map (extPerm π).toEmbedding)
  let φ_sym₀ : Sym2 (Fin n) → ℝ := fun e ↦
    (1 / Np) * ∑ π : PermZ', φ₀ (Sym2.map (extPerm π) e)
  let ψ_sym₀ : Sym2 (Fin n) → ℝ := fun e ↦
    (1 / Np) * ∑ π : PermZ', ψ₀ (Sym2.map (extPerm π) e)
  have hZ'_card : 3 ≤ Z'.card := by rw [card_erase_of_mem hz₀]; omega
  obtain ⟨z₁, hz₁, _, _, _⟩ := Finset.one_lt_card.mp (by omega : 1 < Z'.card)
  let α_val : Fin n → ℝ := fun u ↦ if 0 < codeg G u then φ_sym₀ s(u, z₁) else 0
  let β_val : Sym2 (Fin n) → ℝ := fun e ↦
    if e ∈ G.edgeFinset ∧ (∀ z ∈ Z, z ∉ e) then φ_sym₀ e else 0
  let ω_z_fun : Fin n → Finset (Fin n) → ℝ≥0 := fun z T ↦
    ω_sym₀ (T.map (Equiv.swap z₀ z).toEmbedding)
  let ψ_z_fun : Fin n → Sym2 (Fin n) → ℝ := fun z e ↦
    ψ_sym₀ (Sym2.map (Equiv.swap z₀ z) e)
  have hφ_sym₀_Z2_zero : ∀ a ∈ Z', ∀ b ∈ Z', a ≠ b → φ_sym₀ s(a, b) = 0 := by
    intro a ha b hb hab
    dsimp only [φ_sym₀]
    suffices ∑ π : PermZ', φ₀ (Sym2.map (extPerm π) s(a, b)) = 0 by rw [this, mul_zero]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have ha' : extPerm π a ∈ Z' := by simp [extPerm, ha, (π ⟨a, ha⟩).2]
    have hb' : extPerm π b ∈ Z' := by simp [extPerm, hb, (π ⟨b, hb⟩).2]
    have hne' : extPerm π a ≠ extPerm π b := fun h ↦ hab ((extPerm π).injective h)
    have hadj' : G.Adj (extPerm π a) (extPerm π b) := by
      have hc0 := (mem_filter.mp (mem_of_mem_erase ha')).2
      by_contra hnot
      have : 0 < codeg G (extPerm π a) := Finset.card_pos.mpr ⟨_, (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne', hnot⟩⟩; omega
    have he_in : s(extPerm π a, extPerm π b) ∈ E₀ :=
      mem_filter.mpr ⟨mem_edgeFinset.mpr hadj', by simp [Sym2.mem_iff, (Ne.symm (mem_erase.mp ha').1), (Ne.symm (mem_erase.mp hb').1)]⟩
    exact hφ₀_bounds.2.1 _ he_in (fun w hw ↦ by
      simp only [Sym2.map_mk, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption)
  have hφ_sym₀_UZ : ∀ u ∈ U, ∀ b ∈ Z', φ_sym₀ s(u, b) = α_val u := by
    intro u hu b hb
    let τ : PermZ' := Equiv.swap ⟨b, hb⟩ ⟨z₁, hz₁⟩
    have hu_pos : 0 < codeg G u := (mem_filter.mp hu).2
    have hu_notZ' : u ∉ Z' := fun h ↦ by have c0 := (mem_filter.mp (mem_of_mem_erase h)).2; omega
    dsimp [α_val, φ_sym₀]
    simp only [hu_pos, ↓reduceIte]; congr 1
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun π ↦ ?_
    have h1 : extPerm (π * τ) u = extPerm π u := by simp [extPerm, hu_notZ']
    have h2 : extPerm (π * τ) z₁ = extPerm π b := by
      have hτ1 : τ ⟨z₁, hz₁⟩ = ⟨b, hb⟩ := Equiv.swap_apply_right _ _
      dsimp [extPerm]
      simp only [hz₁, hb, ↓reduceDIte]
      exact congrArg Subtype.val (by rw [Equiv.Perm.mul_apply, hτ1])
    change φ₀ s(extPerm π u, extPerm π b) = φ₀ s(extPerm (π * τ) u, extPerm (π * τ) z₁)
    rw [h1, h2]
  have hφ_sym₀_UU : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → φ_sym₀ s(x, y) = β_val s(x, y) := by
    intro x hx y hy hxy
    have hcond : s(x, y) ∈ G.edgeFinset ∧ ∀ z ∈ Z, z ∉ s(x, y) := by
      refine ⟨mem_edgeFinset.mpr hxy, fun z hz hmem ↦ ?_⟩
      rw [Sym2.mem_iff] at hmem; have c0 := (mem_filter.mp hz).2
      rcases hmem with rfl | rfl
      · have cp := (mem_filter.mp hx).2; omega
      · have cp := (mem_filter.mp hy).2; omega
    dsimp only [β_val]
    split_ifs; rfl
  have hψ₀_nn : ∀ e, 0 ≤ ψ₀ e := by
    intro e; dsimp [ψ₀]; split_ifs with he
    · induction e using Sym2.ind with
      | _ v₁ v₂ =>
        have hv1 : v₁ ≠ z₀ := fun h ↦ (mem_filter.mp he).2 (h ▸ by simp)
        have hv2 : v₂ ≠ z₀ := fun h ↦ (mem_filter.mp he).2 (h ▸ by simp)
        let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨hv1, mem_univ _⟩⟩
        let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨hv2, mem_univ _⟩⟩
        have hm1 : embV j₁ = v₁ := by simp [embV, j₁]
        have hm2 : embV j₂ = v₂ := by simp [embV, j₂]
        dsimp [ω'_raw]; rw [← hm1, ← hm2, pushPacking_edgeLoad_map]
        exact sub_nonneg.mpr (by exact_mod_cast hw₀'.1.2 _)
    · exact le_rfl
  have hψ₀_sum : ∑ e ∈ E₀, ψ₀ e ≤ 4 := by
    -- E₀ embeds into Gz₀.edgeFinset (missing only s(x₀, y₀)), and 1 - edgeLoad w₀' ≥ 0!
    calc
      ∑ e ∈ E₀, ψ₀ e = ∑ e ∈ E₀, (1 - (edgeLoad ω'_raw e : ℝ)) :=
          Finset.sum_congr rfl fun e he ↦ by simp [ψ₀, he]
      _ ≤ uncoveredWeight Gz₀ w₀' := by
          unfold uncoveredWeight
          -- Even cleaner: map embV embeds E₀_pre ⊆ Gz₀.edgeFinset bijectively onto E₀!
          let E₀_pre := Gz₀.edgeFinset.filter (fun e' ↦ Sym2.map embV e' ∈ E₀)
          have hbij_pre : ∑ e ∈ E₀, (1 - (edgeLoad ω'_raw e : ℝ)) =
              ∑ e' ∈ E₀_pre, (1 - (edgeLoad w₀' e' : ℝ)) := by
            symm
            refine Finset.sum_bij (fun e' _ ↦ Sym2.map embV e')
              (fun e' he' ↦ (mem_filter.mp he').2)
              (fun _ _ _ _ h ↦ Sym2.map.injective embV.injective h)
              (fun e he ↦ by
                obtain ⟨heG, hnz0⟩ := mem_filter.mp he
                induction e using Sym2.ind with
                | _ v₁ v₂ =>
                  simp only [Sym2.mem_iff, not_or] at hnz0
                  let j₁ := eV.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm hnz0.1), mem_univ _⟩⟩
                  let j₂ := eV.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm hnz0.2), mem_univ _⟩⟩
                  have hmap : Sym2.map embV s(j₁, j₂) = s(v₁, v₂) := by simp [embV, j₁, j₂]
                  refine ⟨s(j₁, j₂), mem_filter.mpr ⟨?_, by rwa [hmap]⟩, hmap⟩
                  rw [mem_edgeFinset]
                  exact Or.inl (by simpa [embV, j₁, j₂] using mem_edgeFinset.mp heG))
              (fun e' _ ↦ by
                induction e' using Sym2.ind with
                | _ j₁ j₂ => simp [ω'_raw, pushPacking_edgeLoad_map])
          rw [hbij_pre]
          exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun e' _ _ ↦ sub_nonneg.mpr (by exact_mod_cast hw₀'.1.2 e')
      _ ≤ 4 := by simpa using hw₀'.2.2
  have hφ_sym₀_le_half : ∀ e, φ_sym₀ e ≤ 1 / 2 := by
    intro e; dsimp [φ_sym₀]
    have hs : ∑ π : PermZ', φ₀ (Sym2.map (extPerm π) e) ≤ Np * (1 / 2) := by
      calc
        _ ≤ ∑ _π : PermZ', (1 / 2 : ℝ) := Finset.sum_le_sum fun π _ ↦ (hφ₀_bounds.1 _).2
        _ = Np * (1 / 2) := by simp [Np, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hNp_pos).le
    rwa [← mul_assoc, one_div_mul_cancel hNp_pos.ne', one_mul] at this
  refine ⟨{
    ω_z := ω_z_fun
    ψ_z := ψ_z_fun
    γ := 0
    α_u := α_val
    β_e := β_val
    hω_supp := fun z hz T hT ↦ by
      dsimp [ω_z_fun, ω_sym₀] at hT
      obtain ⟨π, _, hπ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hT)
      let σ := (Equiv.swap z₀ z).trans (extPerm π)
      have hmap_σ : (T.map (Equiv.swap z₀ z).toEmbedding).map (extPerm π).toEmbedding =
          T.map σ.toEmbedding := by rw [Finset.map_map]; rfl
      rw [hmap_σ] at hπ_ne
      dsimp only [ω₀] at hπ_ne
      have hxy_in : s(x₀, y₀) ∉ triangleEdges (T.map σ.toEmbedding) := by
        intro hmem; simp [hmem] at hπ_ne
      simp only [hxy_in, ↓reduceIte] at hπ_ne
      dsimp [ω'_raw, pushPacking] at hπ_ne
      have hsub : T.map σ.toEmbedding ⊆ Finset.univ.image embV := by
        by_contra hns; simp [hns] at hπ_ne
      simp only [hsub, ↓reduceIte] at hπ_ne
      have hcl' := hw₀'.1.1 _ hπ_ne
      have hfixU : ∀ u ∉ Z, σ u = u := by
        intro u huZ
        have hu0 : u ≠ z₀ := fun h ↦ huZ (h ▸ hz₀)
        have huz : u ≠ z := fun h ↦ huZ (h ▸ hz)
        have huZ' : u ∉ Z' := fun h ↦ huZ (mem_of_mem_erase h)
        dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne hu0 huz]; simp [extPerm, huZ']
      have hmapT : ((T.map σ.toEmbedding).preimage embV (Set.injOn_of_injective embV.injective)).map embV =
          T.map σ.toEmbedding := by
        ext w; rw [mem_map]; simp only [mem_preimage]
        refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hw ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := mem_image.mp (hsub hw)
        exact ⟨j, hw, rfl⟩
      refine ⟨?_, fun hzT ↦ ?_⟩
      · rw [isNClique_iff]
        refine ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, ?_⟩
        · rw [← hAut_Z σ hfixU]
          have hm1 : σ v₁ ∈ T.map σ.toEmbedding := mem_map_of_mem _ hv₁
          have hm2 : σ v₂ ∈ T.map σ.toEmbedding := mem_map_of_mem _ hv₂
          rw [← hmapT] at hm1 hm2
          obtain ⟨j₁, hj₁, hj1Eq⟩ := mem_map.mp hm1
          obtain ⟨j₂, hj₂, hj2Eq⟩ := mem_map.mp hm2
          have hadj_plus : Gplus.Adj (embV j₁) (embV j₂) :=
            hcl'.isClique hj₁ hj₂ (fun h ↦ hne (σ.injective (hj1Eq.symm.trans ((congrArg embV h).trans hj2Eq))))
          rw [hj1Eq, hj2Eq] at hadj_plus
          rcases hadj_plus with hG | hAdd
          · exact hG
          · exfalso
            simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at hAdd
            apply hxy_in
            have he_in : s(σ v₁, σ v₂) ∈ triangleEdges (T.map σ.toEmbedding) :=
              mem_triangleEdges_iff.mpr ⟨fun h ↦ hne (σ.injective h), mem_map_of_mem _ hv₁, mem_map_of_mem _ hv₂⟩
            rwa [hAdd.1] at he_in
        · have hc3 := hcl'.card_eq
          have h1 : (T.map σ.toEmbedding).card = 3 := by rw [← hmapT, card_map]; exact hc3
          rwa [card_map] at h1
      · have hσz : σ z = z₀ := by
          dsimp [σ]; rw [Equiv.swap_apply_right]; simp [extPerm, hz0_notZ']
        have hz0_in : z₀ ∈ T.map σ.toEmbedding := by rw [← hσz]; exact mem_map_of_mem _ hzT
        obtain ⟨j, _, hjEq⟩ := mem_image.mp (hsub hz0_in)
        exact (mem_erase.mp (eV j).2).1 hjEq
    hω_heavy := fun z _ T ↦ by
      dsimp only [ω_z_fun, ω_sym₀]
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (one_div_pos.mpr hNp_pos).le, NNReal.coe_sum]
      have hsum_le : ∑ π : PermZ', (ω₀ ((T.map (Equiv.swap z₀ z).toEmbedding).map (extPerm π).toEmbedding) : ℝ) ≤
          Np * (1 / 2) := by
        calc
          _ ≤ ∑ _π : PermZ', (1 / 2 : ℝ) := Finset.sum_le_sum fun π _ ↦ by
              dsimp only [ω₀]; split_ifs <;> [norm_num; exact pushPacking_le embV hw₀'.2.1 (by norm_num) _]
          _ = Np * (1 / 2) := by simp [Np, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hNp_pos).le
      rwa [← mul_assoc, one_div_mul_cancel hNp_pos.ne', one_mul] at this
    hψ_nn := fun z e ↦ mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ hψ₀_nn _)
    hψ_sum := fun z hz ↦ by
      dsimp [ψ_z_fun, ψ_sym₀]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hper : ∀ π : PermZ',
          ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e),
            ψ₀ (Sym2.map (extPerm π) (Sym2.map (Equiv.swap z₀ z) e)) ≤ 4 := by
        intro π
        let σ := (Equiv.swap z₀ z).trans (extPerm π)
        have hfixU : ∀ u ∉ Z, σ u = u := by
          intro u huZ
          have hu0 : u ≠ z₀ := fun h ↦ huZ (h ▸ hz₀)
          have huz : u ≠ z := fun h ↦ huZ (h ▸ hz)
          have huZ' : u ∉ Z' := fun h ↦ huZ (mem_of_mem_erase h)
          dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne hu0 huz]; simp [extPerm, huZ']
        have hσz : σ z = z₀ := by
          dsimp [σ]; rw [Equiv.swap_apply_right]; simp [extPerm, hz0_notZ']
        have hEqS : ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e),
            ψ₀ (Sym2.map (extPerm π) (Sym2.map (Equiv.swap z₀ z) e)) = ∑ e' ∈ E₀, ψ₀ e' := by
          refine Finset.sum_bij (fun e _ ↦ Sym2.map σ e)
            (fun e he ↦ by
              obtain ⟨heG, hnz⟩ := mem_filter.mp he
              induction e using Sym2.ind with
              | _ x y =>
                refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((hAut_Z σ hfixU x y).mpr (mem_edgeFinset.mp heG)), ?_⟩
                simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                simp only [Sym2.mem_iff, not_or] at hnz
                exact ⟨fun h ↦ hnz.1 (σ.injective (hσz.trans h)),
                       fun h ↦ hnz.2 (σ.injective (hσz.trans h))⟩)
            (fun _ _ _ _ h ↦ Sym2.map.injective σ.injective h)
            (fun e' he' ↦ ⟨Sym2.map σ.symm e', ?_, by induction e' using Sym2.ind with | _ x y => simp⟩)
            (fun e _ ↦ by induction e using Sym2.ind with | _ x y => rfl)
          obtain ⟨heG', hnz0⟩ := mem_filter.mp he'
          induction e' using Sym2.ind with
          | _ x y =>
            have hinv : G.Adj (σ.symm x) (σ.symm y) := by
              rw [← hAut_Z σ hfixU, σ.apply_symm_apply, σ.apply_symm_apply]; exact mem_edgeFinset.mp heG'
            refine mem_filter.mpr ⟨mem_edgeFinset.mpr hinv, ?_⟩
            simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
            simp only [Sym2.mem_iff, not_or] at hnz0
            exact ⟨fun h ↦ hnz0.1 (by rw [← hσz, h, σ.apply_symm_apply]),
                   fun h ↦ hnz0.2 (by rw [← hσz, h, σ.apply_symm_apply])⟩
        rw [hEqS]; exact hψ₀_sum
      have hs : ∑ π : PermZ', ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e),
          ψ₀ (Sym2.map (extPerm π) (Sym2.map (Equiv.swap z₀ z) e)) ≤ Np * 4 := by
        calc
          _ ≤ ∑ _π : PermZ', (4 : ℝ) := Finset.sum_le_sum fun π _ ↦ hper π
          _ = Np * 4 := by simp [Np]
      have := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hNp_pos).le
      rw [← mul_assoc, one_div_mul_cancel hNp_pos.ne', one_mul] at this
      exact_mod_cast this
    hγ_nn := le_rfl
    hα_nn := fun u ↦ by
      dsimp [α_val]; split_ifs
      · exact mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ (hφ₀_bounds.1 _).1)
      · exact le_rfl
    hα_zero_Z := fun z hz ↦ by have c0 := (mem_filter.mp hz).2; simp [α_val, c0]
    hβ_nn := fun e ↦ by
      dsimp [β_val]; split_ifs
      · exact mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ (hφ₀_bounds.1 _).1)
      · exact le_rfl
    hβ_supp := fun e hne ↦ by
      dsimp [β_val] at hne; split_ifs at hne with hc
      · exact hc
      · exact False.elim (hne rfl)
    hβ_deg_le1 := fun u hu ↦ by
      -- Since extPerm π fixes U pointwise, β_val s(u, v) = φ₀ s(u, v) (or 0), so ∑_{v ∈ U} β_val s(u, v) ≤ ∑_{v ∈ U} φ₀ s(u, v) ≤ 1!
      calc
        ∑ v ∈ U, β_val s(u, v) ≤ ∑ v ∈ U, φ₀ s(u, v) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          dsimp only [β_val]
          split_ifs with hc
          · dsimp only [φ_sym₀]
            have hfix_all : ∀ π : PermZ', Sym2.map (extPerm π) s(u, v) = s(u, v) := fun π ↦ by
              have huZ' : u ∉ Z' := fun h ↦ by have c0 := (mem_filter.mp (mem_of_mem_erase h)).2; have cp := (mem_filter.mp hu).2; omega
              have hvZ' : v ∉ Z' := fun h ↦ by have c0 := (mem_filter.mp (mem_of_mem_erase h)).2; have cp := (mem_filter.mp hv).2; omega
              simp [extPerm, huZ', hvZ']
            simp_rw [hfix_all]
            rw [Finset.sum_const, card_univ, nsmul_eq_mul]
            change (1 / Np) * (Np * φ₀ s(u, v)) ≤ φ₀ s(u, v)
            rw [← mul_assoc, one_div_mul_cancel hNp_pos.ne', one_mul]
          · exact (hφ₀_bounds.1 _).1
        _ ≤ 1 := hφ₀_bounds.2.2.2 u hu
    hpart := fun z hz x y hxy hxz hyz ↦ by
      let sw := Equiv.swap z₀ z
      have hx' : sw x ≠ z₀ := fun h ↦ hxz (sw.injective (h.trans (Equiv.swap_apply_right z₀ z).symm))
      have hy' : sw y ≠ z₀ := fun h ↦ hyz (sw.injective (h.trans (Equiv.swap_apply_right z₀ z).symm))
      have hfixU_sw : ∀ u ∉ Z, sw u = u := fun u huZ ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ huZ (h ▸ hz₀)) (fun h ↦ huZ (h ▸ hz))
      have hadj' : G.Adj (sw x) (sw y) := (hAut_Z sw hfixU_sw x y).mpr hxy
      have hload_eq : (edgeLoad (ω_z_fun z) s(x, y) : ℝ) =
          (1 / Np) * ∑ π : PermZ', (edgeLoad ω₀ (Sym2.map (extPerm π) s(sw x, sw y)) : ℝ) := by
        unfold edgeLoad ω_z_fun ω_sym₀
        simp_rw [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (one_div_pos.mpr hNp_pos).le,
          NNReal.coe_sum]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
        let σ := sw.trans (extPerm π)
        refine Finset.sum_bij (fun T _ ↦ T.map σ.toEmbedding)
          (fun T hT ↦ by
            simp only [Sym2.map_mk, mem_filter, mem_triangleEdges_iff] at hT ⊢
            exact ⟨mem_univ _, fun h ↦ hT.2.1 (σ.injective h),
              mem_map_of_mem _ hT.2.2.1, mem_map_of_mem _ hT.2.2.2⟩)
          (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h)
          (fun S hS ↦ ⟨S.map σ.symm.toEmbedding, ?_, by ext w; simp⟩)
          (fun T _ ↦ by congr 2; rw [Finset.map_map]; rfl)
        simp only [Sym2.map_mk, mem_filter, mem_triangleEdges_iff] at hS ⊢
        exact ⟨mem_univ _, fun h ↦ hS.2.1 (congrArg σ h),
          by simpa [σ] using mem_map_of_mem σ.symm.toEmbedding hS.2.2.1,
          by simpa [σ] using mem_map_of_mem σ.symm.toEmbedding hS.2.2.2⟩
      have hsum_one : (edgeLoad (ω_z_fun z) s(x, y) : ℝ) + ψ_z_fun z s(x, y) +
          φ_sym₀ s(sw x, sw y) = 1 := by
        rw [hload_eq]; dsimp only [ψ_z_fun, ψ_sym₀, φ_sym₀]
        have hmap_sw : Sym2.map sw s(x, y) = s(sw x, sw y) := rfl
        rw [hmap_sw, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        have h1_each : ∀ π : PermZ',
            (edgeLoad ω₀ (Sym2.map (extPerm π) s(sw x, sw y)) : ℝ) +
            ψ₀ (Sym2.map (extPerm π) s(sw x, sw y)) +
            φ₀ (Sym2.map (extPerm π) s(sw x, sw y)) = 1 := by
          intro π
          have hfix_π : ∀ w ∉ Z, extPerm π w = w := fun w hw ↦ by
            have : w ∉ Z' := fun h ↦ hw (mem_of_mem_erase h); simp [extPerm, this]
          have he_π : Sym2.map (extPerm π) s(sw x, sw y) ∈ E₀ := by
            refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((hAut_Z (extPerm π) hfix_π _ _).mpr hadj'), ?_⟩
            simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
            have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
            exact ⟨fun h ↦ hx' ((extPerm π).injective (hz0f.trans h)).symm,
                   fun h ↦ hy' ((extPerm π).injective (hz0f.trans h)).symm⟩
          dsimp only [ψ₀, φ₀]; simp only [he_π, ↓reduceIte]; ring
        have hsumN : ∑ π : PermZ',
            ((edgeLoad ω₀ (Sym2.map (extPerm π) s(sw x, sw y)) : ℝ) +
             ψ₀ (Sym2.map (extPerm π) s(sw x, sw y)) +
             φ₀ (Sym2.map (extPerm π) s(sw x, sw y))) = Np := by
          trans ∑ _π : PermZ', (1 : ℝ)
          · refine Finset.sum_congr rfl fun π _ ↦ h1_each π
          · simp [Np]
        rw [hsumN, one_div_mul_cancel hNp_pos.ne']
      have hsw_Z : ∀ w : Fin n, w ≠ z → (codeg G w = 0 ↔ sw w ∈ Z') := by
        intro w hwz
        constructor
        · intro hc0
          have hwZ : w ∈ Z := mem_filter.mpr ⟨mem_univ _, hc0⟩
          refine mem_erase.mpr ⟨?_, ?_⟩
          · by_cases hw0 : w = z₀
            · subst hw0; dsimp [sw]; rw [Equiv.swap_apply_left]; exact fun h ↦ hwz h.symm
            · dsimp [sw]; rw [Equiv.swap_apply_of_ne_of_ne hw0 hwz]; exact hw0
          · by_cases hw0 : w = z₀
            · subst hw0; dsimp [sw]; rw [Equiv.swap_apply_left]; exact hz
            · dsimp [sw]; rw [Equiv.swap_apply_of_ne_of_ne hw0 hwz]; exact hwZ
        · intro hmem
          have hwZ := mem_of_mem_erase hmem
          by_cases hw0 : sw w = z
          · have : w = z₀ := sw.injective (hw0.trans (Equiv.swap_apply_left z₀ z).symm)
            rw [this]; exact (mem_filter.mp hz₀).2
          · have hw_eq : sw w = w := by
              by_contra hne_sw
              by_cases c1 : w = z₀
              · exact hw0 (c1 ▸ Equiv.swap_apply_left z₀ z)
              · exact hne_sw (Equiv.swap_apply_of_ne_of_ne c1 hwz)
            rw [← hw_eq]; exact (mem_filter.mp hwZ).2
      have hφ_match : φ_sym₀ s(sw x, sw y) =
          (if codeg G x = 0 ∧ codeg G y = 0 then 0
           else if 0 < codeg G x ∧ codeg G y = 0 then α_val x
           else if codeg G x = 0 ∧ 0 < codeg G y then α_val y
           else β_val s(x, y)) := by
        by_cases cx : codeg G x = 0 <;> by_cases cy : codeg G y = 0
        · simp only [cx, cy, and_self, ↓reduceIte]
          exact hφ_sym₀_Z2_zero (sw x) ((hsw_Z x hxz).mp cx) (sw y) ((hsw_Z y hyz).mp cy)
            (fun h ↦ hxy.ne (sw.injective h))
        · have hy_pos : 0 < codeg G y := by omega
          simp only [cx, cy, and_false, hy_pos, and_self, ↓reduceIte]
          have hsw_y : sw y = y := hfixU_sw y (fun h ↦ cy (mem_filter.mp h).2)
          rw [Sym2.eq_swap, hsw_y]
          exact hφ_sym₀_UZ y (mem_filter.mpr ⟨mem_univ _, hy_pos⟩) (sw x) ((hsw_Z x hxz).mp cx)
        · have hx_pos : 0 < codeg G x := by omega
          simp only [cx, cy, hx_pos, and_self, ↓reduceIte]
          have hsw_x : sw x = x := hfixU_sw x (fun h ↦ cx (mem_filter.mp h).2)
          rw [hsw_x]
          exact hφ_sym₀_UZ x (mem_filter.mpr ⟨mem_univ _, hx_pos⟩) (sw y) ((hsw_Z y hyz).mp cy)
        · have hx_pos : 0 < codeg G x := by omega
          have hy_pos : 0 < codeg G y := by omega
          simp only [cx, cy, and_false, ↓reduceIte]
          have hsw_x : sw x = x := hfixU_sw x (fun h ↦ cx (mem_filter.mp h).2)
          have hsw_y : sw y = y := hfixU_sw y (fun h ↦ cy (mem_filter.mp h).2)
          rw [hsw_x, hsw_y]
          exact hφ_sym₀_UU x (mem_filter.mpr ⟨mem_univ _, hx_pos⟩)
            y (mem_filter.mpr ⟨mem_univ _, hy_pos⟩) hxy
      rwa [← hφ_match]
  }, rfl, fun u ↦ by dsimp [α_val]; split_ifs <;> [exact hφ_sym₀_le_half _; norm_num],
     fun e ↦ by dsimp [β_val]; split_ifs <;> [exact hφ_sym₀_le_half _; norm_num], ?_⟩
  -- Total Case 4 budget (m - 1) ∑ α_u + ∑ β_e ≤ ∑_{e ∈ E₀} φ_sym₀ e ≤ 2!
  let E_UZ' := E₀.filter (fun e ↦ (∃ u ∈ U, u ∈ e) ∧ (∃ z ∈ Z', z ∈ e))
  let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
  have hdisj23 : Disjoint E_UZ' E_UU := by
    rw [Finset.disjoint_left]; intro e h2 h3
    obtain ⟨z, hzZ', hze⟩ := (mem_filter.mp h2).2.2
    exact (mem_filter.mp h3).2 z (mem_of_mem_erase hzZ') hze
  have hsub23 : E_UZ' ∪ E_UU ⊆ E₀ := by
    intro e he; rw [mem_union] at he
    rcases he with h2 | h3
    · exact (mem_filter.mp h2).1
    · exact mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h3).2 z₀ hz₀⟩
  have hsum_UZ' : ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, α_val u) = ∑ e ∈ E_UZ', φ_sym₀ e := by
    have hZ'c : Z'.card = Z.card - 1 := card_erase_of_mem hz₀
    rw [← hZ'c]
    have hprod : (Z'.card : ℝ) * (∑ u ∈ U, α_val u) = ∑ p ∈ U ×ˢ Z', φ_sym₀ s(p.1, p.2) := by
      rw [Finset.sum_product]
      trans ∑ u ∈ U, (Z'.card : ℝ) * α_val u
      · rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        symm
        trans ∑ _z ∈ Z', α_val u
        · refine Finset.sum_congr rfl fun z hz ↦ hφ_sym₀_UZ u hu z hz
        · simp [nsmul_eq_mul]
    rw [hprod]
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ by
        obtain ⟨huU, hzZ'⟩ := mem_product.mp hp
        have hne : p.1 ≠ p.2 := fun h ↦ by
          have c0 := (mem_filter.mp (mem_of_mem_erase hzZ')).2
          have cp := (mem_filter.mp (h ▸ huU)).2; omega
        have hadj : G.Adj p.1 p.2 := by
          rw [G.adj_comm]
          have hc0 := (mem_filter.mp (mem_of_mem_erase hzZ')).2
          by_contra hnot
          have : 0 < codeg G p.2 := Finset.card_pos.mpr ⟨p.1, (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne.symm, hnot⟩⟩; omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, ?_⟩,
          ⟨p.1, huU, by simp⟩, ⟨p.2, hzZ', by simp⟩⟩
        simp only [Sym2.mem_iff, not_or]
        exact ⟨fun h ↦ by have cp := (mem_filter.mp (h ▸ huU)).2; have c0 := (mem_filter.mp hz₀).2; omega,
               (Ne.symm (mem_erase.mp hzZ').1)⟩)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h1 h2
        · exfalso
          have hu1 := (mem_product.mp hp₁).1; have hz2 := (mem_product.mp hp₂).2
          have c0 := (mem_filter.mp (mem_of_mem_erase hz2)).2; have cp := (mem_filter.mp (h1 ▸ hu1)).2; omega)
      (fun e he ↦ by
        obtain ⟨_, ⟨u, huU, hue⟩, ⟨z, hzZ', hze⟩⟩ := mem_filter.mp he
        refine ⟨(u, z), mem_product.mpr ⟨huU, hzZ'⟩, ?_⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hue hze; rw [Sym2.eq_iff]
          rcases hue with rfl | rfl <;> rcases hze with h | h
          · exfalso; have c0 := (mem_filter.mp (mem_of_mem_erase (h ▸ hzZ'))).2; have cp := (mem_filter.mp huU).2; omega
          · left; exact ⟨rfl, h⟩
          · right; exact ⟨rfl, h⟩
          · exfalso; have c0 := (mem_filter.mp (mem_of_mem_erase (h ▸ hzZ'))).2; have cp := (mem_filter.mp huU).2; omega)
      (fun _ _ ↦ rfl)
  have hsum_UU : ∑ e ∈ E_UU, β_val e = ∑ e ∈ E_UU, φ_sym₀ e :=
    Finset.sum_congr rfl fun e he ↦ by
      have hc : e ∈ G.edgeFinset ∧ ∀ z ∈ Z, z ∉ e := ⟨(mem_filter.mp he).1, (mem_filter.mp he).2⟩
      dsimp only [β_val]
      split_ifs; rfl
  dsimp only
  rw [hsum_UZ', hsum_UU, ← Finset.sum_union hdisj23]
  calc
    ∑ e ∈ E_UZ' ∪ E_UU, φ_sym₀ e ≤ ∑ e ∈ E₀, φ_sym₀ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub23 fun _ _ _ ↦
          mul_nonneg (one_div_nonneg.mpr hNp_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ (hφ₀_bounds.1 _).1)
    _ ≤ 2 := by
        dsimp [φ_sym₀]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hper : ∀ π : PermZ', ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) ≤ 2 := by
          intro π
          have hfixU : ∀ w ∉ Z, extPerm π w = w := fun w hw ↦ by
            have : w ∉ Z' := fun h ↦ hw (mem_of_mem_erase h); simp [extPerm, this]
          have hEq0 : ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) = ∑ e' ∈ E₀, φ₀ e' := by
            refine Finset.sum_bij (fun e _ ↦ Sym2.map (extPerm π) e)
              (fun e he ↦ by
                obtain ⟨heG, hnz0⟩ := mem_filter.mp he
                induction e using Sym2.ind with
                | _ x y =>
                  refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((hAut_Z (extPerm π) hfixU x y).mpr (mem_edgeFinset.mp heG)), ?_⟩
                  simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                  simp only [Sym2.mem_iff, not_or] at hnz0
                  have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
                  exact ⟨fun h ↦ hnz0.1 ((extPerm π).injective (hz0f.trans h)),
                         fun h ↦ hnz0.2 ((extPerm π).injective (hz0f.trans h))⟩)
              (fun _ _ _ _ h ↦ Sym2.map.injective (extPerm π).injective h)
              (fun e' he' ↦ ⟨Sym2.map (extPerm π).symm e', ?_, by induction e' using Sym2.ind with | _ x y => simp⟩)
              (fun _ _ ↦ rfl)
            obtain ⟨heG', hnz0⟩ := mem_filter.mp he'
            induction e' using Sym2.ind with
            | _ x y =>
              have hinv : G.Adj ((extPerm π).symm x) ((extPerm π).symm y) := by
                rw [← hAut_Z (extPerm π) hfixU, (extPerm π).apply_symm_apply, (extPerm π).apply_symm_apply]; exact mem_edgeFinset.mp heG'
              refine mem_filter.mpr ⟨mem_edgeFinset.mpr hinv, ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
              simp only [Sym2.mem_iff, not_or] at hnz0
              have hz0f : extPerm π z₀ = z₀ := by simp [extPerm, hz0_notZ']
              exact ⟨fun h ↦ hnz0.1 (by rw [← hz0f, h, (extPerm π).apply_symm_apply]),
                     fun h ↦ hnz0.2 (by rw [← hz0f, h, (extPerm π).apply_symm_apply])⟩
          rw [hEq0]; exact hφ₀_bounds.2.2.1
        have hs : ∑ π : PermZ', ∑ e ∈ E₀, φ₀ (Sym2.map (extPerm π) e) ≤ Np * 2 := by
          calc
            _ ≤ ∑ _π : PermZ', (2 : ℝ) := Finset.sum_le_sum fun π _ ↦ hper π
            _ = Np * 2 := by simp [Np]
        have := mul_le_mul_of_nonneg_left hs (one_div_pos.mpr hNp_pos).le
        rwa [← mul_assoc, one_div_mul_cancel hNp_pos.ne', one_mul] at this

end TwinSymmetricDecompositions

end Erdos76
