module

public import Erdos76.NFour3a_Approaches

/-!
# Companion Paper Formalization (`arXiv:2008.05313` §4.3–§4.4): Fractional-Matching Averaging Engine

Proves the unified fractional-matching averaging theorem `twinSymmetric_approach_matching`
(Approach A, `n-four.tex` L560–L676 & L795–L940), parameterized by the `U`-edge slack transfer
`ρ ∈ [0, m β]` and integer budget `σ : Fin n → ℕ`, including our formal repair of the heavy-triangle
bound (`ω T ≤ 1 / 2`) on `{u, v, z}` triangles at `n-four.tex` L675.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section TwinMatchingApproach

set_option maxHeartbeats 400000 in
/-- **Unified Fractional-Matching Averaging Engine (Approach A, `n-four.tex` L560–L676 & L795–L940)**:
Given a `TwinSymmetricState G a` (`n ≥ 14`, `a ≤ 4`, `m = |Z| ≥ 4`), a slack transfer `0 ≤ ρ ≤ m β`,
and an integer budget `σ : Fin n → ℕ` with `σ u ≤ min a (codeg G u - 1)`, `2 a + ρ ≤ ∑_{u ∈ U} σ u`,
and satisfying the two off-diagonal Hall conditions `hHall_tot` and `hHall_single`, averaging
`ω = (1 / (n - 2)) (∑_{z ∈ Z} ω_z + ∑_{u ∈ U} ω_u + ω')` produces a valid
`IsBoundedUncoveredPacking G (1 / 2) a ω`. -/
theorem twinSymmetric_approach_matching {n a : ℕ} (hn : 14 ≤ n) (ha : a ≤ 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (ih1 : ∀ a' ≤ a, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 1) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (S : TwinSymmetricState G a)
    (hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)).card)
    (hγ_half : S.γ ≤ 1 / 2)
    (hα_half : ∀ u ∈ (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w),
      S.α_u u ≤ 1 / 2)
    (hα_tot_le2 :
      let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
      let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
      ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u) ≤ 2)
    (ρ : ℝ) (σ : Fin n → ℕ)
    (hρ_nn : 0 ≤ ρ)
    (hρ_le :
      let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
      let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
      ρ ≤ (Z.card : ℝ) * (∑ e ∈ E_UU, S.β_e e))
    (hσ_le : ∀ u ∈ (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w),
      σ u ≤ min a (codeg G u - 1))
    (hσ_budget :
      let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
      ((2 * a : ℕ) : ℝ) + ρ ≤ ((∑ u ∈ U, σ u : ℕ) : ℝ))
    (hHall_tot :
      let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
      let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
      let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
      (2 * (Z.card : ℝ) * (∑ e ∈ E_UU, S.β_e e) - 2 * ρ) +
        ((Z.card : ℝ) / 2) * (((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u)) ≤
        ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ))
    (hHall_single :
      let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
      let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
      let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
      let β_tot := ∑ e ∈ E_UU, S.β_e e
      let c_scale := if β_tot = 0 then (0 : ℝ) else 1 - ρ / ((Z.card : ℝ) * β_tot)
      ∀ v ∈ U, (Z.card : ℝ) * c_scale * (∑ u ∈ U, S.β_e s(u, v)) ≤
        (∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)) - ((codeg G v - 1 - σ v : ℕ) : ℝ)) :
    ∃ ω : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) ω := by
  classical
  let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
  let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
  let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
  have hZ4 : 4 ≤ Z.card := hm4
  have hUZ_card : U.card + Z.card = n := by
    have h := Finset.card_filter_add_card_filter_not (fun w : Fin n ↦ 0 < codeg G w) (s := Finset.univ)
    have hZeq : (Finset.univ : Finset (Fin n)).filter (fun w ↦ ¬ 0 < codeg G w) = Z := by
      ext w; simp [Z]
    rw [hZeq, card_univ, Fintype.card_fin] at h
    exact h
  let mR : ℝ := (Z.card : ℝ)
  let m1R : ℝ := ((Z.card - 1 : ℕ) : ℝ)
  let m2R : ℝ := ((Z.card - 2 : ℕ) : ℝ)
  have hmR_pos : 0 < mR := Nat.cast_pos.mpr (by omega)
  have hm1R_pos : 0 < m1R := Nat.cast_pos.mpr (by omega)
  have hm1_eq : m1R = mR - 1 := by dsimp [m1R, mR]; rw [Nat.cast_sub (by omega)]; norm_num
  have hm2_eq : m2R = mR - 2 := by dsimp [m2R, mR]; rw [Nat.cast_sub (by omega)]; norm_num
  let α_tot : ℝ := m1R * ∑ u ∈ U, S.α_u u
  let β_tot : ℝ := ∑ e ∈ E_UU, S.β_e e
  have hα_tot_nn : 0 ≤ α_tot := mul_nonneg hm1R_pos.le (Finset.sum_nonneg fun u _ ↦ S.hα_nn u)
  have hβ_tot_nn : 0 ≤ β_tot := Finset.sum_nonneg fun e _ ↦ S.hβ_nn e
  let c_scale : ℝ := if β_tot = 0 then 0 else 1 - ρ / (mR * β_tot)
  have hc_scale_01 : 0 ≤ c_scale ∧ c_scale ≤ 1 := by
    dsimp [c_scale]
    split_ifs with hb0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hmb_pos : 0 < mR * β_tot :=
        mul_pos hmR_pos (lt_of_le_of_ne hβ_tot_nn (Ne.symm hb0))
      have hdiv_le1 : ρ / (mR * β_tot) ≤ 1 := (div_le_one hmb_pos).mpr hρ_le
      have hdiv_nn : 0 ≤ ρ / (mR * β_tot) := div_nonneg hρ_nn hmb_pos.le
      exact ⟨by linarith, by linarith⟩
  have hρ_zero_of_β0 : β_tot = 0 → ρ = 0 := by
    intro hb0
    have hle : ρ ≤ mR * β_tot := hρ_le
    rw [hb0, mul_zero] at hle
    linarith
  have hc_scale_mul : mR * c_scale * β_tot = mR * β_tot - ρ := by
    dsimp [c_scale]
    split_ifs with hb0
    · rw [hb0, hρ_zero_of_β0 hb0]; ring
    · have hmb_ne : mR * β_tot ≠ 0 := mul_ne_zero hmR_pos.ne' hb0
      field_simp [hmb_ne]
  -- Step 1: Solve the off-diagonal fractional matching on U via exists_off_diag_fractional_matching!
  let τX : Fin n → ℝ := fun v ↦ mR * c_scale * ∑ u ∈ U, S.β_e s(u, v)
  let τY : Fin n → ℝ := fun u ↦ ((codeg G u - 1 - σ u : ℕ) : ℝ)
  let τZeta : ℝ := (mR / 2) * α_tot
  have hsum_τX : ∑ v ∈ U, τX v = 2 * mR * β_tot - 2 * ρ := by
    dsimp [τX]
    rw [← Finset.mul_sum, Finset.sum_comm, sum_UU_sym2_eq_two_mul G S.β_e S.hβ_supp]
    dsimp [β_tot, E_UU, U, Z] at hc_scale_mul ⊢
    linear_combination 2 * hc_scale_mul
  obtain ⟨ν, νZeta, hν_nn, hνZ_nn, hν_diag, hν_row, hν_col, hνZ_sum⟩ :=
    exists_off_diag_fractional_matching U τX τY τZeta
      (fun v _ ↦ mul_nonneg (mul_nonneg hmR_pos.le hc_scale_01.1)
        (Finset.sum_nonneg fun u _ ↦ S.hβ_nn _))
      (fun _ _ ↦ Nat.cast_nonneg _)
      (mul_nonneg (by positivity) hα_tot_nn)
      (by rw [hsum_τX]; exact hHall_tot)
      hHall_single
  -- Bounds on individual matching entries: ν u v ≤ mR and νZeta u ≤ Z.card.choose 2!
  have hν_le_mR : ∀ u ∈ U, ∀ v ∈ U, ν u v ≤ mR := by
    intro u hu v hv
    have h1 : ν u v ≤ ∑ u' ∈ U, ν u' v :=
      Finset.single_le_sum (fun u' _ ↦ hν_nn u' v) hu
    rw [hν_col v hv] at h1
    have hdeg_v : ∑ u' ∈ U, S.β_e s(u', v) ≤ 1 := by
      have hsym : ∑ u' ∈ U, S.β_e s(u', v) = ∑ u' ∈ U, S.β_e s(v, u') :=
        Finset.sum_congr rfl fun u' _ ↦ by rw [Sym2.eq_swap]
      rw [hsym]; exact S.hβ_deg_le1 v hv
    have hτX_le : τX v ≤ mR := by
      dsimp [τX]
      calc
        mR * c_scale * ∑ u' ∈ U, S.β_e s(u', v) ≤ mR * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc_scale_01.2 hmR_pos.le) hdeg_v
            (Finset.sum_nonneg fun _ _ ↦ S.hβ_nn _) (mul_nonneg hmR_pos.le zero_le_one)
        _ = mR := by ring
    exact h1.trans hτX_le
  have hchZ_pos : (0 : ℝ) < (Z.card.choose 2 : ℝ) := by
    have : 0 < Z.card.choose 2 := Nat.choose_pos (by omega)
    exact Nat.cast_pos.mpr this
  have hchZ_eq : (Z.card.choose 2 : ℝ) = mR * m1R / 2 := by
    rw [Nat.cast_choose_two]; dsimp [mR]; rw [← hm1_eq]
  have hνZ_le_ch : ∀ u ∈ U, νZeta u ≤ (Z.card.choose 2 : ℝ) := by
    intro u hu
    have h1 : νZeta u ≤ ∑ u' ∈ U, νZeta u' :=
      Finset.single_le_sum (fun u' _ ↦ hνZ_nn u') hu
    rw [hνZ_sum] at h1
    have hα2 : α_tot ≤ 2 := hα_tot_le2
    have hm1_ge3 : (3 : ℝ) ≤ m1R := by dsimp [m1R]; exact_mod_cast (show 3 ≤ Z.card - 1 by omega)
    rw [hchZ_eq]
    dsimp [τZeta] at h1
    nlinarith
  -- Step 2: For each u ∈ U, define the edge-decrement δ_edge u on G \ {u} and apply lem_integer_to_fractional!
  let δ_edge (u : Fin n) (e : Sym2 (Fin n)) : ℝ :=
    if ∀ w ∈ e, w ∈ Z then
      νZeta u / (Z.card.choose 2 : ℝ)
    else if ∃ z ∈ Z, z ∈ e then
      (∑ v ∈ U.filter (fun v ↦ v ∈ e), ν u v) / mR
    else 0
  have hδ_ZZ : ∀ u (z₁ z₂ : Fin n), z₁ ∈ Z → z₂ ∈ Z →
      δ_edge u s(z₁, z₂) = νZeta u / (Z.card.choose 2 : ℝ) := by
    intro u z₁ z₂ hz₁ hz₂
    have hall : ∀ w ∈ s(z₁, z₂), w ∈ Z := by
      intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    dsimp only [δ_edge]
    split_ifs
    rfl
  have hδ_UZ : ∀ u (v z : Fin n), v ∈ U → z ∈ Z →
      δ_edge u s(v, z) = ν u v / mR := by
    intro u v z hv hz
    have hv_notZ : v ∉ Z := fun h ↦ by
      have c0 := (mem_filter.mp h).2; have cp := (mem_filter.mp hv).2; omega
    have hnall : ¬ (∀ w ∈ s(v, z), w ∈ Z) := fun hall ↦ hv_notZ (hall v (by simp))
    have hex : ∃ z' ∈ Z, z' ∈ s(v, z) := ⟨z, hz, by simp⟩
    have hfilt : U.filter (fun w ↦ w ∈ s(v, z)) = {v} := by
      ext w; simp only [mem_filter, Sym2.mem_iff, mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hwU, rfl | rfl⟩
        · rfl
        · exfalso; have c0 := (mem_filter.mp hz).2; have cp := (mem_filter.mp hwU).2; omega
      · rintro rfl; exact ⟨hv, Or.inl rfl⟩
    dsimp only [δ_edge]
    simp only [hnall, hex, ↓reduceIte, hfilt, sum_singleton]
  have hδ_UU : ∀ u (x y : Fin n), x ∈ U → y ∈ U → δ_edge u s(x, y) = 0 := by
    intro u x y hx hy
    have hx_notZ : x ∉ Z := fun h ↦ by have c0 := (mem_filter.mp h).2; have cp := (mem_filter.mp hx).2; omega
    have hy_notZ : y ∉ Z := fun h ↦ by have c0 := (mem_filter.mp h).2; have cp := (mem_filter.mp hy).2; omega
    have hnall : ¬ (∀ w ∈ s(x, y), w ∈ Z) := fun hall ↦ hx_notZ (hall x (by simp))
    have hnex : ¬ (∃ z ∈ Z, z ∈ s(x, y)) := by
      rintro ⟨z, hz, hmem⟩; rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl <;> [exact hx_notZ hz; exact hy_notZ hz]
    dsimp only [δ_edge]; simp only [hnall, hnex, ↓reduceIte]
  have hδ_01 : ∀ u ∈ U, ∀ e ∈ G.edgeFinset, 0 ≤ δ_edge u e ∧ δ_edge u e ≤ 1 := by
    intro u hu e heG
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hxZ : x ∈ Z <;> by_cases hyZ : y ∈ Z
      · rw [hδ_ZZ u x y hxZ hyZ]
        exact ⟨div_nonneg (hνZ_nn u) hchZ_pos.le, (div_le_one hchZ_pos).mpr (hνZ_le_ch u hu)⟩
      · have hyU : y ∈ U := by
          simp only [Z, mem_filter, mem_univ, true_and] at hyZ
          exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hyZ⟩
        rw [Sym2.eq_swap, hδ_UZ u y x hyU hxZ]
        exact ⟨div_nonneg (hν_nn u y) hmR_pos.le, (div_le_one hmR_pos).mpr (hν_le_mR u hu y hyU)⟩
      · have hxU : x ∈ U := by
          simp only [Z, mem_filter, mem_univ, true_and] at hxZ
          exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hxZ⟩
        rw [hδ_UZ u x y hxU hyZ]
        exact ⟨div_nonneg (hν_nn u x) hmR_pos.le, (div_le_one hmR_pos).mpr (hν_le_mR u hu x hxU)⟩
      · have hxU : x ∈ U := by
          simp only [Z, mem_filter, mem_univ, true_and] at hxZ
          exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hxZ⟩
        have hyU : y ∈ U := by
          simp only [Z, mem_filter, mem_univ, true_and] at hyZ
          exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hyZ⟩
        rw [hδ_UU u x y hxU hyU]
        exact ⟨le_rfl, zero_le_one⟩
  -- Apply lem_integer_to_fractional for each u ∈ U!
  have hex_ω_u : ∀ u ∈ U, ∃ (ω_u : Finset (Fin n) → ℝ≥0) (ψ_u : Sym2 (Fin n) → ℝ),
      (∀ T, ω_u T ≠ 0 → G.IsNClique 3 T ∧ u ∉ T) ∧
      (∀ T, (ω_u T : ℝ) ≤ 1 / 2) ∧
      (∀ e, 0 ≤ ψ_u e) ∧
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ u ∉ e), ψ_u e ≤ ((a - σ u : ℕ) : ℝ)) ∧
      (∀ e ∈ G.edgeFinset, u ∉ e → (edgeLoad ω_u e : ℝ) + ψ_u e = 1 - δ_edge u e) := by
    intro u hu
    let Vrem := (Finset.univ : Finset (Fin n)).erase u
    let eVu : Fin (n - 1) ≃ {w // w ∈ Vrem} :=
      (Vrem.equivFin.trans (finCongr (by simp [Vrem]))).symm
    let emb_u : Fin (n - 1) ↪ Fin n := eVu.toEmbedding.trans (Function.Embedding.subtype _)
    let φ_u : Sym2 (Fin (n - 1)) → ℝ := fun e' ↦
      if Sym2.map emb_u e' ∈ G.edgeFinset then 1 - δ_edge u (Sym2.map emb_u e') else 0
    have hφ_diag : ∀ e' : Sym2 (Fin (n - 1)), e'.IsDiag → φ_u e' = 0 := by
      intro e' hdiag
      induction e' using Sym2.ind with
      | _ j₁ j₂ =>
        rw [Sym2.mk_isDiag_iff] at hdiag; subst hdiag
        have hnot : Sym2.map emb_u s(j₁, j₁) ∉ G.edgeFinset := by
          rw [Sym2.map_mk, mem_edgeFinset]; exact G.loopless.irrefl _
        dsimp only [φ_u]; simp only [hnot, ↓reduceIte]
    have hφ_01 : ∀ e', 0 ≤ φ_u e' ∧ φ_u e' ≤ 1 := by
      intro e'; dsimp only [φ_u]; split_ifs with heG
      · have hd := hδ_01 u hu _ heG; exact ⟨by linarith, by linarith⟩
      · exact ⟨le_rfl, zero_le_one⟩
    -- Compute missing weight ∑_{e' ∈ offDiagSym2 (Fin (n - 1))} (1 - φ_u e') ≤ (n - 1) - 4 + (a - σ u)!
    have hφ_miss : ∑ e' ∈ offDiagSym2 (Fin (n - 1)), (1 - φ_u e') ≤
        (((n - 1) - 4 + (a - σ u) : ℕ) : ℝ) := by
      let Off_u := (offDiagSym2 (Fin n)).filter (fun e ↦ u ∉ e)
      have hbij_off : ∑ e' ∈ offDiagSym2 (Fin (n - 1)), (1 - φ_u e') =
          ∑ e ∈ Off_u, (if e ∈ G.edgeFinset then δ_edge u e else 1) := by
        refine Finset.sum_bij (fun e' _ ↦ Sym2.map emb_u e')
          (fun e' he' ↦ by
            rw [mem_offDiagSym2_iff] at he'
            induction e' using Sym2.ind with
            | _ j₁ j₂ =>
              have hne : j₁ ≠ j₂ := Sym2.mk_isDiag_iff.not.mp he'
              refine mem_filter.mpr ⟨mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hne (emb_u.injective h))), ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
              exact ⟨(Ne.symm (mem_erase.mp (eVu j₁).2).1), (Ne.symm (mem_erase.mp (eVu j₂).2).1)⟩)
          (fun _ _ _ _ h ↦ Sym2.map.injective emb_u.injective h)
          (fun e he ↦ by
            obtain ⟨hoff, hnu⟩ := mem_filter.mp he
            rw [mem_offDiagSym2_iff] at hoff
            induction e using Sym2.ind with
            | _ v₁ v₂ =>
              simp only [Sym2.mem_iff, not_or] at hnu
              let j₁ := eVu.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm hnu.1), mem_univ _⟩⟩
              let j₂ := eVu.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm hnu.2), mem_univ _⟩⟩
              have hmap : Sym2.map emb_u s(j₁, j₂) = s(v₁, v₂) := by simp [emb_u, j₁, j₂]
              refine ⟨s(j₁, j₂), mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr fun h ↦ hoff (Sym2.mk_isDiag_iff.mpr ?_)), hmap⟩
              have := congrArg emb_u h; simpa [emb_u, j₁, j₂] using this)
          (fun e' _ ↦ by dsimp [φ_u]; split_ifs <;> ring)
      rw [hbij_off, ← Finset.sum_filter_add_sum_filter_not Off_u (fun e ↦ e ∈ G.edgeFinset)]
      -- Second part: non-edges of G not incident to u = numMissingEdges G - codeg G u!
      have hNon_eq : Off_u.filter (fun e ↦ e ∉ G.edgeFinset) =
          Gᶜ.edgeFinset.filter (fun e ↦ u ∉ e) := by
        ext e; induction e using Sym2.ind with
        | _ v₁ v₂ =>
          simp only [Off_u, mem_filter, mem_offDiagSym2_iff, Sym2.mk_isDiag_iff, mem_edgeFinset,
            mem_edgeSet, compl_adj]
          exact ⟨fun ⟨⟨hne, hnu⟩, hnot⟩ ↦ ⟨⟨hne, hnot⟩, hnu⟩,
                 fun ⟨⟨hne, hnot⟩, hnu⟩ ↦ ⟨⟨hne, hnu⟩, hnot⟩⟩
      have hNon_card : (Gᶜ.edgeFinset.filter (fun e ↦ u ∉ e)).card + codeg G u = numMissingEdges G := by
        have h := Finset.card_filter_add_card_filter_not (fun e ↦ u ∉ e) (s := Gᶜ.edgeFinset)
        have hInc : (Gᶜ.edgeFinset.filter (fun e ↦ ¬ u ∉ e)).card = codeg G u := by
          have hEqI : Gᶜ.edgeFinset.filter (fun e ↦ ¬ u ∉ e) =
              (Gᶜ.neighborFinset u).image (fun v ↦ s(u, v)) := by
            ext e; induction e using Sym2.ind with
            | _ v₁ v₂ =>
              simp only [mem_filter, mem_edgeFinset, mem_edgeSet, not_not, Sym2.mem_iff,
                mem_image, mem_neighborFinset, Sym2.eq_iff]
              refine ⟨?_, ?_⟩
              · rintro ⟨hadj, rfl | rfl⟩
                · exact ⟨v₂, hadj, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨v₁, hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
              · rintro ⟨v, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact ⟨hadj, Or.inl rfl⟩
                · exact ⟨hadj.symm, Or.inr rfl⟩
          rw [hEqI, Finset.card_image_of_injective _ (fun v₁ v₂ h' ↦ by
            rw [Sym2.eq_iff] at h'; rcases h' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
          exact Gᶜ.card_neighborFinset_eq_degree u
        rw [hInc] at h
        simpa [numMissingEdges] using h
      have hsum_non : ∑ e ∈ Off_u.filter (fun e ↦ e ∉ G.edgeFinset),
          (if e ∈ G.edgeFinset then δ_edge u e else 1) = ((numMissingEdges G - codeg G u : ℕ) : ℝ) := by
        trans ∑ _e ∈ Off_u.filter (fun e ↦ e ∉ G.edgeFinset), (1 : ℝ)
        · refine Finset.sum_congr rfl fun e he ↦ by simp [(mem_filter.mp he).2]
        · rw [Finset.sum_const, hNon_eq, nsmul_eq_mul, mul_one]
          have : (Gᶜ.edgeFinset.filter (fun e ↦ u ∉ e)).card = numMissingEdges G - codeg G u := by omega
          rw [this]
      -- First part: edges of G not incident to u split into E_ZZ (card = Z.card.choose 2) and E_UZ_u ((U.erase u) ×ˢ Z)!
      let Eu := G.edgeFinset.filter (fun e ↦ u ∉ e)
      have hOff_G : Off_u.filter (fun e ↦ e ∈ G.edgeFinset) = Eu := by
        ext e; induction e using Sym2.ind with
        | _ v₁ v₂ =>
          simp only [Off_u, Eu, mem_filter, mem_offDiagSym2_iff, Sym2.mk_isDiag_iff, mem_edgeFinset]
          exact ⟨fun ⟨⟨_, hnu⟩, hadj⟩ ↦ ⟨hadj, hnu⟩, fun ⟨hadj, hnu⟩ ↦ ⟨⟨hadj.ne, hnu⟩, hadj⟩⟩
      have hsum_δ : ∑ e ∈ Off_u.filter (fun e ↦ e ∈ G.edgeFinset),
          (if e ∈ G.edgeFinset then δ_edge u e else 1) =
          (∑ v ∈ U, ν u v) + νZeta u := by
        rw [hOff_G]
        trans ∑ e ∈ Eu, δ_edge u e
        · refine Finset.sum_congr rfl fun e he ↦ by simp [(mem_filter.mp he).1]
        -- Partition the support of δ_edge u on Eu into E_ZZ and E_UZ_u!
        let E_ZZ := (offDiagSym2 (Fin n)).filter (fun e ↦ ∀ w ∈ e, w ∈ Z)
        let E_UZ_u := ((U.erase u) ×ˢ Z).image (fun p ↦ s(p.1, p.2))
        have hdisj_Z_UZ : Disjoint E_ZZ E_UZ_u := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
          have hpU : p.1 ∈ U := mem_of_mem_erase (mem_product.mp hp).1
          have hpZ : p.1 ∈ Z := (mem_filter.mp h1).2 p.1 (by simp)
          have c0 := (mem_filter.mp hpZ).2; have cp := (mem_filter.mp hpU).2; omega
        have hsub_Eu : E_ZZ ∪ E_UZ_u ⊆ Eu := by
          intro e he; rw [mem_union] at he
          rcases he with h1 | h2
          · obtain ⟨hoff, hallZ⟩ := mem_filter.mp h1
            rw [mem_offDiagSym2_iff] at hoff
            induction e using Sym2.ind with
            | _ z₁ z₂ =>
              have hz1 := hallZ z₁ (by simp)
              have hz2 := hallZ z₂ (by simp)
              have hne : z₁ ≠ z₂ := Sym2.mk_isDiag_iff.not.mp hoff
              have hu_notZ : u ∉ Z := fun h ↦ by have c0 := (mem_filter.mp h).2; have cp := (mem_filter.mp hu).2; omega
              refine mem_filter.mpr ⟨mem_edgeFinset.mpr (adj_of_codeg_zero G (mem_filter.mp hz1).2 hne), ?_⟩
              rw [Sym2.mem_iff, not_or]
              exact ⟨fun h ↦ hu_notZ (h ▸ hz1), fun h ↦ hu_notZ (h ▸ hz2)⟩
          · obtain ⟨⟨v, z⟩, hp, rfl⟩ := mem_image.mp h2
            obtain ⟨hvU', hzZ⟩ := mem_product.mp hp
            have hvU := mem_of_mem_erase hvU'
            have hvz : v ≠ z := fun h ↦ by
              have c0 : codeg G z = 0 := (mem_filter.mp hzZ).2
              have cp : 0 < codeg G v := (mem_filter.mp hvU).2
              subst h; omega
            have hu_notZ : u ∉ Z := fun h ↦ by have c0 := (mem_filter.mp h).2; have cp := (mem_filter.mp hu).2; omega
            refine mem_filter.mpr ⟨mem_edgeFinset.mpr (adj_of_codeg_zero G (mem_filter.mp hzZ).2 hvz.symm).symm, ?_⟩
            rw [Sym2.mem_iff, not_or]
            exact ⟨(Ne.symm (mem_erase.mp hvU').1), fun h ↦ hu_notZ (h ▸ hzZ)⟩
        have hEq_supp : ∑ e ∈ Eu, δ_edge u e = ∑ e ∈ E_ZZ ∪ E_UZ_u, δ_edge u e := by
          symm
          refine Finset.sum_subset hsub_Eu fun e he hnot ↦ ?_
          rw [mem_union, not_or] at hnot
          obtain ⟨heG, hnu⟩ := mem_filter.mp he
          induction e using Sym2.ind with
          | _ x y =>
            have hxy := mem_edgeFinset.mp heG
            simp only [Sym2.mem_iff, not_or] at hnu
            by_cases hxZ : x ∈ Z <;> by_cases hyZ : y ∈ Z
            · exfalso; apply hnot.1
              refine mem_filter.mpr ⟨mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hxy.ne), ?_⟩
              intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
            · exfalso; apply hnot.2
              have hyU : y ∈ U := by
                simp only [Z, mem_filter, mem_univ, true_and] at hyZ
                exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hyZ⟩
              exact mem_image.mpr ⟨(y, x), mem_product.mpr ⟨mem_erase.mpr ⟨Ne.symm hnu.2, hyU⟩, hxZ⟩, Sym2.eq_swap⟩
            · exfalso; apply hnot.2
              have hxU : x ∈ U := by
                simp only [Z, mem_filter, mem_univ, true_and] at hxZ
                exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hxZ⟩
              exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨Ne.symm hnu.1, hxU⟩, hyZ⟩, rfl⟩
            · have hxU : x ∈ U := by
                simp only [Z, mem_filter, mem_univ, true_and] at hxZ
                exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hxZ⟩
              have hyU : y ∈ U := by
                simp only [Z, mem_filter, mem_univ, true_and] at hyZ
                exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hyZ⟩
              exact hδ_UU u x y hxU hyU
        rw [hEq_supp, Finset.sum_union hdisj_Z_UZ, add_comm]
        congr 1
        · -- ∑_{e ∈ E_UZ_u} δ_edge u e = ∑_{v ∈ U} ν u v!
          have hinj_UZ : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
              (((U.erase u) ×ˢ Z : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
            intro p₁ hp₁ p₂ hp₂ hEq
            rw [mem_coe] at hp₁ hp₂
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact Prod.ext h1 h2
            · exfalso
              have hv1 := mem_of_mem_erase (mem_product.mp hp₁).1
              have hz2 := (mem_product.mp hp₂).2
              have c0 : codeg G p₂.2 = 0 := (mem_filter.mp hz2).2
              have cp : 0 < codeg G p₁.1 := (mem_filter.mp hv1).2
              rw [h1] at cp; omega
          rw [Finset.sum_image hinj_UZ, Finset.sum_product]
          trans ∑ v ∈ U.erase u, ν u v
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            trans ∑ _z ∈ Z, (ν u v / mR)
            · refine Finset.sum_congr rfl fun z hz ↦ hδ_UZ u v z (mem_of_mem_erase hv) hz
            · rw [Finset.sum_const, nsmul_eq_mul]
              change mR * (ν u v / mR) = ν u v
              exact mul_div_cancel₀ _ hmR_pos.ne'
          · have her := Finset.add_sum_erase U (fun v ↦ ν u v) hu
            rw [hν_diag u, zero_add] at her
            exact her
        · -- ∑_{e ∈ E_ZZ} δ_edge u e = νZeta u!
          have hEZZ_card : E_ZZ.card = Z.card.choose 2 := by
            let eZ : Z ≃ Fin Z.card := Z.equivFin
            have hc_off : Z.card.choose 2 = (offDiagSym2 (Fin Z.card)).card := by
              rw [card_offDiagSym2, Fintype.card_fin]
            rw [hc_off]
            refine Finset.card_bij
              (fun e he ↦ Sym2.pmap (fun w hw ↦ eZ ⟨w, hw⟩) e (fun w hw ↦ (mem_filter.mp he).2 w hw))
              (fun e he ↦ by
                obtain ⟨hoff, _⟩ := mem_filter.mp he
                rw [mem_offDiagSym2_iff] at hoff ⊢
                induction e using Sym2.ind with
                | _ z₁ z₂ =>
                  simp only [Sym2.pmap_pair, Sym2.mk_isDiag_iff] at hoff ⊢
                  exact fun h ↦ hoff (Subtype.ext_iff.mp (eZ.injective h)))
              (fun e₁ _ e₂ _ hEq ↦ by
                induction e₁ using Sym2.ind with
                | _ x₁ y₁ =>
                  induction e₂ using Sym2.ind with
                  | _ x₂ y₂ =>
                    simp only [Sym2.pmap_pair, Sym2.eq_iff] at hEq ⊢
                    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left; exact ⟨Subtype.ext_iff.mp (eZ.injective h1), Subtype.ext_iff.mp (eZ.injective h2)⟩
                    · right; exact ⟨Subtype.ext_iff.mp (eZ.injective h1), Subtype.ext_iff.mp (eZ.injective h2)⟩)
              (fun e' he' ↦ by
                rw [mem_offDiagSym2_iff] at he'
                induction e' using Sym2.ind with
                | _ i j =>
                  let x := (eZ.symm i).1
                  let y := (eZ.symm j).1
                  have hxZ : x ∈ Z := (eZ.symm i).2
                  have hyZ : y ∈ Z := (eZ.symm j).2
                  have hne : x ≠ y := fun h ↦ he' (Sym2.mk_isDiag_iff.mpr (eZ.symm.injective (Subtype.ext h)))
                  refine ⟨s(x, y), mem_filter.mpr ⟨mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hne), ?_⟩,
                    by simp [Sym2.pmap_pair, x, y]⟩
                  intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption)
          trans ∑ _e ∈ E_ZZ, (νZeta u / (Z.card.choose 2 : ℝ))
          · refine Finset.sum_congr rfl fun e he ↦ ?_
            induction e using Sym2.ind with
            | _ z₁ z₂ => exact hδ_ZZ u z₁ z₂ ((mem_filter.mp he).2 z₁ (by simp)) ((mem_filter.mp he).2 z₂ (by simp))
          · rw [Finset.sum_const, hEZZ_card, nsmul_eq_mul, mul_div_cancel₀ _ hchZ_pos.ne']
      rw [hsum_δ, hsum_non]
      have hrow := hν_row u hu
      have hσ_u := hσ_le u hu
      have hcodeg_pos : 1 ≤ codeg G u := (mem_filter.mp hu).2
      have hcodeg_le_miss : codeg G u ≤ numMissingEdges G := by omega
      have hnat_eq : (numMissingEdges G - codeg G u) + (codeg G u - 1 - σ u) =
          (n - 1) - 4 + (a - σ u) := by omega
      have hcast_eq : ((numMissingEdges G - codeg G u : ℕ) : ℝ) + ((codeg G u - 1 - σ u : ℕ) : ℝ) =
          (((n - 1) - 4 + (a - σ u) : ℕ) : ℝ) := by exact_mod_cast hnat_eq
      dsimp [τY] at hrow
      linarith
    -- Invoke lem_integer_to_fractional on φ_u!
    have hσ_le_a : σ u ≤ a := (hσ_le u hu).trans (min_le_left _ _)
    obtain ⟨w_u', hw_u'⟩ := lem_integer_to_fractional (ih1 (a - σ u) (by omega))
      φ_u hφ_diag hφ_01 hφ_miss
    let ω_u := pushPacking emb_u w_u'
    let ψ_u : Sym2 (Fin n) → ℝ := fun e ↦
      if e ∈ G.edgeFinset ∧ u ∉ e then (1 - δ_edge u e) - (edgeLoad ω_u e : ℝ) else 0
    have hω_u_supp : ∀ T, ω_u T ≠ 0 → G.IsNClique 3 T ∧ u ∉ T := by
      intro T hT
      dsimp [ω_u, pushPacking] at hT
      have hsub : T ⊆ Finset.univ.image emb_u := by by_contra hns; simp [hns] at hT
      simp only [hsub, ↓reduceIte] at hT
      let S := T.preimage emb_u (Set.injOn_of_injective emb_u.injective)
      have hc3 : S.card = 3 := (hw_u'.1 S hT).1
      have hmapT : S.map emb_u = T := by
        ext x; rw [mem_map]; simp only [S, mem_preimage]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hx ↦ by obtain ⟨j, _, rfl⟩ := mem_image.mp (hsub hx); exact ⟨j, hx, rfl⟩⟩
      refine ⟨?_, fun huT ↦ ?_⟩
      · rw [← hmapT, isNClique_iff]
        refine ⟨fun v₁ hv₁ v₂ hv₂ hne ↦ ?_, by rw [card_map]; exact hc3⟩
        obtain ⟨j₁, hj₁, rfl⟩ := mem_map.mp hv₁
        obtain ⟨j₂, hj₂, rfl⟩ := mem_map.mp hv₂
        by_contra hnot
        have hnotE : Sym2.map emb_u s(j₁, j₂) ∉ G.edgeFinset := by
          rw [Sym2.map_mk, mem_edgeFinset]; exact hnot
        have hφ0 : φ_u s(j₁, j₂) = 0 := by dsimp only [φ_u]; simp only [hnotE, ↓reduceIte]
        have hload0 : (edgeLoad w_u' s(j₁, j₂) : ℝ) ≤ 0 := by rw [← hφ0]; exact hw_u'.2.1 _
        have hmem_te : s(j₁, j₂) ∈ triangleEdges S :=
          mem_triangleEdges_iff.mpr ⟨fun h ↦ hne (congrArg emb_u h), hj₁, hj₂⟩
        have hle_single : (w_u' S : ℝ) ≤ (edgeLoad w_u' s(j₁, j₂) : ℝ) := by
          unfold edgeLoad; rw [NNReal.coe_sum]
          exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (mem_filter.mpr ⟨mem_univ _, hmem_te⟩)
        have hw_pos : 0 < (w_u' S : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
        linarith
      · obtain ⟨j, _, hjEq⟩ := mem_image.mp (hsub huT)
        exact (mem_erase.mp (eVu j).2).1 hjEq
    refine ⟨ω_u, ψ_u, hω_u_supp, fun T ↦ pushPacking_le emb_u hw_u'.2.2.1 (by norm_num) T, ?_, ?_, ?_⟩
    · intro e
      dsimp [ψ_u]; split_ifs with hc
      · obtain ⟨heG, hnu⟩ := hc
        induction e using Sym2.ind with
        | _ v₁ v₂ =>
          simp only [Sym2.mem_iff, not_or] at hnu
          let j₁ := eVu.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm hnu.1), mem_univ _⟩⟩
          let j₂ := eVu.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm hnu.2), mem_univ _⟩⟩
          have hm1 : emb_u j₁ = v₁ := by simp [emb_u, j₁]
          have hm2 : emb_u j₂ = v₂ := by simp [emb_u, j₂]
          have hmap : Sym2.map emb_u s(j₁, j₂) = s(v₁, v₂) := by simp [emb_u, j₁, j₂]
          have hle := hw_u'.2.1 s(j₁, j₂)
          dsimp only [φ_u] at hle
          rw [hmap] at hle
          simp only [heG, ↓reduceIte] at hle
          have hedge_eq : edgeLoad ω_u s(v₁, v₂) = edgeLoad w_u' s(j₁, j₂) := by
            dsimp only [ω_u]; rw [← hm1, ← hm2, pushPacking_edgeLoad_map]
          rw [hedge_eq]
          linarith
      · exact le_rfl
    · -- ∑_{e ∈ G.edgeFinset with u ∉ e} ψ_u e ≤ a - σ u!
      let Eu_pre := (offDiagSym2 (Fin (n - 1))).filter (fun e' ↦ Sym2.map emb_u e' ∈ G.edgeFinset)
      have hEq_unc : ∑ e ∈ G.edgeFinset.filter (fun e ↦ u ∉ e), ψ_u e =
          ∑ e' ∈ Eu_pre, (φ_u e' - (edgeLoad w_u' e' : ℝ)) := by
        symm
        refine Finset.sum_bij (fun e' _ ↦ Sym2.map emb_u e')
          (fun e' he' ↦ by
            obtain ⟨_, heG⟩ := mem_filter.mp he'
            refine mem_filter.mpr ⟨heG, ?_⟩
            induction e' using Sym2.ind with
            | _ j₁ j₂ =>
              simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
              exact ⟨(Ne.symm (mem_erase.mp (eVu j₁).2).1), (Ne.symm (mem_erase.mp (eVu j₂).2).1)⟩)
          (fun _ _ _ _ h ↦ Sym2.map.injective emb_u.injective h)
          (fun e he ↦ by
            obtain ⟨heG, hnu⟩ := mem_filter.mp he
            have hxy := mem_edgeFinset.mp heG
            induction e using Sym2.ind with
            | _ v₁ v₂ =>
              simp only [Sym2.mem_iff, not_or] at hnu
              let j₁ := eVu.symm ⟨v₁, mem_erase.mpr ⟨(Ne.symm hnu.1), mem_univ _⟩⟩
              let j₂ := eVu.symm ⟨v₂, mem_erase.mpr ⟨(Ne.symm hnu.2), mem_univ _⟩⟩
              have hmap : Sym2.map emb_u s(j₁, j₂) = s(v₁, v₂) := by simp [emb_u, j₁, j₂]
              refine ⟨s(j₁, j₂), mem_filter.mpr ⟨mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr fun h ↦ hxy.ne ?_), by rwa [hmap]⟩, hmap⟩
              have := congrArg emb_u h; simpa [emb_u, j₁, j₂] using this)
          (fun e' he' ↦ by
            have heG := (mem_filter.mp he').2
            induction e' using Sym2.ind with
            | _ j₁ j₂ =>
              have hnu : u ∉ Sym2.map emb_u s(j₁, j₂) := by
                simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                exact ⟨(Ne.symm (mem_erase.mp (eVu j₁).2).1), (Ne.symm (mem_erase.mp (eVu j₂).2).1)⟩
              have hc : Sym2.map emb_u s(j₁, j₂) ∈ G.edgeFinset ∧ u ∉ Sym2.map emb_u s(j₁, j₂) :=
                ⟨heG, hnu⟩
              dsimp only [ψ_u, φ_u, ω_u]
              split_ifs
              rw [Sym2.map_mk, pushPacking_edgeLoad_map])
      rw [hEq_unc]
      calc
        ∑ e' ∈ Eu_pre, (φ_u e' - (edgeLoad w_u' e' : ℝ))
          ≤ ∑ e' ∈ offDiagSym2 (Fin (n - 1)), (φ_u e' - (edgeLoad w_u' e' : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun e' _ _ ↦ sub_nonneg.mpr (hw_u'.2.1 e')
        _ ≤ ((a - σ u : ℕ) : ℝ) := hw_u'.2.2.2
    · intro e heG hnu
      dsimp only [ψ_u]
      split_ifs with hc
      · ring
      · exact (hc ⟨heG, hnu⟩).elim
  choose ω_u ψ_u hω_u_supp hω_u_heavy hψ_u_nn hψ_u_sum hω_u_part using
    fun (u : {u // u ∈ U}) ↦ hex_ω_u u.1 u.2
  -- Step 3: Define ω', ψ', W, and D = (n - 2 : ℝ)!
  let fUVZ : Sym2 (Fin n) → ℝ := fun e ↦ c_scale * S.β_e e
  have hfUVZ_nn : ∀ e, 0 ≤ fUVZ e := fun e ↦ mul_nonneg hc_scale_01.1 (S.hβ_nn e)
  let ω' := twinTemplatePacking G fUVZ S.α_u S.γ
  let ψ' : Sym2 (Fin n) → ℝ := fun e ↦
    if e ∈ E_UU then (if β_tot = 0 then 0 else (ρ / β_tot) * S.β_e e) else 0
  have hψ'_nn : ∀ e, 0 ≤ ψ' e := by
    intro e; dsimp [ψ']; split_ifs with h1 hb0
    · exact le_rfl
    · exact mul_nonneg (div_nonneg hρ_nn hβ_tot_nn) (S.hβ_nn e)
    · exact le_rfl
  let W : Finset (Fin n) → ℝ≥0 := fun T ↦
    (∑ z ∈ Z, S.ω_z z T) + (∑ u : {u // u ∈ U}, ω_u u T) + ω' T
  let D : ℝ := ((n - 2 : ℕ) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
  have hD_eq : D = (n : ℝ) - 2 := by dsimp [D]; rw [Nat.cast_sub (by omega)]; norm_num
  -- Exact edge-load + uncovered conservation on every edge e ∈ G.edgeFinset:
  have hEdge_eq : ∀ e ∈ G.edgeFinset,
      (edgeLoad W e : ℝ) +
        (∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e) +
        (∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), ψ_u u e) +
        ψ' e = D := by
    intro e heG
    have hloadW : (edgeLoad W e : ℝ) =
        (∑ z ∈ Z.filter (fun z ↦ z ∉ e), (edgeLoad (S.ω_z z) e : ℝ)) +
        (∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), (edgeLoad (ω_u u) e : ℝ)) +
        (edgeLoad ω' e : ℝ) := by
      unfold edgeLoad W
      simp_rw [NNReal.coe_sum, NNReal.coe_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1; congr 1
      · simp_rw [NNReal.coe_sum]; rw [Finset.sum_comm]; symm
        refine Finset.sum_subset (filter_subset _ _) fun z hz hnot ↦ ?_
        rw [mem_filter] at hnot
        have hzin : z ∈ e := Classical.not_not.mp fun h ↦ hnot ⟨hz, h⟩
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        by_contra hne
        have hz_out := (S.hω_supp z hz T (NNReal.coe_ne_zero.mp hne)).2
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_filter, mem_triangleEdges_iff] at hT
          rw [Sym2.mem_iff] at hzin; rcases hzin with rfl | rfl <;> [exact hz_out hT.2.2.1; exact hz_out hT.2.2.2]
      · simp_rw [NNReal.coe_sum]; rw [Finset.sum_comm]; symm
        refine Finset.sum_subset (filter_subset _ _) fun u _ hnot ↦ ?_
        rw [mem_filter] at hnot
        have huin : u.1 ∈ e := Classical.not_not.mp fun h ↦ hnot ⟨mem_univ _, h⟩
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        by_contra hne
        have hu_out := (hω_u_supp u T (NNReal.coe_ne_zero.mp hne)).2
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_filter, mem_triangleEdges_iff] at hT
          rw [Sym2.mem_iff] at huin; rcases huin with rfl | rfl <;> [exact hu_out hT.2.2.1; exact hu_out hT.2.2.2]
    have hrearr : (edgeLoad W e : ℝ) +
        (∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e) +
        (∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), ψ_u u e) +
        ψ' e =
        (∑ z ∈ Z.filter (fun z ↦ z ∉ e), ((edgeLoad (S.ω_z z) e : ℝ) + S.ψ_z z e)) +
        (∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), ((edgeLoad (ω_u u) e : ℝ) + ψ_u u e)) +
        (edgeLoad ω' e : ℝ) + ψ' e := by
      rw [hloadW, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    rw [hrearr]
    have hU_sum_eq : ∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e),
        ((edgeLoad (ω_u u) e : ℝ) + ψ_u u e) =
        ∑ u ∈ U.filter (fun u ↦ u ∉ e), (1 - δ_edge u e) := by
      trans ∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), (1 - δ_edge u.1 e)
      · refine Finset.sum_congr rfl fun u hu ↦ hω_u_part u e heG (mem_filter.mp hu).2
      · refine Finset.sum_bij (fun u _ ↦ u.1)
          (fun u hu ↦ mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, (mem_filter.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    rw [hU_sum_eq]
    have hUc_eq : (U.card : ℝ) = (n : ℝ) - mR := by
      have : (U.card : ℝ) + mR = (n : ℝ) := by dsimp only [mR]; exact_mod_cast hUZ_card
      linarith
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp heG
      by_cases cx : codeg G x = 0 <;> by_cases cy : codeg G y = 0
      · -- Case ZZ: x, y ∈ Z
        have hxZ : x ∈ Z := mem_filter.mpr ⟨mem_univ _, cx⟩
        have hyZ : y ∈ Z := mem_filter.mpr ⟨mem_univ _, cy⟩
        have hZ_filt : Z.filter (fun z ↦ z ∉ s(x, y)) = (Z.erase x).erase y := by
          ext z; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hz, h1, h2⟩ ↦ ⟨h2, h1, hz⟩, fun ⟨h2, h1, hz⟩ ↦ ⟨hz, h1, h2⟩⟩
        have hZ_part : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = m2R * (1 - S.γ) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.γ)
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hZ_filt, card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm, hyZ⟩),
              card_erase_of_mem hxZ]
            have hsub2 : Z.card - 1 - 1 = Z.card - 2 := by omega
            rw [hsub2, nsmul_eq_mul]
        have hU_filt : U.filter (fun u ↦ u ∉ s(x, y)) = U :=
          filter_eq_self.mpr fun u hu hmem ↦ by
            have cp := (mem_filter.mp hu).2
            rw [Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> omega
        have hU_part : ∑ u ∈ U.filter (fun u ↦ u ∉ s(x, y)), (1 - δ_edge u s(x, y)) =
            (U.card : ℝ) - ∑ u ∈ U, S.α_u u := by
          rw [hU_filt]
          trans ∑ u ∈ U, (1 - νZeta u / (Z.card.choose 2 : ℝ))
          · refine Finset.sum_congr rfl fun u _ ↦ by rw [hδ_ZZ u x y hxZ hyZ]
          · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              ← Finset.sum_div, hνZ_sum, hchZ_eq]
            dsimp [τZeta, α_tot]
            have hm_ne : mR ≠ 0 := hmR_pos.ne'
            have hm1_ne : m1R ≠ 0 := hm1R_pos.ne'
            field_simp [hm_ne, hm1_ne]
        have hω'_ZZ : (edgeLoad ω' s(x, y) : ℝ) = (∑ u ∈ U, S.α_u u) + m2R * S.γ :=
          edgeLoad_twinTemplatePacking_ZZ G fUVZ S.α_u S.γ
            (fun u _ ↦ S.hα_nn u) S.hγ_nn cx cy hxy.ne
        have hnotEUU : s(x, y) ∉ E_UU := fun h ↦ (mem_filter.mp h).2 x hxZ (by simp)
        have hψ'0 : ψ' s(x, y) = 0 := by dsimp [ψ']; simp only [hnotEUU, ↓reduceIte]
        rw [hZ_part, hU_part, hψ'0, hω'_ZZ, hUc_eq, hm2_eq, hD_eq]
        ring
      · -- Case ZU: x ∈ Z, y ∈ U (swap to UZ)
        have hxZ : x ∈ Z := mem_filter.mpr ⟨mem_univ _, cx⟩
        have hy_pos : 0 < codeg G y := Nat.pos_of_ne_zero cy
        have hyU : y ∈ U := mem_filter.mpr ⟨mem_univ _, hy_pos⟩
        have hy_notZ : y ∉ Z := fun h ↦ cy (mem_filter.mp h).2
        have hZ_filt : Z.filter (fun z ↦ z ∉ s(x, y)) = Z.erase x := by
          ext z; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hz, hzx, _⟩ ↦ ⟨hzx, hz⟩,
                 fun ⟨hzx, hz⟩ ↦ ⟨hz, hzx, fun hzy ↦ hy_notZ (hzy ▸ hz)⟩⟩
        have hZ_part : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = m1R * (1 - S.α_u y) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.α_u y)
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hZ_filt, card_erase_of_mem hxZ, nsmul_eq_mul]
        have hU_filt : U.filter (fun u ↦ u ∉ s(x, y)) = U.erase y := by
          ext u; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hu, _, huy⟩ ↦ ⟨huy, hu⟩,
                 fun ⟨huy, hu⟩ ↦ ⟨hu, fun hux ↦ by have cp := (mem_filter.mp (hux ▸ hu)).2; omega, huy⟩⟩
        have hU_part : ∑ u ∈ U.filter (fun u ↦ u ∉ s(x, y)), (1 - δ_edge u s(x, y)) =
            ((U.card : ℝ) - 1) - ∑ w ∈ U, fUVZ s(y, w) := by
          rw [hU_filt]
          trans ∑ u ∈ U.erase y, (1 - ν u y / mR)
          · refine Finset.sum_congr rfl fun u _ ↦ by rw [Sym2.eq_swap, hδ_UZ u y x hyU hxZ]
          · rw [Finset.sum_sub_distrib, Finset.sum_const, card_erase_of_mem hyU, nsmul_eq_mul,
              mul_one, Nat.cast_sub (Finset.card_pos.mpr ⟨y, hyU⟩), Nat.cast_one,
              ← Finset.sum_div]
            have her := Finset.add_sum_erase U (fun u ↦ ν u y) hyU
            rw [hν_diag y, zero_add, hν_col y hyU] at her
            rw [her]
            dsimp only [τX, fUVZ]
            have hsym : ∑ u ∈ U, S.β_e s(u, y) = ∑ w ∈ U, S.β_e s(y, w) :=
              Finset.sum_congr rfl fun w _ ↦ by rw [Sym2.eq_swap]
            rw [hsym, ← Finset.mul_sum]
            have hm_ne : mR ≠ 0 := hmR_pos.ne'
            field_simp [hm_ne]
        have hω'_UZ : (edgeLoad ω' s(y, x) : ℝ) = (∑ w ∈ U, fUVZ s(y, w)) + m1R * S.α_u y :=
          edgeLoad_twinTemplatePacking_UZ G fUVZ S.α_u S.γ hfUVZ_nn
            (fun a b hne ↦ mem_edgeFinset.mp (S.hβ_supp s(a, b) (right_ne_zero_of_mul hne)).1)
            hy_pos cx (S.hα_nn y)
        have hnotEUU : s(x, y) ∉ E_UU := fun h ↦ (mem_filter.mp h).2 x hxZ (by simp)
        have hψ'0 : ψ' s(x, y) = 0 := by dsimp [ψ']; simp only [hnotEUU, ↓reduceIte]
        rw [hZ_part, hU_part, hψ'0, Sym2.eq_swap (a := x) (b := y), hω'_UZ, hUc_eq, hm1_eq, hD_eq]
        ring
      · -- Case UZ: x ∈ U, y ∈ Z
        have hyZ : y ∈ Z := mem_filter.mpr ⟨mem_univ _, cy⟩
        have hx_pos : 0 < codeg G x := Nat.pos_of_ne_zero cx
        have hxU : x ∈ U := mem_filter.mpr ⟨mem_univ _, hx_pos⟩
        have hx_notZ : x ∉ Z := fun h ↦ cx (mem_filter.mp h).2
        have hZ_filt : Z.filter (fun z ↦ z ∉ s(x, y)) = Z.erase y := by
          ext z; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hz, _, hzy⟩ ↦ ⟨hzy, hz⟩,
                 fun ⟨hzy, hz⟩ ↦ ⟨hz, fun hzx ↦ hx_notZ (hzx ▸ hz), hzy⟩⟩
        have hZ_part : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = m1R * (1 - S.α_u x) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.α_u x)
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hZ_filt, card_erase_of_mem hyZ, nsmul_eq_mul]
        have hU_filt : U.filter (fun u ↦ u ∉ s(x, y)) = U.erase x := by
          ext u; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hu, hux, _⟩ ↦ ⟨hux, hu⟩,
                 fun ⟨hux, hu⟩ ↦ ⟨hu, hux, fun huy ↦ by have cp := (mem_filter.mp (huy ▸ hu)).2; omega⟩⟩
        have hU_part : ∑ u ∈ U.filter (fun u ↦ u ∉ s(x, y)), (1 - δ_edge u s(x, y)) =
            ((U.card : ℝ) - 1) - ∑ w ∈ U, fUVZ s(x, w) := by
          rw [hU_filt]
          trans ∑ u ∈ U.erase x, (1 - ν u x / mR)
          · refine Finset.sum_congr rfl fun u _ ↦ by rw [hδ_UZ u x y hxU hyZ]
          · rw [Finset.sum_sub_distrib, Finset.sum_const, card_erase_of_mem hxU, nsmul_eq_mul,
              mul_one, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hxU⟩), Nat.cast_one,
              ← Finset.sum_div]
            have her := Finset.add_sum_erase U (fun u ↦ ν u x) hxU
            rw [hν_diag x, zero_add, hν_col x hxU] at her
            rw [her]
            dsimp only [τX, fUVZ]
            have hsym : ∑ u ∈ U, S.β_e s(u, x) = ∑ w ∈ U, S.β_e s(x, w) :=
              Finset.sum_congr rfl fun w _ ↦ by rw [Sym2.eq_swap]
            rw [hsym, ← Finset.mul_sum]
            have hm_ne : mR ≠ 0 := hmR_pos.ne'
            field_simp [hm_ne]
        have hω'_UZ : (edgeLoad ω' s(x, y) : ℝ) = (∑ w ∈ U, fUVZ s(x, w)) + m1R * S.α_u x :=
          edgeLoad_twinTemplatePacking_UZ G fUVZ S.α_u S.γ hfUVZ_nn
            (fun a b hne ↦ mem_edgeFinset.mp (S.hβ_supp s(a, b) (right_ne_zero_of_mul hne)).1)
            hx_pos cy (S.hα_nn x)
        have hnotEUU : s(x, y) ∉ E_UU := fun h ↦ (mem_filter.mp h).2 y hyZ (by simp)
        have hψ'0 : ψ' s(x, y) = 0 := by dsimp [ψ']; simp only [hnotEUU, ↓reduceIte]
        rw [hZ_part, hU_part, hψ'0, hω'_UZ, hUc_eq, hm1_eq, hD_eq]
        ring
      · -- Case UU: x, y ∈ U
        have hx_pos : 0 < codeg G x := Nat.pos_of_ne_zero cx
        have hy_pos : 0 < codeg G y := Nat.pos_of_ne_zero cy
        have hxU : x ∈ U := mem_filter.mpr ⟨mem_univ _, hx_pos⟩
        have hyU : y ∈ U := mem_filter.mpr ⟨mem_univ _, hy_pos⟩
        have hx_notZ : x ∉ Z := fun h ↦ cx (mem_filter.mp h).2
        have hy_notZ : y ∉ Z := fun h ↦ cy (mem_filter.mp h).2
        have hZ_filt : Z.filter (fun z ↦ z ∉ s(x, y)) = Z :=
          filter_eq_self.mpr fun z hz hmem ↦ by
            rw [Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> [exact hx_notZ hz; exact hy_notZ hz]
        have hZ_part : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = mR * (1 - S.β_e s(x, y)) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.β_e s(x, y))
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hZ_filt, nsmul_eq_mul]
        have hU_filt : U.filter (fun u ↦ u ∉ s(x, y)) = (U.erase x).erase y := by
          ext u; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hu, h1, h2⟩ ↦ ⟨h2, h1, hu⟩, fun ⟨h2, h1, hu⟩ ↦ ⟨hu, h1, h2⟩⟩
        have hU_card2 : 2 ≤ U.card := by
          have : ({x, y} : Finset (Fin n)) ⊆ U := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hc := Finset.card_le_card this
          rwa [card_pair hxy.ne] at hc
        have hU_part : ∑ u ∈ U.filter (fun u ↦ u ∉ s(x, y)), (1 - δ_edge u s(x, y)) =
            (U.card : ℝ) - 2 := by
          rw [hU_filt]
          trans ∑ _u ∈ (U.erase x).erase y, (1 : ℝ)
          · refine Finset.sum_congr rfl fun u _ ↦ by rw [hδ_UU u x y hxU hyU, sub_zero]
          · rw [Finset.sum_const, card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm, hyU⟩),
              card_erase_of_mem hxU, nsmul_eq_mul, mul_one]
            have hsub2 : U.card - 1 - 1 = U.card - 2 := by omega
            rw [hsub2, Nat.cast_sub hU_card2]; norm_num
        have hω'_UU : (edgeLoad ω' s(x, y) : ℝ) = mR * fUVZ s(x, y) :=
          edgeLoad_twinTemplatePacking_UU G fUVZ S.α_u S.γ hx_pos hy_pos hxy (hfUVZ_nn _)
        have hinEUU : s(x, y) ∈ E_UU := mem_filter.mpr ⟨heG, fun z hz hmem ↦ by
          rw [Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> [exact hx_notZ hz; exact hy_notZ hz]⟩
        have hω'_plus_ψ' : mR * fUVZ s(x, y) + ψ' s(x, y) = mR * S.β_e s(x, y) := by
          dsimp only [ψ', fUVZ, c_scale]
          simp only [hinEUU, ↓reduceIte]
          split_ifs with hb0
          · have hβ0 : S.β_e s(x, y) = 0 := by
              have hle : S.β_e s(x, y) ≤ β_tot :=
                Finset.single_le_sum (f := S.β_e) (fun _ _ ↦ S.hβ_nn _) hinEUU
              linarith [S.hβ_nn s(x, y)]
            rw [hβ0]; ring
          · have hmb_ne : mR * β_tot ≠ 0 := mul_ne_zero hmR_pos.ne' hb0
            field_simp [hmb_ne, hb0]; ring
        rw [hZ_part, hU_part, hω'_UU]
        linarith [hω'_plus_ψ', hUc_eq, hD_eq]
  -- Step 4: Assemble IsBoundedUncoveredPacking G (1 / 2) a via isBoundedUncoveredPacking_of_scaled_sum!
  have hW_supp : ∀ T, W T ≠ 0 → G.IsNClique 3 T := by
    intro T hne
    dsimp [W] at hne
    by_cases hω'0 : ω' T = 0
    · rw [hω'0, add_zero] at hne
      by_cases hz_ne : ∑ z ∈ Z, S.ω_z z T = 0
      · rw [hz_ne, zero_add] at hne
        obtain ⟨u, _, hune⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact (hω_u_supp u T hune).1
      · obtain ⟨z, hz, hzne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz_ne
        exact (S.hω_supp z hz T hzne).1
    · exact twinTemplatePacking_support G fUVZ S.α_u S.γ hω'0
  refine ⟨fun T ↦ Real.toNNReal (1 / D) * W T,
    isBoundedUncoveredPacking_of_scaled_sum G hD_pos W hW_supp ?_ ?_ ?_⟩
  · -- Heavy-triangle verification (W T ≤ (n - 2) * (1 / 2)), including the formal repair of n-four.tex L675!
    intro T
    by_cases hW0 : W T = 0
    · rw [hW0, NNReal.coe_zero]; positivity
    have hclT := hW_supp T hW0
    dsimp only [W]
    rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_sum]
    have hTZ_sub : T ∩ Z ⊆ Z := inter_subset_right
    have hTZ_le3 : (T ∩ Z).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [hclT.card_eq])
    have hZ_act : ∑ z ∈ Z, (S.ω_z z T : ℝ) = ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) := by
      symm
      refine Finset.sum_subset sdiff_subset fun z hz hnot ↦ ?_
      rw [mem_sdiff, mem_inter] at hnot
      have hzT : z ∈ T := Classical.not_not.mp fun h ↦ hnot ⟨hz, fun ⟨h1, _⟩ ↦ h h1⟩
      by_contra hne
      exact (S.hω_supp z hz T (NNReal.coe_ne_zero.mp hne)).2 hzT
    have hZ_half : ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ ((Z.card - (T ∩ Z).card : ℕ) : ℝ) * (1 / 2) := by
      calc
        ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ ∑ _z ∈ Z \ (T ∩ Z), (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun z hz ↦ S.hω_heavy z (mem_sdiff.mp hz).1 T
        _ = ((Z.card - (T ∩ Z).card : ℕ) : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, card_sdiff_of_subset hTZ_sub, nsmul_eq_mul]
    let U_out := (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ T)
    have hU_act : ∑ u ∈ (Finset.univ : Finset {u // u ∈ U}), (ω_u u T : ℝ) =
        ∑ u ∈ U_out, (ω_u u T : ℝ) := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun u _ hnot ↦ ?_
      simp only [U_out, mem_filter, mem_univ, true_and] at hnot
      have huT : u.1 ∈ T := Classical.not_not.mp hnot
      by_contra hne
      exact (hω_u_supp u T (NNReal.coe_ne_zero.mp hne)).2 huT
    have hTU_eq_diff : T ∩ U = T \ Z := by
      ext x; simp only [mem_inter, mem_sdiff, U, Z, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hx, hp⟩ ↦ ⟨hx, by omega⟩, fun ⟨hx, hnz⟩ ↦ ⟨hx, Nat.pos_of_ne_zero hnz⟩⟩
    have hTU_card_add : (T \ Z).card + (T ∩ Z).card = 3 := by
      have := Finset.card_sdiff_add_card_inter T Z
      rwa [hclT.card_eq] at this
    have hU_out_card : U_out.card = U.card - (T \ Z).card := by
      have hbij : U_out.card = (U \ (T ∩ U)).card := by
        have hEqf : U \ (T ∩ U) = U.filter (fun u ↦ u ∉ T) := by
          ext u; simp [mem_sdiff]
        rw [hEqf]
        refine Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, (mem_filter.mp hu).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩, rfl⟩)
      rw [hbij, card_sdiff_of_subset inter_subset_right, hTU_eq_diff]
    have hU_half : ∑ u ∈ U_out, (ω_u u T : ℝ) ≤ ((U.card - (T \ Z).card : ℕ) : ℝ) * (1 / 2) := by
      calc
        ∑ u ∈ U_out, (ω_u u T : ℝ) ≤ ∑ _u ∈ U_out, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ hω_u_heavy u T
        _ = ((U.card - (T \ Z).card : ℕ) : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, hU_out_card, nsmul_eq_mul]
    change (∑ z ∈ Z, (S.ω_z z T : ℝ)) +
        (∑ u ∈ (Finset.univ : Finset {u // u ∈ U}), (ω_u u T : ℝ)) + (ω' T : ℝ) ≤ D * (1 / 2)
    rw [hZ_act, hU_act]
    have hTU_sub_U : T \ Z ⊆ U := by rw [← hTU_eq_diff]; exact inter_subset_right
    have hTU_le_U : (T \ Z).card ≤ U.card := Finset.card_le_card hTU_sub_U
    have hTZ_le_Z : (T ∩ Z).card ≤ Z.card := Finset.card_le_card hTZ_sub
    rcases (show (T ∩ Z).card = 0 ∨ (T ∩ Z).card = 1 ∨ (T ∩ Z).card = 2 ∨ (T ∩ Z).card = 3 by omega) with
      hc0 | hc1 | hc2 | hc3
    · have h0 : ω' T = 0 := twinTemplatePacking_eq_zero_of_disjoint_Z G fUVZ S.α_u S.γ hc0
      rw [h0, NNReal.coe_zero, add_zero]
      have htot_sub : ((Z.card - (T ∩ Z).card : ℕ) : ℝ) + ((U.card - (T \ Z).card : ℕ) : ℝ) =
          (n : ℝ) - 3 := by
        have hnat : (Z.card - (T ∩ Z).card) + (U.card - (T \ Z).card) = n - 3 := by omega
        have : (((Z.card - (T ∩ Z).card) + (U.card - (T \ Z).card) : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) := by
          rw [hnat]
        rw [Nat.cast_add] at this
        rw [this, Nat.cast_sub (by omega)]; norm_num
      linarith
    · -- Repaired Case |(T ∩ Z)| = 1 (`T = {u, v, z₀}`):
      obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hc1
      have hz₀_mem : z₀ ∈ T ∩ Z := by rw [hz₀_eq]; simp
      have hTU2 : (T \ Z).card = 2 := by omega
      obtain ⟨u, v, huv_ne, hTU_eq⟩ := Finset.card_eq_two.mp hTU2
      have hu_in : u ∈ T \ Z := by rw [hTU_eq]; simp
      have hv_in : v ∈ T \ Z := by rw [hTU_eq]; simp
      have hu_pos : 0 < codeg G u := (mem_filter.mp (hTU_sub_U hu_in)).2
      have hv_pos : 0 < codeg G v := (mem_filter.mp (hTU_sub_U hv_in)).2
      have huv_adj : G.Adj u v := hclT.isClique (mem_sdiff.mp hu_in).1 (mem_sdiff.mp hv_in).1 huv_ne
      have hT_eq : T = {u, v, z₀} := by
        ext x
        have : x ∈ T ↔ x ∈ T \ Z ∨ x ∈ T ∩ Z := by
          simp only [mem_sdiff, mem_inter]
          exact ⟨fun h ↦ if hZ : x ∈ Z then Or.inr ⟨h, hZ⟩ else Or.inl ⟨h, hZ⟩,
                 fun h ↦ h.elim And.left And.left⟩
        rw [this, hTU_eq, hz₀_eq]; simp [or_assoc]
      have hω'_val : (ω' T : ℝ) = fUVZ s(u, v) := by
        rw [hT_eq]
        exact twinTemplatePacking_UVZ G fUVZ S.α_u S.γ hu_pos hv_pos
          (mem_filter.mp (mem_inter.mp hz₀_mem).2).2 huv_adj (hfUVZ_nn _)
      have hω'_le_β : (ω' T : ℝ) ≤ S.β_e s(u, v) := by
        rw [hω'_val]; dsimp [fUVZ]
        calc
          c_scale * S.β_e s(u, v) ≤ 1 * S.β_e s(u, v) :=
            mul_le_mul_of_nonneg_right hc_scale_01.2 (S.hβ_nn _)
          _ = S.β_e s(u, v) := one_mul _
      have hZ_part_le : (∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ)) + (ω' T : ℝ) ≤ mR * (1 / 2) := by
        by_cases hβ_half : S.β_e s(u, v) ≤ 1 / 2
        · rw [hc1] at hZ_half
          have : ((Z.card - 1 : ℕ) : ℝ) = mR - 1 := hm1_eq
          rw [this] at hZ_half
          linarith
        · push Not at hβ_half
          have he_inT : s(u, v) ∈ triangleEdges T :=
            mem_triangleEdges_iff.mpr ⟨huv_ne, (mem_sdiff.mp hu_in).1, (mem_sdiff.mp hv_in).1⟩
          have hle_1sub : ∀ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ 1 - S.β_e s(u, v) := by
            intro z hz
            have hzZ : z ∈ Z := (mem_sdiff.mp hz).1
            have huz : u ≠ z := fun h ↦ (mem_sdiff.mp hu_in).2 (h ▸ hzZ)
            have hvz : v ≠ z := fun h ↦ (mem_sdiff.mp hv_in).2 (h ▸ hzZ)
            have hle_load : (S.ω_z z T : ℝ) ≤ (edgeLoad (S.ω_z z) s(u, v) : ℝ) := by
              unfold edgeLoad; rw [NNReal.coe_sum]
              exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _)
                (mem_filter.mpr ⟨mem_univ _, he_inT⟩)
            have hp := S.hpart z hzZ u v huv_adj huz hvz
            have hψ0 := S.hψ_nn z s(u, v)
            split_ifs at hp <;> first | omega | linarith
          have hsum_1sub : ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ (mR - 1) * (1 - S.β_e s(u, v)) := by
            calc
              ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ ∑ _z ∈ Z \ (T ∩ Z), (1 - S.β_e s(u, v)) :=
                Finset.sum_le_sum hle_1sub
              _ = (mR - 1) * (1 - S.β_e s(u, v)) := by
                rw [Finset.sum_const, card_sdiff_of_subset hTZ_sub, hc1, nsmul_eq_mul, ← hm1_eq]
          have hmR_ge4 : (4 : ℝ) ≤ mR := Nat.cast_le.mpr hZ4
          nlinarith
      rw [hTU2] at hU_half
      have hU_sub2 : ((U.card - 2 : ℕ) : ℝ) = (n : ℝ) - mR - 2 := by
        have : U.card - 2 + Z.card + 2 = n := by omega
        have hR : ((U.card - 2 : ℕ) : ℝ) + mR + 2 = (n : ℝ) := by dsimp only [mR]; exact_mod_cast this
        linarith
      rw [hU_sub2] at hU_half
      linarith
    · -- Case |(T ∩ Z)| = 2 (`T = {u, z₁, z₂}`, `ω' T = S.α_u u ≤ 1 / 2`)
      have hTU1 : (T \ Z).card = 1 := by omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hTU1
      have hu_in : u ∈ T \ Z := by rw [hu_eq]; simp
      have huU : u ∈ U := hTU_sub_U hu_in
      obtain ⟨z₁, z₂, hz12, hTZ_eq⟩ := Finset.card_eq_two.mp hc2
      have hz1_in : z₁ ∈ T ∩ Z := by rw [hTZ_eq]; simp
      have hz2_in : z₂ ∈ T ∩ Z := by rw [hTZ_eq]; simp
      have hT_eq : T = {u, z₁, z₂} := by
        ext x
        have : x ∈ T ↔ x ∈ T \ Z ∨ x ∈ T ∩ Z := by
          simp only [mem_sdiff, mem_inter]
          exact ⟨fun h ↦ if hZ : x ∈ Z then Or.inr ⟨h, hZ⟩ else Or.inl ⟨h, hZ⟩,
                 fun h ↦ h.elim And.left And.left⟩
        rw [this, hu_eq, hTZ_eq]; simp
      have hω'_le : (ω' T : ℝ) ≤ 1 / 2 := by
        rw [hT_eq, twinTemplatePacking_UZZ G fUVZ S.α_u S.γ (mem_filter.mp huU).2
          (mem_filter.mp (mem_inter.mp hz1_in).2).2 (mem_filter.mp (mem_inter.mp hz2_in).2).2
          hz12 (S.hα_nn u)]
        exact hα_half u huU
      have htot_sub : ((Z.card - (T ∩ Z).card : ℕ) : ℝ) + ((U.card - (T \ Z).card : ℕ) : ℝ) =
          (n : ℝ) - 3 := by
        have hnat : (Z.card - (T ∩ Z).card) + (U.card - (T \ Z).card) = n - 3 := by omega
        have : (((Z.card - (T ∩ Z).card) + (U.card - (T \ Z).card) : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) := by
          rw [hnat]
        rw [Nat.cast_add] at this
        rw [this, Nat.cast_sub (by omega)]; norm_num
      linarith
    · -- Case |(T ∩ Z)| = 3 (`T = {z₁, z₂, z₃}`, `ω' T = S.γ ≤ 1 / 2`)
      obtain ⟨z₁, z₂, z₃, h12, h13, h23, hTZ_eq⟩ := Finset.card_eq_three.mp hc3
      have hT_eq : T = {z₁, z₂, z₃} := by
        rw [← hTZ_eq]
        exact (Finset.eq_of_subset_of_card_le inter_subset_left (by rw [hclT.card_eq, hc3])).symm
      have hz1Z : z₁ ∈ Z := (mem_inter.mp (by rw [hTZ_eq]; simp)).2
      have hz2Z : z₂ ∈ Z := (mem_inter.mp (by rw [hTZ_eq]; simp)).2
      have hz3Z : z₃ ∈ Z := (mem_inter.mp (by rw [hTZ_eq]; simp)).2
      have hω'_le : (ω' T : ℝ) ≤ 1 / 2 := by
        rw [hT_eq, twinTemplatePacking_ZZZ G fUVZ S.α_u S.γ (mem_filter.mp hz1Z).2
          (mem_filter.mp hz2Z).2 (mem_filter.mp hz3Z).2 h12 h13 h23 S.hγ_nn]
        exact hγ_half
      have htot_sub : ((Z.card - (T ∩ Z).card : ℕ) : ℝ) + ((U.card - (T \ Z).card : ℕ) : ℝ) =
          (n : ℝ) - 3 := by
        have hnat : (Z.card - (T ∩ Z).card) + (U.card - (T \ Z).card) = n - 3 := by omega
        have : (((Z.card - (T ∩ Z).card) + (U.card - (T \ Z).card) : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) := by
          rw [hnat]
        rw [Nat.cast_add] at this
        rw [this, Nat.cast_sub (by omega)]; norm_num
      linarith
  · -- Edge-load bound: edgeLoad W e ≤ D!
    intro e
    by_cases heG : e ∈ G.edgeFinset
    · have heq := hEdge_eq e heG
      have h1 : 0 ≤ ∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e :=
        Finset.sum_nonneg fun z _ ↦ S.hψ_nn z e
      have h2 : 0 ≤ ∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), ψ_u u e :=
        Finset.sum_nonneg fun u _ ↦ hψ_u_nn u e
      have h3 := hψ'_nn e
      linarith
    · have h0 : edgeLoad W e = 0 :=
        edgeLoad_eq_zero_of_not_mem_edgeSet hW_supp (by rwa [mem_edgeFinset] at heG)
      rw [h0, NNReal.coe_zero]; exact hD_pos.le
  · -- Uncovered weight bound: ∑_{e ∈ E(G)} (D - edgeLoad W e) ≤ D * a!
    have hcongr : ∑ e ∈ G.edgeFinset, (D - (edgeLoad W e : ℝ)) =
        (∑ e ∈ G.edgeFinset, ∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e) +
        (∑ e ∈ G.edgeFinset, ∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), ψ_u u e) +
        (∑ e ∈ G.edgeFinset, ψ' e) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e heG ↦ by linarith [hEdge_eq e heG]
    rw [hcongr]
    have hswapZ : ∑ e ∈ G.edgeFinset, ∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e =
        ∑ z ∈ Z, ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e), S.ψ_z z e := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have hswapU : ∑ e ∈ G.edgeFinset,
          ∑ u ∈ (Finset.univ : Finset {u // u ∈ U}).filter (fun u ↦ u.1 ∉ e), ψ_u u e =
        ∑ u : {u // u ∈ U}, ∑ e ∈ G.edgeFinset.filter (fun e ↦ u.1 ∉ e), ψ_u u e := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have hZ_le : ∑ z ∈ Z, ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e), S.ψ_z z e ≤ mR * (a : ℝ) := by
      calc
        _ ≤ ∑ _z ∈ Z, (a : ℝ) := Finset.sum_le_sum fun z hz ↦ S.hψ_sum z hz
        _ = mR * (a : ℝ) := by simp [mR, nsmul_eq_mul]
    have hU_le : ∑ u : {u // u ∈ U}, ∑ e ∈ G.edgeFinset.filter (fun e ↦ u.1 ∉ e), ψ_u u e ≤
        (U.card : ℝ) * (a : ℝ) - ((∑ u ∈ U, σ u : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ u : {u // u ∈ U}, ((a - σ u.1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ hψ_u_sum u
        _ = ∑ u ∈ U, ((a - σ u : ℕ) : ℝ) :=
            Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun u hu ↦ ⟨⟨u, hu⟩, mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = (U.card : ℝ) * (a : ℝ) - ((∑ u ∈ U, σ u : ℕ) : ℝ) := by
            have hnat : (∑ u ∈ U, (a - σ u)) + ∑ u ∈ U, σ u = U.card * a := by
              rw [← Finset.sum_add_distrib]
              trans ∑ _u ∈ U, a
              · refine Finset.sum_congr rfl fun u hu ↦
                  Nat.sub_add_cancel ((hσ_le u hu).trans (min_le_left _ _))
              · simp [smul_eq_mul]
            have hR : ((∑ u ∈ U, (a - σ u) : ℕ) : ℝ) + ((∑ u ∈ U, σ u : ℕ) : ℝ) =
                (U.card : ℝ) * (a : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_sum] at hR
            linarith
    have hψ'_sum : ∑ e ∈ G.edgeFinset, ψ' e = ρ := by
      have hsub : E_UU ⊆ G.edgeFinset := filter_subset _ _
      have hEq : ∑ e ∈ G.edgeFinset, ψ' e = ∑ e ∈ E_UU, ψ' e := by
        symm
        refine Finset.sum_subset hsub fun e _ hnot ↦ by dsimp [ψ']; simp only [hnot, ↓reduceIte]
      rw [hEq]
      by_cases hb0 : β_tot = 0
      · rw [hρ_zero_of_β0 hb0]
        refine Finset.sum_eq_zero fun e he ↦ by dsimp only [ψ']; simp only [he, hb0, ↓reduceIte]
      · trans ∑ e ∈ E_UU, (ρ / β_tot) * S.β_e e
        · refine Finset.sum_congr rfl fun e he ↦ by dsimp only [ψ']; simp only [he, hb0, ↓reduceIte]
        · rw [← Finset.mul_sum]; change (ρ / β_tot) * β_tot = ρ
          exact div_mul_cancel₀ ρ hb0
    rw [hswapZ, hswapU, hψ'_sum]
    have hUc_eq : (U.card : ℝ) + mR = (n : ℝ) := by dsimp only [mR]; exact_mod_cast hUZ_card
    have hbud : ((2 * a : ℕ) : ℝ) + ρ ≤ ((∑ u ∈ U, σ u : ℕ) : ℝ) := hσ_budget
    rw [Nat.cast_mul, Nat.cast_two] at hbud
    have hD_mul : mR * (a : ℝ) + (U.card : ℝ) * (a : ℝ) - 2 * (a : ℝ) = D * (a : ℝ) := by
      linear_combination (a : ℝ) * (hUc_eq - hD_eq)
    linarith [hZ_le, hU_le, hbud, hD_mul]

end TwinMatchingApproach

end Erdos76
