module

public import Erdos76.NFour3b_MatchingApproach

/-!
# Companion Paper Formalization (`arXiv:2008.05313` §§2–4): Main Inductive Theorem Assembly

Completes the human inductive proof of `thm_n_four_a_of_base`, `thm_n_four_of_base`, and
`cor_n_four_frac_of_base` from the 22 Case-1/Case-2 compressed base-case families
(`CompressedBaseSpec`, $7 \le n \le 13$):
1. `exists_nat_budget_between'`: deterministic integer budget allocation (`lo u ≤ σ u ≤ hi u`,
   `∑ u ∈ U, σ u = K`).
2. `thm_n_four_a_case3`: Case 3 ($n \ge 14$, $a < 4$, $m = |Z| \ge 4$, `n-four.tex` §4.3).
3. `thm_n_four_a_case4`: Case 4 ($n \ge 14$, $a = 4$, $m = |Z| \ge 4$, `n-four.tex` §4.4,
   including the repaired $\rho = 6$ budget `lo u = codeg G u - (n - 10)`).
4. `CompressedBaseSpec` & `thm_n_four_a_of_base` / `thm_n_four_of_base` / `cor_n_four_frac_of_base`:
   full strong induction across $n = 7 \dots 13$ and $n \ge 14$.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section NFourMainAssembly

/-- Deterministic integer budget allocator on a finite set `U`:
whenever `lo u ≤ hi u` on `U` and `∑ u ∈ U, lo u ≤ K ≤ ∑ u ∈ U, hi u`, there exists `σ : α → ℕ`
with `lo u ≤ σ u ≤ hi u` on `U` and `∑ u ∈ U, σ u = K`. -/
lemma exists_nat_budget_between' {α : Type*} [DecidableEq α] (U : Finset α)
    (lo hi : α → ℕ) (K : ℕ)
    (hlo_hi : ∀ u ∈ U, lo u ≤ hi u)
    (hlo_sum : ∑ u ∈ U, lo u ≤ K)
    (hhi_sum : K ≤ ∑ u ∈ U, hi u) :
    ∃ σ : α → ℕ, (∀ u ∈ U, lo u ≤ σ u ∧ σ u ≤ hi u) ∧ ∑ u ∈ U, σ u = K := by
  induction U using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨fun _ ↦ 0, fun _ h ↦ (notMem_empty _ h).elim, ?_⟩
    simp at hlo_sum hhi_sum ⊢
    omega
  | @insert u₀ U' hu₀ ih =>
    rw [Finset.sum_insert hu₀] at hlo_sum hhi_sum
    have hlo_hi₀ : lo u₀ ≤ hi u₀ := hlo_hi u₀ (mem_insert_self u₀ U')
    have hlo_hi' : ∀ u ∈ U', lo u ≤ hi u := fun u hu ↦ hlo_hi u (mem_insert_of_mem hu)
    have hsum_le' : ∑ u ∈ U', lo u ≤ ∑ u ∈ U', hi u := Finset.sum_le_sum hlo_hi'
    let v₀ : ℕ := min (hi u₀) (K - ∑ u ∈ U', lo u)
    let K' : ℕ := K - v₀
    have hv₀_bounds : lo u₀ ≤ v₀ ∧ v₀ ≤ hi u₀ := ⟨by dsimp [v₀]; omega, min_le_left _ _⟩
    have hK'_lo : ∑ u ∈ U', lo u ≤ K' := by dsimp [K', v₀]; omega
    have hK'_hi : K' ≤ ∑ u ∈ U', hi u := by dsimp [K', v₀]; omega
    obtain ⟨σ', hσ'_bounds, hσ'_sum⟩ := ih K' hlo_hi' hK'_lo hK'_hi
    refine ⟨fun u ↦ if u = u₀ then v₀ else σ' u, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · simp [hv₀_bounds]
      · have hne : u ≠ u₀ := fun h ↦ hu₀ (h ▸ hu')
        simp [hne, hσ'_bounds u hu']
    · rw [Finset.sum_insert hu₀]
      simp only [↓reduceIte]
      have hcongr : ∑ u ∈ U', (if u = u₀ then v₀ else σ' u) = ∑ u ∈ U', σ' u :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hne : u ≠ u₀ := fun h ↦ hu₀ (h ▸ hu)
          simp [hne]
      rw [hcongr, hσ'_sum]
      dsimp [K', v₀]
      omega

/-- Exact identity for `∑ u ∈ U, (codeg G u - 1 - σ u)` when `numMissingEdges G = n - 4 + a`
and `σ u ≤ codeg G u - 1` on `U = {u | 0 < codeg G u}`. -/
lemma sum_codeg_sub_one_sub_sigma {n a : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (σ : Fin n → ℕ)
    (hσ : ∀ u ∈ (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w),
      σ u ≤ codeg G u - 1) :
    let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
    let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
    (∑ u ∈ U, (codeg G u - 1 - σ u)) + (8 + ∑ u ∈ U, σ u) = n + Z.card + 2 * a := by
  intro Z U
  have hUZ : U.card + Z.card = n := by
    have h := Finset.card_filter_add_card_filter_not (fun w : Fin n ↦ 0 < codeg G w) (s := Finset.univ)
    have hZeq : (Finset.univ : Finset (Fin n)).filter (fun w ↦ ¬ 0 < codeg G w) = Z := by
      ext w; simp [Z]
    rw [hZeq, card_univ, Fintype.card_fin] at h
    exact h
  have hsum_codeg : ∑ u ∈ U, codeg G u = 2 * (n - 4 + a) := by
    rw [← hmiss, ← sum_codeg_eq_two_mul_numMissingEdges G]
    refine Finset.sum_subset (subset_univ _) fun u _ hnot ↦ ?_
    simp only [U, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hnot
    exact hnot
  have hadd : (∑ u ∈ U, (codeg G u - 1 - σ u)) + U.card + ∑ u ∈ U, σ u = ∑ u ∈ U, codeg G u := by
    have hU1 : U.card = ∑ _u ∈ U, 1 := by simp
    rw [hU1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hpos : 1 ≤ codeg G u := (mem_filter.mp hu).2
    have hle : σ u ≤ codeg G u - 1 := hσ u hu
    omega
  omega

/-- **Case 3 (`n-four.tex` §4.3, L530–L736)**:
For $n \ge 14$, $a < 4$, $\mathrm{missing}(G) = n - 4 + a$, $\forall u,\; 3 \operatorname{codeg}(u) \le n + a$,
and $m = |Z| \ge 4$, combines `exists_twinSymmetricState_case3` with `twinSymmetric_approach_matching`
($\rho = 0$ for $m \le n - 8$) and `twinSymmetric_approach_large_Z` ($m \ge n - 7$). -/
theorem thm_n_four_a_case3 {n a : ℕ} (hn : 14 ≤ n) (ha3 : a < 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (hmax : ∀ u : Fin n, 3 * codeg G u ≤ n + a)
    (ih1 : ∀ a' ≤ 4, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 1) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card) :
    ∃ ω : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) ω := by
  classical
  let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
  let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
  let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
  have hZ4 : 4 ≤ Z.card := hm4
  obtain ⟨S, hbud1⟩ := exists_twinSymmetricState_case3 hn ha3 G hmiss ih1 hm4
  have hα_nn : 0 ≤ ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun u _ ↦ S.hα_nn u)
  have hβ_nn : 0 ≤ ∑ e ∈ E_UU, S.β_e e := Finset.sum_nonneg fun e _ ↦ S.hβ_nn e
  have hch_ge3 : (3 : ℝ) ≤ ((Z.card - 1).choose 2 : ℝ) := by
    have hnat : 3 ≤ (Z.card - 1).choose 2 := by
      have : (3 : ℕ).choose 2 ≤ (Z.card - 1).choose 2 :=
        Nat.choose_le_choose 2 (by omega)
      simpa using this
    exact_mod_cast hnat
  have hγ_nn_term : 0 ≤ ((Z.card - 1).choose 2 : ℝ) * S.γ :=
    mul_nonneg (by positivity) S.hγ_nn
  have hγ_half : S.γ ≤ 1 / 2 := by nlinarith [S.hγ_nn]
  have hα_half : ∀ u ∈ U, S.α_u u ≤ 1 / 2 := by
    intro u hu
    have hle_sum : S.α_u u ≤ ∑ w ∈ U, S.α_u w :=
      Finset.single_le_sum (fun w _ ↦ S.hα_nn w) hu
    have hm1_ge3 : (3 : ℝ) ≤ ((Z.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ Z.card - 1 by omega)
    have hmul : 3 * S.α_u u ≤ ((Z.card - 1 : ℕ) : ℝ) * (∑ w ∈ U, S.α_u w) := by
      calc
        3 * S.α_u u ≤ ((Z.card - 1 : ℕ) : ℝ) * S.α_u u :=
          mul_le_mul_of_nonneg_right hm1_ge3 (S.hα_nn u)
        _ ≤ ((Z.card - 1 : ℕ) : ℝ) * (∑ w ∈ U, S.α_u w) :=
          mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg _)
    linarith
  by_cases hm_large : n - 7 ≤ Z.card
  · -- Subcase 3B: m ≥ n - 7 (note n ≥ 14 => m ≥ 7 > 4) -> Large-Z Averaging!
    refine twinSymmetric_approach_large_Z hn G S hm4 ?_ hα_half (by linarith)
      (fun h4 ↦ by change Z.card = 4 at h4; omega)
    dsimp only
    have hnat : n - Z.card + 5 ≤ 2 * (Z.card - 1) := by omega
    have hR : ((n - Z.card : ℕ) : ℝ) + 5 ≤ 2 * ((Z.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  · -- Subcase 3A: m ≤ n - 8 -> Matching Approach with ρ = 0 and ∑ σ = 2 * a!
    have hm_le : Z.card ≤ n - 8 := by omega
    have hsum_r := (claim_case34_sum_r hn (by omega) G hmiss hmax hm4).1
    obtain ⟨σ, hσ_bounds, hσ_sum⟩ := exists_nat_budget_between' U
      (fun _ ↦ 0) (fun u ↦ min a (codeg G u - 1)) (2 * a)
      (fun _ _ ↦ Nat.zero_le _) (by simp) hsum_r
    have hσ_le : ∀ u ∈ U, σ u ≤ min a (codeg G u - 1) := fun u hu ↦ (hσ_bounds u hu).2
    have hY_sum_nat : ∑ u ∈ U, (codeg G u - 1 - σ u) = n + Z.card - 8 := by
      have hid := sum_codeg_sub_one_sub_sigma (by omega) G hmiss σ
        (fun u hu ↦ (hσ_le u hu).trans (min_le_right _ _))
      dsimp only at hid
      change (∑ u ∈ U, (codeg G u - 1 - σ u)) + (8 + ∑ u ∈ U, σ u) = n + Z.card + 2 * a at hid
      rw [hσ_sum] at hid
      omega
    have hY_sum_R : ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ) = ((n + Z.card - 8 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, hY_sum_nat]
    refine twinSymmetric_approach_matching hn (by omega) G hmiss
      (fun a' ha' ↦ ih1 a' (by omega)) S hm4 hγ_half hα_half (by linarith)
      0 σ le_rfl (by dsimp only; positivity) hσ_le
      (by dsimp only; rw [add_zero, hσ_sum]) ?_ ?_
    · -- Total Hall condition: 2 * m * β_tot + (m / 2) * α_tot ≤ 2 * m ≤ n + m - 8!
      dsimp only
      change (2 * (Z.card : ℝ) * (∑ e ∈ E_UU, S.β_e e) - 2 * 0) +
        ((Z.card : ℝ) / 2) * (((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u)) ≤
        ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)
      rw [hY_sum_R]
      have hαβ1 : ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u) + (∑ e ∈ E_UU, S.β_e e) ≤ 1 := by
        linarith
      have h2m_le : 2 * (Z.card : ℝ) ≤ ((n + Z.card - 8 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * Z.card ≤ n + Z.card - 8 by omega)
      have hm_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · -- Single-vertex Hall condition: m * c_scale * deg_β(v) ≤ m ≤ (n + m - 8) - (codeg v - 1 - σ v)!
      dsimp only
      intro v hv
      have hc_le1 : (if (∑ e ∈ E_UU, S.β_e e) = 0 then (0 : ℝ)
          else 1 - 0 / ((Z.card : ℝ) * (∑ e ∈ E_UU, S.β_e e))) ≤ 1 := by
        split_ifs <;> norm_num
      have hdeg_le1 : ∑ u ∈ U, S.β_e s(u, v) ≤ 1 := by
        have hsym : ∑ u ∈ U, S.β_e s(u, v) = ∑ u ∈ U, S.β_e s(v, u) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [Sym2.eq_swap]
        rw [hsym]; exact S.hβ_deg_le1 v hv
      have hdeg_nn : 0 ≤ ∑ u ∈ U, S.β_e s(u, v) := Finset.sum_nonneg fun _ _ ↦ S.hβ_nn _
      have hm_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
      have hLHS_le : (Z.card : ℝ) *
          (if (∑ e ∈ E_UU, S.β_e e) = 0 then (0 : ℝ)
           else 1 - 0 / ((Z.card : ℝ) * (∑ e ∈ E_UU, S.β_e e))) *
          (∑ u ∈ U, S.β_e s(u, v)) ≤ (Z.card : ℝ) := by
        calc
          _ ≤ (Z.card : ℝ) * 1 * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hc_le1 hm_nn) hdeg_le1 hdeg_nn
                (mul_nonneg hm_nn zero_le_one)
          _ = (Z.card : ℝ) := by ring
      have hv_max := hmax v
      have hRHS_nat : Z.card + (codeg G v - 1 - σ v) ≤ n + Z.card - 8 := by omega
      have hRHS_R : (Z.card : ℝ) + ((codeg G v - 1 - σ v : ℕ) : ℝ) ≤ ((n + Z.card - 8 : ℕ) : ℝ) := by
        exact_mod_cast hRHS_nat
      change _ ≤ (∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)) - ((codeg G v - 1 - σ v : ℕ) : ℝ)
      rw [hY_sum_R]
      linarith

/-- **Case 4 (`n-four.tex` §4.4, L737–L941, with Repaired $\rho = 6$ Budget)**:
For $n \ge 14$, $a = 4$, $\mathrm{missing}(G) = n$, $\forall u,\; 3 \operatorname{codeg}(u) \le n + 4$,
and $m = |Z| \ge 4$, combines `exists_twinSymmetricState_case4` with `twinSymmetric_approach_large_Z`
($3 m + 3 \beta \ge n + 4$) and `twinSymmetric_approach_matching` ($\rho \in \{0, 6, m \beta\}$). -/
theorem thm_n_four_a_case4 {n : ℕ} (hn : 14 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + 4)
    (hmax : ∀ u : Fin n, 3 * codeg G u ≤ n + 4)
    (ih1 : ∀ a' ≤ 4, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
      numMissingEdges H ≤ (n - 1) - 4 + a' →
      ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w)
    (hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card) :
    ∃ ω : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (4 : ℝ) ω := by
  classical
  let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
  let U := (Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)
  let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
  have hZ4 : 4 ≤ Z.card := hm4
  have hZ_le_n : Z.card ≤ n := (card_le_univ Z).trans (by simp)
  obtain ⟨S, hγ0, hα_half_all, _hβ_half_all, hαβ_le2⟩ :=
    exists_twinSymmetricState_case4 hn G hmiss ih1 hm4
  let α_tot : ℝ := ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u)
  let β_tot : ℝ := ∑ e ∈ E_UU, S.β_e e
  have hα_nn : 0 ≤ α_tot := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun u _ ↦ S.hα_nn u)
  have hβ_nn : 0 ≤ β_tot := Finset.sum_nonneg fun e _ ↦ S.hβ_nn e
  have hbud2 : α_tot + β_tot ≤ 2 := hαβ_le2
  have hγ_half : S.γ ≤ 1 / 2 := by rw [hγ0]; norm_num
  have hα_half : ∀ u ∈ U, S.α_u u ≤ 1 / 2 := fun u _ ↦ hα_half_all u
  -- Subcase 4B: 3 * m + 3 * β_tot ≥ n + 4 -> Large-Z Averaging!
  by_cases h4B : (n : ℝ) + 4 ≤ 3 * (Z.card : ℝ) + 3 * β_tot
  · refine twinSymmetric_approach_large_Z hn G S hm4 ?_ hα_half ?_ (fun _ ↦ hγ0)
    · dsimp only
      change 0 ≤ 2 * ((Z.card - 1 : ℕ) : ℝ) - ((n - Z.card : ℕ) : ℝ) - α_tot + 2 * β_tot
      rw [Nat.cast_sub (by omega : 1 ≤ Z.card), Nat.cast_sub hZ_le_n, Nat.cast_one]
      linarith
    · dsimp only
      change ((Z.card - 1).choose 2 : ℝ) * S.γ + β_tot ≤ 2
      rw [hγ0, mul_zero, zero_add]
      linarith
  · push Not at h4B
    -- Now 3 * m + 3 * β_tot < n + 4!
    by_cases h3m_small : 3 * Z.card ≤ n - 8
    · -- Subcase 4A.1: 3 * m ≤ n - 8 -> Matching Approach with ρ = 0 and ∑ σ = 8!
      have hsum_r := (claim_case34_sum_r hn le_rfl G hmiss hmax hm4).1
      obtain ⟨σ, hσ_bounds, hσ_sum⟩ := exists_nat_budget_between' U
        (fun _ ↦ 0) (fun u ↦ min 4 (codeg G u - 1)) 8
        (fun _ _ ↦ Nat.zero_le _) (by simp) hsum_r
      have hσ_le : ∀ u ∈ U, σ u ≤ min 4 (codeg G u - 1) := fun u hu ↦ (hσ_bounds u hu).2
      have hY_sum_nat : ∑ u ∈ U, (codeg G u - 1 - σ u) = n + Z.card - 8 := by
        have hid := sum_codeg_sub_one_sub_sigma (by omega) G hmiss σ
          (fun u hu ↦ (hσ_le u hu).trans (min_le_right _ _))
        dsimp only at hid
        change (∑ u ∈ U, (codeg G u - 1 - σ u)) + (8 + ∑ u ∈ U, σ u) = n + Z.card + 2 * 4 at hid
        rw [hσ_sum] at hid
        omega
      have hY_sum_R : ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ) = ((n + Z.card - 8 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hY_sum_nat]
      refine twinSymmetric_approach_matching hn le_rfl G hmiss
        (fun a' ha' ↦ ih1 a' ha') S hm4 hγ_half hα_half (by linarith)
        0 σ le_rfl (by dsimp only; positivity) hσ_le
        (by dsimp only; rw [add_zero, hσ_sum]) ?_ ?_
      · dsimp only
        change (2 * (Z.card : ℝ) * β_tot - 2 * 0) + ((Z.card : ℝ) / 2) * α_tot ≤
          ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)
        rw [hY_sum_R]
        have h4m_le : 4 * (Z.card : ℝ) ≤ ((n + Z.card - 8 : ℕ) : ℝ) := by
          exact_mod_cast (show 4 * Z.card ≤ n + Z.card - 8 by omega)
        have hm_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      · dsimp only
        intro v hv
        have hc_le1 : (if β_tot = 0 then (0 : ℝ) else 1 - 0 / ((Z.card : ℝ) * β_tot)) ≤ 1 := by
          split_ifs <;> norm_num
        have hdeg_le1 : ∑ u ∈ U, S.β_e s(u, v) ≤ 1 := by
          have hsym : ∑ u ∈ U, S.β_e s(u, v) = ∑ u ∈ U, S.β_e s(v, u) :=
            Finset.sum_congr rfl fun u _ ↦ by rw [Sym2.eq_swap]
          rw [hsym]; exact S.hβ_deg_le1 v hv
        have hdeg_nn : 0 ≤ ∑ u ∈ U, S.β_e s(u, v) := Finset.sum_nonneg fun _ _ ↦ S.hβ_nn _
        have hm_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
        have hLHS_le : (Z.card : ℝ) *
            (if β_tot = 0 then (0 : ℝ) else 1 - 0 / ((Z.card : ℝ) * β_tot)) *
            (∑ u ∈ U, S.β_e s(u, v)) ≤ (Z.card : ℝ) := by
          calc
            _ ≤ (Z.card : ℝ) * 1 * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hc_le1 hm_nn) hdeg_le1 hdeg_nn
                  (mul_nonneg hm_nn zero_le_one)
            _ = (Z.card : ℝ) := by ring
        have hv_max := hmax v
        have hRHS_nat : Z.card + (codeg G v - 1 - σ v) ≤ n + Z.card - 8 := by omega
        have hRHS_R : (Z.card : ℝ) + ((codeg G v - 1 - σ v : ℕ) : ℝ) ≤ ((n + Z.card - 8 : ℕ) : ℝ) := by
          exact_mod_cast hRHS_nat
        change (Z.card : ℝ) * (if β_tot = 0 then (0 : ℝ) else 1 - 0 / ((Z.card : ℝ) * β_tot)) *
            (∑ u ∈ U, S.β_e s(u, v)) ≤
          (∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)) - ((codeg G v - 1 - σ v : ℕ) : ℝ)
        rw [hY_sum_R]
        linarith
    · -- Now n - 7 ≤ 3 * Z.card, so ∑_{u ∈ U} min(4, codeg u - 1) ≥ 14!
      have h3m_ge : n - 7 ≤ 3 * Z.card := by omega
      have hsum_r14 : 14 ≤ ∑ u ∈ U, min 4 (codeg G u - 1) :=
        (claim_case34_sum_r hn le_rfl G hmiss hmax hm4).2 rfl h3m_ge
      by_cases hmb6 : 6 ≤ (Z.card : ℝ) * β_tot
      · -- Subcase 4A.2: ρ = 6 with our repaired lower bound lo u := codeg G u - (n - 10)!
        obtain ⟨hlo_le, hlo_sum⟩ := claim_case4_repaired_sigma_budget hn G hmiss hmax
        obtain ⟨σ, hσ_bounds, hσ_sum⟩ := exists_nat_budget_between' U
          (fun u ↦ codeg G u - (n - 10)) (fun u ↦ min 4 (codeg G u - 1)) 14
          hlo_le hlo_sum hsum_r14
        have hσ_le : ∀ u ∈ U, σ u ≤ min 4 (codeg G u - 1) := fun u hu ↦ (hσ_bounds u hu).2
        have hY_sum_nat : ∑ u ∈ U, (codeg G u - 1 - σ u) = n + Z.card - 14 := by
          have hid := sum_codeg_sub_one_sub_sigma (by omega) G hmiss σ
            (fun u hu ↦ (hσ_le u hu).trans (min_le_right _ _))
          dsimp only at hid
          change (∑ u ∈ U, (codeg G u - 1 - σ u)) + (8 + ∑ u ∈ U, σ u) = n + Z.card + 2 * 4 at hid
          rw [hσ_sum] at hid
          omega
        have hY_sum_R : ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ) = ((n + Z.card - 14 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, hY_sum_nat]
        refine twinSymmetric_approach_matching hn le_rfl G hmiss
          (fun a' ha' ↦ ih1 a' ha') S hm4 hγ_half hα_half (by linarith)
          6 σ (by norm_num) hmb6 hσ_le
          (by dsimp only; rw [hσ_sum]; norm_num) ?_ ?_
        · -- Total Hall condition for ρ = 6:
          -- 2 * m * β_tot - 12 + (m / 2) * α_tot ≤ m + (3 / 2) * m * β_tot - 12 ≤ n + m - 14
          -- since 3 * m * β_tot ≤ (n + 4 - 3 * β_tot) * β_tot = 2 * n - 4 - (2 - β_tot) * (n - 2 - 3 * β_tot) ≤ 2 * n - 4!
          dsimp only
          change (2 * (Z.card : ℝ) * β_tot - 2 * 6) + ((Z.card : ℝ) / 2) * α_tot ≤
            ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)
          rw [hY_sum_R, Nat.cast_sub (by omega : 14 ≤ n + Z.card), Nat.cast_add]
          have hn14 : (14 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have hm4R : (4 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_le.mpr hZ4
          have h3mb_le : 3 * (Z.card : ℝ) * β_tot ≤ ((n : ℝ) + 4 - 3 * β_tot) * β_tot := by
            have : 3 * (Z.card : ℝ) ≤ (n : ℝ) + 4 - 3 * β_tot := by linarith
            nlinarith
          have hquad_nn : 0 ≤ (2 - β_tot) * ((n : ℝ) - 2 - 3 * β_tot) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
        · -- Single-vertex Hall condition for ρ = 6:
          -- m * c_scale = m - 6 / β_tot ≤ m - 3 (since 0 < β_tot ≤ 2),
          -- and (n + m - 14) - (codeg v - 1 - σ v) ≥ (n + m - 14) - (n - 11) = m - 3!
          dsimp only
          intro v hv
          have hβ_pos : 0 < β_tot := by
            by_contra hle0
            have h0 : β_tot = 0 := le_antisymm (not_lt.mp hle0) hβ_nn
            rw [h0, mul_zero] at hmb6
            linarith
          have hm_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (by omega)
          have hmb_pos : 0 < (Z.card : ℝ) * β_tot := mul_pos hm_pos hβ_pos
          have hc_pos : 0 ≤ 1 - 6 / ((Z.card : ℝ) * β_tot) := by
            rw [sub_nonneg, div_le_one hmb_pos]; exact hmb6
          have hmc_le : (Z.card : ℝ) * (1 - 6 / ((Z.card : ℝ) * β_tot)) ≤ (Z.card : ℝ) - 3 := by
            have heq : (Z.card : ℝ) * (1 - 6 / ((Z.card : ℝ) * β_tot)) =
                (Z.card : ℝ) - 6 / β_tot := by
              field_simp [hm_pos.ne', hβ_pos.ne']
            have h3_le : (3 : ℝ) ≤ 6 / β_tot := by
              rw [le_div_iff₀ hβ_pos]; linarith
            linarith
          have hdeg_le1 : ∑ u ∈ U, S.β_e s(u, v) ≤ 1 := by
            have hsym : ∑ u ∈ U, S.β_e s(u, v) = ∑ u ∈ U, S.β_e s(v, u) :=
              Finset.sum_congr rfl fun u _ ↦ by rw [Sym2.eq_swap]
            rw [hsym]; exact S.hβ_deg_le1 v hv
          have hLHS_le : (Z.card : ℝ) *
              (if β_tot = 0 then (0 : ℝ) else 1 - 6 / ((Z.card : ℝ) * β_tot)) *
              (∑ u ∈ U, S.β_e s(u, v)) ≤ (Z.card : ℝ) - 3 := by
            simp only [hβ_pos.ne', ↓reduceIte]
            calc
              (Z.card : ℝ) * (1 - 6 / ((Z.card : ℝ) * β_tot)) * (∑ u ∈ U, S.β_e s(u, v))
                ≤ (Z.card : ℝ) * (1 - 6 / ((Z.card : ℝ) * β_tot)) * 1 :=
                  mul_le_mul_of_nonneg_left hdeg_le1 (mul_nonneg hm_pos.le hc_pos)
              _ ≤ (Z.card : ℝ) - 3 := by linarith
          have hv_lo : codeg G v - (n - 10) ≤ σ v := (hσ_bounds v hv).1
          have hv_pos : 1 ≤ codeg G v := (mem_filter.mp hv).2
          have hRHS_nat : (Z.card - 3) + (codeg G v - 1 - σ v) ≤ n + Z.card - 14 := by omega
          have hRHS_R : ((Z.card - 3 : ℕ) : ℝ) + ((codeg G v - 1 - σ v : ℕ) : ℝ) ≤
              ((n + Z.card - 14 : ℕ) : ℝ) := by exact_mod_cast hRHS_nat
          rw [Nat.cast_sub (by omega : 3 ≤ Z.card)] at hRHS_R
          norm_num at hRHS_R
          change (Z.card : ℝ) * (if β_tot = 0 then (0 : ℝ) else 1 - 6 / ((Z.card : ℝ) * β_tot)) *
              (∑ u ∈ U, S.β_e s(u, v)) ≤
            (∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)) - ((codeg G v - 1 - σ v : ℕ) : ℝ)
          rw [hY_sum_R]
          linarith
      · -- Subcase 4A.3: m * β_tot < 6 -> Matching Approach with ρ = m * β_tot and K = 8 + ⌈ρ⌉ ≤ 14!
        push Not at hmb6
        let ρ : ℝ := (Z.card : ℝ) * β_tot
        have hρ_nn : 0 ≤ ρ := mul_nonneg (Nat.cast_nonneg _) hβ_nn
        have hceil_le6 : Nat.ceil ρ ≤ 6 := Nat.ceil_le.mpr (by exact_mod_cast hmb6.le)
        let K : ℕ := 8 + Nat.ceil ρ
        have hK_le14 : K ≤ 14 := by dsimp [K]; omega
        obtain ⟨σ, hσ_bounds, hσ_sum⟩ := exists_nat_budget_between' U
          (fun _ ↦ 0) (fun u ↦ min 4 (codeg G u - 1)) K
          (fun _ _ ↦ Nat.zero_le _) (by simp) (hK_le14.trans hsum_r14)
        have hσ_le : ∀ u ∈ U, σ u ≤ min 4 (codeg G u - 1) := fun u hu ↦ (hσ_bounds u hu).2
        have hY_sum_nat : ∑ u ∈ U, (codeg G u - 1 - σ u) = n + Z.card - K := by
          have hid := sum_codeg_sub_one_sub_sigma (by omega) G hmiss σ
            (fun u hu ↦ (hσ_le u hu).trans (min_le_right _ _))
          dsimp only at hid
          change (∑ u ∈ U, (codeg G u - 1 - σ u)) + (8 + ∑ u ∈ U, σ u) = n + Z.card + 2 * 4 at hid
          rw [hσ_sum] at hid
          omega
        have hY_sum_R : ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ) = ((n + Z.card - K : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, hY_sum_nat]
        refine twinSymmetric_approach_matching hn le_rfl G hmiss
          (fun a' ha' ↦ ih1 a' ha') S hm4 hγ_half hα_half (by linarith)
          ρ σ hρ_nn le_rfl hσ_le ?_ ?_ ?_
        · dsimp only
          rw [hσ_sum]
          dsimp [K]
          push_cast
          have hle := Nat.le_ceil ρ
          linarith
        · -- Total Hall condition: 2 * m * β_tot - 2 * ρ + (m / 2) * α_tot = (m / 2) * α_tot ≤ m ≤ n + m - K!
          dsimp only
          change (2 * (Z.card : ℝ) * β_tot - 2 * ρ) + ((Z.card : ℝ) / 2) * α_tot ≤
            ∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)
          rw [hY_sum_R]
          have hm_le_Y : (Z.card : ℝ) ≤ ((n + Z.card - K : ℕ) : ℝ) := by
            exact_mod_cast (show Z.card ≤ n + Z.card - K by omega)
          have hm_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
          dsimp [ρ]
          nlinarith
        · -- Single-vertex Hall condition: c_scale = 0, so LHS = 0 ≤ ∑_{u ∈ U.erase v} τY u!
          dsimp only
          intro v hv
          have hc0 : (if β_tot = 0 then (0 : ℝ) else 1 - ρ / ((Z.card : ℝ) * β_tot)) = 0 := by
            split_ifs with hb0
            · rfl
            · have hm_ne : (Z.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
              dsimp [ρ]
              rw [div_self (mul_ne_zero hm_ne hb0), sub_self]
          change (Z.card : ℝ) * (if β_tot = 0 then (0 : ℝ) else 1 - ρ / ((Z.card : ℝ) * β_tot)) *
              (∑ u ∈ U, S.β_e s(u, v)) ≤
            (∑ u ∈ U, ((codeg G u - 1 - σ u : ℕ) : ℝ)) - ((codeg G v - 1 - σ v : ℕ) : ℝ)
          rw [hc0, mul_zero, zero_mul, sub_nonneg]
          exact Finset.single_le_sum (f := fun u ↦ ((codeg G u - 1 - σ u : ℕ) : ℝ))
            (fun _ _ ↦ Nat.cast_nonneg _) hv

/-! ### Exact 22-Family Compressed Base Specification & Complete Strong Induction -/

/-- Active-vertex cap `k_cap` for the 22 compressed `(n, a)` families (`7 ≤ n ≤ 13`) in
`lemma1_phase2_leb64_manifest.json`. -/
def compressedKCap (n a : ℕ) : ℕ :=
  if n = 12 ∧ (a = 2 ∨ a = 3) then 8
  else if n = 13 then 9
  else n

/-- Co-degree cap `deg_cap` for the 22 compressed `(n, a)` families (`7 ≤ n ≤ 13`) in
`lemma1_phase2_leb64_manifest.json`. -/
def compressedDegCap (n a : ℕ) : ℕ :=
  if n ≤ 10 then n
  else if n = 11 ∧ a = 4 then 11
  else (n + a) / 3

/-- Exact specification of the 22 Case-1/Case-2 compressed finite base-case families (`7 ≤ n ≤ 13`,
`72,704` integer primal LP witnesses + `911,566` explicit permutation transitions in
`lemma1_shared_active_dag.leb64` and `lemma1_all_72704_lp_certs_v2.leb64`). -/
def CompressedBaseSpec : Prop :=
  ∀ (n a : ℕ),
    ((7 ≤ n ∧ n ≤ 9 ∧ a = 0) ∨ (n = 10 ∧ a ≤ 3) ∨ (11 ≤ n ∧ n ≤ 13 ∧ a ≤ 4)) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      numMissingEdges G = n - 4 + a →
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)).card ≤ compressedKCap n a →
      (∀ u : Fin n, codeg G u ≤ compressedDegCap n a) →
      ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w

private lemma codeg_le_n (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    codeg G u ≤ n := by
  have h := degree_add_codeg G u
  rw [Fintype.card_fin] at h
  omega

private lemma active_card_le_n (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)).card ≤ n :=
  (card_le_univ _).trans (by simp)

private lemma inactive_le_three_of_active_gt {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : k + 4 = n)
    (hgt : ¬ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)).card ≤ k) :
    ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card ≤ 3 := by
  have h := Finset.card_filter_add_card_filter_not (fun u : Fin n ↦ 0 < codeg G u) (s := Finset.univ)
  have hZ : (Finset.univ : Finset (Fin n)).filter (fun u ↦ ¬ 0 < codeg G u) =
      (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0) := by
    ext u; simp
  rw [hZ, card_univ, Fintype.card_fin] at h
  omega

/-- **Theorem 2.1 of Gruslys–Letzter (`thm:main-a`, `arXiv:2008.05313` §2 & §4)**, proved for all
$n \ge 11$ and $0 \le a \le 4$ from `CompressedBaseSpec`. -/
theorem thm_n_four_a_of_base (hbase : CompressedBaseSpec) :
    ∀ {n a : ℕ}, 11 ≤ n → a ≤ 4 →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        numMissingEdges G ≤ n - 4 + a →
        ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
  -- Step 1: Unconditional n = 10, a ≤ 3 from hbase + upgrade_exact_to_le_missing!
  have h10 : ∀ a ≤ 3, ∀ (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj],
      numMissingEdges G ≤ 10 - 4 + a →
      ∃ w, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
    intro a ha3
    refine upgrade_exact_to_le_missing (by omega) (by omega) (by norm_num) fun a' ha' H _ hH ↦ ?_
    exact hbase 10 a' (Or.inr (Or.inl ⟨rfl, ha'.trans ha3⟩)) H hH
      (by simpa [compressedKCap] using active_card_le_n 10 H)
      (fun u ↦ by simpa [compressedDegCap] using codeg_le_n 10 H u)
  -- Step 2: n = 11, a ≤ 4 (Case 1 -> h10 for a ≤ 3; unpruned hbase for (11, 4))!
  have h11 : ∀ a ≤ 4, ∀ (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj],
      numMissingEdges G ≤ 11 - 4 + a →
      ∃ w, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
    intro a ha4
    refine upgrade_exact_to_le_missing (by omega) ha4 (by norm_num) fun a' ha' H _ hH ↦ ?_
    have ha'4 : a' ≤ 4 := ha'.trans ha4
    by_cases ha'3 : a' ≤ 3
    · by_cases hC1 : ∃ u : Fin 11, 11 + a' + 1 ≤ 3 * codeg H u
      · obtain ⟨u, hu⟩ := hC1
        exact thm_n_four_a_case1 (by omega) ha'4 H hH
          (fun a'' ha'' K _ hK ↦ h10 a'' (ha''.trans ha'3) K hK) u hu
      · push Not at hC1
        exact hbase 11 a' (Or.inr (Or.inr ⟨by omega, by omega, ha'4⟩)) H hH
          (by simpa [compressedKCap] using active_card_le_n 11 H)
          (fun u ↦ by
            have := hC1 u
            have hcap : compressedDegCap 11 a' = (11 + a') / 3 := by
              dsimp [compressedDegCap]; split_ifs <;> omega
            rw [hcap]; omega)
    · have ha'eq : a' = 4 := by omega
      subst ha'eq
      exact hbase 11 4 (Or.inr (Or.inr ⟨by omega, by omega, le_rfl⟩)) H hH
        (by simpa [compressedKCap] using active_card_le_n 11 H)
        (fun u ↦ by simpa [compressedDegCap] using codeg_le_n 11 H u)
  -- Step 3: n = 12, a ≤ 4 (Case 1 -> h11; Case 2 -> h11 & h10 when a ∈ {2, 3}; else hbase)!
  have h12 : ∀ a ≤ 4, ∀ (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj],
      numMissingEdges G ≤ 12 - 4 + a →
      ∃ w, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
    intro a ha4
    refine upgrade_exact_to_le_missing (by omega) ha4 (by norm_num) fun a' ha' H _ hH ↦ ?_
    have ha'4 : a' ≤ 4 := ha'.trans ha4
    by_cases hC1 : ∃ u : Fin 12, 12 + a' + 1 ≤ 3 * codeg H u
    · obtain ⟨u, hu⟩ := hC1
      exact thm_n_four_a_case1 (by omega) ha'4 H hH
        (fun a'' ha'' K _ hK ↦ h11 a'' (ha''.trans ha'4) K hK) u hu
    · push Not at hC1
      have hC1' : ∀ u : Fin 12, 3 * codeg H u ≤ 12 + a' := fun u ↦ Nat.le_of_lt_succ (hC1 u)
      have hdeg_cap : ∀ u : Fin 12, codeg H u ≤ compressedDegCap 12 a' := fun u ↦ by
        have := hC1' u
        have hcap : compressedDegCap 12 a' = (12 + a') / 3 := rfl
        rw [hcap]; omega
      by_cases ha23 : a' = 2 ∨ a' = 3
      · by_cases hK : ((Finset.univ : Finset (Fin 12)).filter (fun u ↦ 0 < codeg H u)).card ≤ 8
        · exact hbase 12 a' (Or.inr (Or.inr ⟨by omega, by omega, ha'4⟩)) H hH
            (by simpa [compressedKCap, ha23] using hK) hdeg_cap
        · exact thm_n_four_a_case2 (Or.inl ⟨le_rfl, by omega⟩) ha'4 H hH hC1'
            (fun a'' ha'' K _ hK' ↦ h11 a'' (ha''.trans ha'4) K hK')
            (fun a'' ha'' K _ hK' ↦ h10 a'' (by omega) K hK')
            (inactive_le_three_of_active_gt H rfl hK)
      · exact hbase 12 a' (Or.inr (Or.inr ⟨by omega, by omega, ha'4⟩)) H hH
          (by simpa [compressedKCap, ha23] using active_card_le_n 12 H) hdeg_cap
  -- Step 4: n = 13, a ≤ 4 (Case 1 -> h12; Case 2 -> h12 & h11; else hbase)!
  have h13 : ∀ a ≤ 4, ∀ (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj],
      numMissingEdges G ≤ 13 - 4 + a →
      ∃ w, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
    intro a ha4
    refine upgrade_exact_to_le_missing (by omega) ha4 (by norm_num) fun a' ha' H _ hH ↦ ?_
    have ha'4 : a' ≤ 4 := ha'.trans ha4
    by_cases hC1 : ∃ u : Fin 13, 13 + a' + 1 ≤ 3 * codeg H u
    · obtain ⟨u, hu⟩ := hC1
      exact thm_n_four_a_case1 (by omega) ha'4 H hH
        (fun a'' ha'' K _ hK ↦ h12 a'' (ha''.trans ha'4) K hK) u hu
    · push Not at hC1
      have hC1' : ∀ u : Fin 13, 3 * codeg H u ≤ 13 + a' := fun u ↦ Nat.le_of_lt_succ (hC1 u)
      have hdeg_cap : ∀ u : Fin 13, codeg H u ≤ compressedDegCap 13 a' := fun u ↦ by
        have := hC1' u
        have hcap : compressedDegCap 13 a' = (13 + a') / 3 := rfl
        rw [hcap]; omega
      by_cases hK : ((Finset.univ : Finset (Fin 13)).filter (fun u ↦ 0 < codeg H u)).card ≤ 9
      · exact hbase 13 a' (Or.inr (Or.inr ⟨by omega, by omega, ha'4⟩)) H hH
          (by simpa [compressedKCap] using hK) hdeg_cap
      · exact thm_n_four_a_case2 (Or.inr le_rfl) ha'4 H hH hC1'
          (fun a'' ha'' K _ hK' ↦ h12 a'' (ha''.trans ha'4) K hK')
          (fun a'' ha'' K _ hK' ↦ h11 a'' (ha''.trans ha'4) K hK')
          (inactive_le_three_of_active_gt H rfl hK)
  -- Step 5: Strong induction on n for all n ≥ 11!
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a hn11 ha4 G _ hG
    by_cases hn13 : n ≤ 13
    · rcases (show n = 11 ∨ n = 12 ∨ n = 13 by omega) with rfl | rfl | rfl
      · exact h11 a ha4 G hG
      · exact h12 a ha4 G hG
      · exact h13 a ha4 G hG
    · have hn14 : 14 ≤ n := by omega
      have ih1 : ∀ a' ≤ 4, ∀ (H : SimpleGraph (Fin (n - 1))) [DecidableRel H.Adj],
          numMissingEdges H ≤ (n - 1) - 4 + a' →
          ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w :=
        fun a' ha' H _ hH ↦ ih (n - 1) (by omega) (by omega) ha' H hH
      have ih2 : ∀ a' ≤ 4, ∀ (H : SimpleGraph (Fin (n - 2))) [DecidableRel H.Adj],
          numMissingEdges H ≤ (n - 2) - 4 + a' →
          ∃ w, IsBoundedUncoveredPacking H (1 / 2) (a' : ℝ) w :=
        fun a' ha' H _ hH ↦ ih (n - 2) (by omega) (by omega) ha' H hH
      refine upgrade_exact_to_le_missing (by omega) ha4 (by norm_num)
        (fun a' ha' H _ hH ↦ ?_) G hG
      have ha'4 : a' ≤ 4 := ha'.trans ha4
      by_cases hC1 : ∃ u : Fin n, n + a' + 1 ≤ 3 * codeg H u
      · obtain ⟨u, hu⟩ := hC1
        exact thm_n_four_a_case1 (by omega) ha'4 H hH
          (fun a'' ha'' ↦ ih1 a'' (ha''.trans ha'4)) u hu
      · push Not at hC1
        have hC1' : ∀ u : Fin n, 3 * codeg H u ≤ n + a' := fun u ↦ Nat.le_of_lt_succ (hC1 u)
        by_cases hm3 : ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg H u = 0)).card ≤ 3
        · exact thm_n_four_a_case2 (Or.inr (by omega)) ha'4 H hH hC1'
            (fun a'' ha'' ↦ ih1 a'' (ha''.trans ha'4))
            (fun a'' ha'' ↦ ih2 a'' (ha''.trans ha'4)) hm3
        · have hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg H u = 0)).card := by
            omega
          by_cases ha'lt : a' < 4
          · exact thm_n_four_a_case3 hn14 ha'lt H hH hC1' ih1 hm4
          · have ha'eq : a' = 4 := by omega
            subst ha'eq
            exact thm_n_four_a_case4 hn14 H hH hC1' ih1 hm4

/-- **Theorem 2.8 of Gruslys–Letzter (`thm:n-four`, `arXiv:2008.05311` / Theorem 1.1 of `arXiv:2008.05313`)**,
proved for all $n \ge 7$ from `CompressedBaseSpec`! -/
theorem thm_n_four_of_base (hbase : CompressedBaseSpec) :
    ∀ {n : ℕ}, 7 ≤ n → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      n.choose 2 - (n - 4) ≤ H.edgeFinset.card →
        3 * nuStar H = (H.edgeFinset.card : ℝ) := by
  intro n hn H _ hEdges
  have hmiss : numMissingEdges H ≤ n - 4 := by
    have hsum := card_edgeFinset_add_numMissingEdges H
    rw [Fintype.card_fin] at hsum
    omega
  suffices hex : ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking H (1 / 2) 0 w by
    obtain ⟨w, hw⟩ := hex
    exact three_mul_nuStar_eq_of_uncovered_nonpos hw
  by_cases hn11 : 11 ≤ n
  · obtain ⟨w, hw⟩ := thm_n_four_a_of_base hbase hn11 (Nat.zero_le 4) H (by simpa using hmiss)
    exact ⟨w, by simpa using hw⟩
  · -- 7 ≤ n ≤ 10: a = 0 is 100% unpruned in hbase!
    have hn10 : n ≤ 10 := by omega
    obtain ⟨w, hw⟩ := upgrade_exact_to_le_missing (β := (1 / 2 : ℝ)) hn (Nat.zero_le 4) (by norm_num)
      (fun a' ha' G _ hG ↦ by
        have ha'0 : a' = 0 := by omega
        subst ha'0
        have hspec : (7 ≤ n ∧ n ≤ 9 ∧ (0 : ℕ) = 0) ∨ (n = 10 ∧ (0 : ℕ) ≤ 3) ∨
            (11 ≤ n ∧ n ≤ 13 ∧ (0 : ℕ) ≤ 4) := by omega
        exact hbase n 0 hspec G hG
          (by
            have hk : compressedKCap n 0 = n := by dsimp [compressedKCap]; split_ifs <;> omega
            rw [hk]; exact active_card_le_n n G)
          (fun u ↦ by
            have hd : compressedDegCap n 0 = n := by dsimp [compressedDegCap]; split_ifs; omega
            rw [hd]; exact codeg_le_n n G u))
      H (by simpa using hmiss)
    exact ⟨w, by simpa using hw⟩

/-- **Corollary 1.2 of Gruslys–Letzter (`cor:n-four-frac`, `arXiv:2008.05313`)**, proved for all
$n \ge 7$ from `CompressedBaseSpec`! -/
theorem cor_n_four_frac_of_base (hbase : CompressedBaseSpec) :
    ∀ {n : ℕ}, 7 ≤ n →
      ∀ (φ : Sym2 (Fin n) → ℝ),
        (∀ e, e.IsDiag → φ e = 0) →
        (∀ e, 0 ≤ φ e ∧ φ e ≤ 1) →
        (∑ e ∈ offDiagSym2 (Fin n), (1 - φ e)) ≤ ((n - 4 : ℕ) : ℝ) →
        ∃ w : Finset (Fin n) → ℝ≥0, IsWeightedBoundedPacking φ (1 / 2) 0 w := by
  intro n hn φ hdiag h01 hmiss
  refine lem_integer_to_fractional (fun H _ hH ↦ ?_) φ hdiag h01 hmiss
  by_cases hn11 : 11 ≤ n
  · obtain ⟨w, hw⟩ := thm_n_four_a_of_base hbase hn11 (Nat.zero_le 4) H (by simpa using hH)
    exact ⟨w, by simpa using hw⟩
  · have hn10 : n ≤ 10 := by omega
    obtain ⟨w, hw⟩ := upgrade_exact_to_le_missing (β := (1 / 2 : ℝ)) hn (Nat.zero_le 4) (by norm_num)
      (fun a' ha' G _ hG ↦ by
        have ha'0 : a' = 0 := by omega
        subst ha'0
        have hspec : (7 ≤ n ∧ n ≤ 9 ∧ (0 : ℕ) = 0) ∨ (n = 10 ∧ (0 : ℕ) ≤ 3) ∨
            (11 ≤ n ∧ n ≤ 13 ∧ (0 : ℕ) ≤ 4) := by omega
        exact hbase n 0 hspec G hG
          (by
            have hk : compressedKCap n 0 = n := by dsimp [compressedKCap]; split_ifs <;> omega
            rw [hk]; exact active_card_le_n n G)
          (fun u ↦ by
            have hd : compressedDegCap n 0 = n := by dsimp [compressedDegCap]; split_ifs; omega
            rw [hd]; exact codeg_le_n n G u))
      H (by simpa using hH)
    exact ⟨w, by simpa using hw⟩

end NFourMainAssembly

end Erdos76
