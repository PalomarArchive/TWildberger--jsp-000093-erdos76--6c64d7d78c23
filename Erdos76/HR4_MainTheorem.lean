module

public import Erdos76.HR2_RegularityClusterPacking
public import Erdos76.HR3_TripartiteNibble

/-!
# Pillar A.4 (`HR4_MainTheorem.lean`): Multi-Round Nibble & Haxell–Rödl Theorem (`thm_haxell_rodl`)

Proves `nibble_one_step`, `nibble_iter`, `small_weight_nibble_packing`, and `thm_haxell_rodl`
($\nu^*(H) - \nu(H) \le \varepsilon n^2$ for all $n \ge N_0(\varepsilon)$) unconditionally.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped NNReal BigOperators Classical

namespace Erdos76

section MultiRoundNibble
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One deterministic-extracted round of the wasteful Rödl nibble on `E_surv ⊆ H.edgeFinset`. -/
theorem nibble_one_step (H : SimpleGraph V) [DecidableRel H.Adj]
    (w₀ : Finset V → ℝ≥0) {μ η D c_card : ℝ}
    (hμ : 0 < μ) (hw₀_max : ∀ T, (w₀ T : ℝ) ≤ μ)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hD : 0 < D) (hc_card : 0 ≤ c_card)
    {E_surv : Finset (Sym2 V)} (hE_sub : E_surv ⊆ H.edgeFinset)
    (hdeg : ∀ e ∈ E_surv, ∑ T ∈ incTriangles (activeTriangles H E_surv) e, (w₀ T : ℝ) ≤ D)
    (hsmall : η * μ / D ≤ η ^ 2 / 4) :
    let D_next := (1 - η) ^ 2 * (1 + η ^ 2) * D
    ∃ (M_step : Finset (Finset V)) (E_next : Finset (Sym2 V)),
      IsTrianglePacking H M_step ∧
      (∀ T ∈ M_step, triangleEdges T ⊆ E_surv \ E_next) ∧
      E_next ⊆ E_surv ∧
      (∀ e ∈ E_next, ∑ T ∈ incTriangles (activeTriangles H E_next) e, (w₀ T : ℝ) ≤ D_next) ∧
      (1 - 4 * η) * (survivingWeight H w₀ E_surv / D) - c_card * (1 - η) * (E_surv.card : ℝ) -
          (48 * μ / (η ^ 4 * D_next)) * (H.edgeFinset.card : ℝ) ≤
        (M_step.card : ℝ) + (1 - 4 * η) * (survivingWeight H w₀ E_next / D_next) -
          c_card * (E_next.card : ℝ) := by
  intro D_next
  have hDn_pos : 0 < D_next := by
    dsimp only [D_next]; exact mul_pos (mul_pos (pow_pos (by linarith) 2) (by positivity)) hD
  let T_surv := activeTriangles H E_surv
  have hT_card : ∀ T ∈ T_surv, T.card = 3 := fun T hT ↦ (mem_cliqueFinset_iff.mp (mem_filter.mp hT).1).card_eq
  have hT_sub : ∀ T ∈ T_surv, triangleEdges T ⊆ E_surv := fun T hT ↦ (mem_filter.mp hT).2
  let p := nibbleCoinProb E_surv T_surv w₀ η D
  have hp_val := nibbleCoinProb_valid hμ hw₀_max hη0 hη8 hD hsmall hdeg
  have hpt := nibbleTriProb_bounds (T_surv := T_surv) hμ hw₀_max hη0 hD
  have hpt_lt1 : ∀ T, nibbleTriProb T_surv w₀ η D T ≤ 1 / 256 := fun T ↦ (hpt T).2.trans (hsmall.trans (by nlinarith))
  let Ω := (Sym2 V ⊕ Finset V) → Bool
  let M_of : Ω → Finset (Finset V) := fun ω ↦ T_surv.filter fun T ↦
    (∀ i ∈ ({Sum.inr T} : Finset _), ω i = true) ∧
    (∀ j ∈ (conflictTriangles T_surv T).image Sum.inr, ω j = false)
  let E_tilde : Ω → Finset (Sym2 V) := fun ω ↦ E_surv.filter fun e ↦
    (∀ i ∈ ({Sum.inl e} : Finset _), ω i = true) ∧
    (∀ j ∈ (incTriangles T_surv e).image Sum.inr, ω j = false)
  let Z : Sym2 V → Ω → ℝ := nibbleNeighborDeg T_surv w₀
  let E_next_of : Ω → Finset (Sym2 V) := fun ω ↦ (E_tilde ω).filter fun e ↦ Z e ω ≤ D_next
  have hE_M : (η * (1 - 3 * η) / D) * survivingWeight H w₀ E_surv ≤
      bernoulliExpect p (fun ω ↦ ((M_of ω).card : ℝ)) := by
    have hM_card : ∀ ω, ((M_of ω).card : ℝ) = ∑ T ∈ T_surv,
        indEvent {Sum.inr T} ((conflictTriangles T_surv T).image Sum.inr) ω := fun ω ↦ by
      dsimp only [M_of, indEvent]
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    simp_rw [hM_card]
    rw [bernoulliExpect_sum, survivingWeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    have hdisj : Disjoint ({Sum.inr T} : Finset (Sym2 V ⊕ Finset V)) ((conflictTriangles T_surv T).image Sum.inr) := by
      rw [Finset.disjoint_singleton_left, mem_image]; rintro ⟨T', hT', hEq⟩
      exact (mem_erase.mp (mem_filter.mp hT').1).1 (Sum.inr.inj hEq)
    rw [bernoulliExpect_indEvent p hdisj, Finset.prod_singleton,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h),
      show p (Sum.inr T) = (η / D) * (w₀ T : ℝ) by
        dsimp only [p, nibbleCoinProb, nibbleTriProb, T_surv]; simp [hT]]
    have h1 := one_sub_sum_le_prod_one_sub (conflictTriangles T_surv T)
      (nibbleTriProb T_surv w₀ η D) fun T' _ ↦ ⟨(hpt T').1, (hpt_lt1 T').trans (by norm_num)⟩
    have hsub_c : conflictTriangles T_surv T ⊆ (triangleEdges T).biUnion (incTriangles T_surv) :=
      fun T' hT' ↦ by
        obtain ⟨hT'e, hnd⟩ := mem_filter.mp hT'
        obtain ⟨e, heT, heT'⟩ := Finset.not_disjoint_iff.mp hnd
        exact mem_biUnion.mpr ⟨e, heT, mem_filter.mpr ⟨mem_of_mem_erase hT'e, heT'⟩⟩
    have hsum_le : ∑ T' ∈ conflictTriangles T_surv T, nibbleTriProb T_surv w₀ η D T' ≤ 3 * η :=
      (Finset.sum_le_sum_of_subset_of_nonneg (f := nibbleTriProb T_surv w₀ η D) hsub_c
        fun T' _ _ ↦ (hpt T').1).trans
        ((sum_biUnion_le_of_nonneg _ _ _ fun T' ↦ (hpt T').1).trans
          ((Finset.sum_le_sum fun e he ↦ sum_nibbleTriProb_inc_le hη0 hD hdeg (hT_sub T hT he)).trans
            (by rw [Finset.sum_const, triangleEdges_card_of_card_three (hT_card T hT), nsmul_eq_mul]; norm_num)))
    have hprod_ge : 1 - 3 * η ≤ ∏ T' ∈ conflictTriangles T_surv T, (1 - p (Sum.inr T')) :=
      (by linarith : 1 - 3 * η ≤ 1 - ∑ T' ∈ conflictTriangles T_surv T, nibbleTriProb T_surv w₀ η D T').trans h1
    rw [show (η * (1 - 3 * η) / D) * (w₀ T : ℝ) = ((η / D) * (w₀ T : ℝ)) * (1 - 3 * η) by ring]
    exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  have hE_card_tilde : bernoulliExpect p (fun ω ↦ ((E_tilde ω).card : ℝ)) = (1 - η) * (E_surv.card : ℝ) := by
    have hEt_card : ∀ ω, ((E_tilde ω).card : ℝ) = ∑ e ∈ E_surv,
        indEvent {Sum.inl e} ((incTriangles T_surv e).image Sum.inr) ω := fun ω ↦ by
      dsimp only [E_tilde, indEvent]
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    simp_rw [hEt_card]
    rw [bernoulliExpect_sum]
    have hterm_eq : ∀ e ∈ E_surv,
        bernoulliExpect p (indEvent {Sum.inl e} ((incTriangles T_surv e).image Sum.inr)) = 1 - η :=
      fun e he ↦ by
        rw [bernoulliExpect_indEvent p (disjoint_inl_image_inr e _), Finset.prod_singleton,
          Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        have hqpos : 0 < nibbleRawSurv T_surv w₀ η D e := lt_of_lt_of_le (by linarith)
          (nibbleRawSurv_bounds hμ hw₀_max hη0 hη8 hD hsmall hdeg he).1
        simp only [p, nibbleCoinProb, he, ↓reduceIte]; exact div_mul_cancel₀ (1 - η) hqpos.ne'
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hE_W_tilde : (1 - η) ^ 3 * survivingWeight H w₀ E_surv ≤
      bernoulliExpect p (fun ω ↦ survivingWeight H w₀ (E_tilde ω)) := by
    let A_T : Finset V → Finset (Sym2 V ⊕ Finset V) := fun T ↦ (triangleEdges T).image Sum.inl
    let B_T : Finset V → Finset (Sym2 V ⊕ Finset V) :=
      fun T ↦ ((triangleEdges T).biUnion (incTriangles T_surv)).image Sum.inr
    have hW_pt : ∀ ω, (∑ T ∈ T_surv, (w₀ T : ℝ) * indEvent (A_T T) (B_T T) ω) ≤
        survivingWeight H w₀ (E_tilde ω) := fun ω ↦ by
      unfold survivingWeight
      rw [show activeTriangles H (E_tilde ω) = T_surv.filter (fun T ↦ triangleEdges T ⊆ E_tilde ω) by
        ext T; simp only [activeTriangles, T_surv, mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (filter_subset _ E_surv)⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩, Finset.sum_filter]
      refine Finset.sum_le_sum fun T hT ↦ ?_
      unfold indEvent; split_ifs with h1 h2
      · linarith
      · exfalso; refine h2 fun e heT ↦ mem_filter.mpr ⟨hT_sub T hT heT,
          fun _ hi ↦ by rw [mem_singleton.mp hi]; exact h1.1 _ (mem_image_of_mem _ heT),
          fun j hj ↦ by
            obtain ⟨T', hT', rfl⟩ := mem_image.mp hj
            exact h1.2 _ (mem_image_of_mem _ (mem_biUnion.mpr ⟨e, heT, hT'⟩))⟩
      · linarith [NNReal.coe_nonneg (w₀ T)]
      · linarith
    refine le_trans ?_ (bernoulliExpect_mono hp_val hW_pt)
    rw [bernoulliExpect_sum, survivingWeight, Finset.mul_sum]; refine Finset.sum_le_sum fun T hT ↦ ?_
    rw [bernoulliExpect_mul_const, bernoulliExpect_indEvent p (disjoint_image_inl_inr _ _),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h), Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have hpid := prod_triangleEdges_incTriangles hT_card hT (fun T' ↦ 1 - nibbleTriProb T_surv w₀ η D T')
    have hα3 := prod_inl_mul_rawSurv hμ hw₀_max hη0 hη8 hD hsmall hdeg (hT_sub T hT)
    rw [triangleEdges_card_of_card_three (hT_card T hT)] at hα3
    have h1mp_le : (1 - nibbleTriProb T_surv w₀ η D T) ^ 2 ≤ 1 := by nlinarith [hpt T, hpt_lt1 T]
    have h1mp_pos : 0 < (1 - nibbleTriProb T_surv w₀ η D T) ^ 2 := pow_pos (by linarith [hpt_lt1 T]) 2
    have hmul : ((∏ e ∈ triangleEdges T, p (Sum.inl e)) *
        ∏ T' ∈ (triangleEdges T).biUnion (incTriangles T_surv), (1 - nibbleTriProb T_surv w₀ η D T')) *
        (1 - nibbleTriProb T_surv w₀ η D T) ^ 2 = (1 - η) ^ 3 := by rw [mul_assoc, hpid]; exact hα3
    have hprob_ge : (1 - η) ^ 3 ≤ (∏ e ∈ triangleEdges T, p (Sum.inl e)) *
        ∏ T' ∈ (triangleEdges T).biUnion (incTriangles T_surv), (1 - p (Sum.inr T')) := by
      change (1 - η) ^ 3 ≤ _ * ∏ T' ∈ _, (1 - nibbleTriProb T_surv w₀ η D T')
      rw [← hmul]
      exact mul_le_of_le_one_right
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hp_val _).1)
          (Finset.prod_nonneg fun T' _ ↦ by linarith [hpt_lt1 T'])) h1mp_le
    rw [mul_comm ((1 - η) ^ 3)]; exact mul_le_mul_of_nonneg_left hprob_ge (NNReal.coe_nonneg _)
  let t_gap : ℝ := (1 / 4) * η ^ 2 * D
  have hZ_cheb := fun e (he : e ∈ E_surv) ↦
    nibble_z_concentration hT_card hT_sub hμ hw₀_max hη0 hη8 hD hsmall hdeg he
  have hW_next_ge : (1 - η) ^ 3 * survivingWeight H w₀ E_surv - (32 * μ / η ^ 4) * (H.edgeFinset.card : ℝ) ≤
      bernoulliExpect p (fun ω ↦ survivingWeight H w₀ (E_next_of ω)) := by
    have hpt_loss : ∀ ω, survivingWeight H w₀ (E_tilde ω) -
        D * (∑ e ∈ E_surv, if bernoulliExpect p (Z e) + t_gap < Z e ω then (1 : ℝ) else 0) ≤
        survivingWeight H w₀ (E_next_of ω) := fun ω ↦ by
      let B_ω := (E_tilde ω).filter fun e ↦ D_next < Z e ω
      let T_drop := (activeTriangles H (E_tilde ω)).filter fun T ↦ ¬ (triangleEdges T ⊆ E_next_of ω)
      have hdiff : survivingWeight H w₀ (E_tilde ω) - survivingWeight H w₀ (E_next_of ω) =
          ∑ T ∈ T_drop, (w₀ T : ℝ) := by
        unfold survivingWeight
        rw [← Finset.sum_filter_add_sum_filter_not (activeTriangles H (E_tilde ω))
          (fun T ↦ triangleEdges T ⊆ E_next_of ω),
          show (activeTriangles H (E_tilde ω)).filter (fun T ↦ triangleEdges T ⊆ E_next_of ω) =
            activeTriangles H (E_next_of ω) by
            ext T; simp only [activeTriangles, E_next_of, mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (filter_subset _ _)⟩, h2⟩⟩]; ring
      have hterm : ∀ T ∈ T_drop, (w₀ T : ℝ) ≤
          ∑ e ∈ B_ω, (if e ∈ triangleEdges T then (w₀ T : ℝ) else 0) := fun T hT ↦ by
        obtain ⟨hT_act, hnot_next⟩ := mem_filter.mp hT
        have hsub_til := (mem_filter.mp hT_act).2
        obtain ⟨e, heT, henot⟩ := Finset.not_subset.mp hnot_next
        have heB : e ∈ B_ω := mem_filter.mpr ⟨hsub_til heT, by
          by_contra! hle; exact henot (mem_filter.mpr ⟨hsub_til heT, hle⟩)⟩
        simpa [heT] using Finset.single_le_sum (f := fun e' ↦ if e' ∈ triangleEdges T then (w₀ T : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) heB
      have hdrop_le : ∑ T ∈ T_drop, (w₀ T : ℝ) ≤ D * (B_ω.card : ℝ) := by
        calc
          ∑ T ∈ T_drop, (w₀ T : ℝ)
            ≤ ∑ T ∈ T_drop, ∑ e ∈ B_ω, (if e ∈ triangleEdges T then (w₀ T : ℝ) else 0) :=
              Finset.sum_le_sum hterm
          _ = ∑ e ∈ B_ω, ∑ T ∈ T_drop, (if e ∈ triangleEdges T then (w₀ T : ℝ) else 0) :=
              Finset.sum_comm
          _ ≤ ∑ _e ∈ B_ω, D := Finset.sum_le_sum fun e he ↦ by
              rw [← Finset.sum_filter]
              refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun T ↦ (w₀ T : ℝ))
                (fun T hT ↦ ?_) fun _ _ _ ↦ NNReal.coe_nonneg _).trans
                (hdeg e ((filter_subset _ E_surv) (mem_filter.mp he).1))
              obtain ⟨hTd, heT⟩ := mem_filter.mp hT
              obtain ⟨hT_act, _⟩ := mem_filter.mp hTd
              obtain ⟨hcl, htil⟩ := mem_filter.mp hT_act
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨hcl, htil.trans (filter_subset _ _)⟩, heT⟩
          _ = D * (B_ω.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hB_le : (B_ω.card : ℝ) ≤
          ∑ e ∈ E_surv, if bernoulliExpect p (Z e) + t_gap < Z e ω then (1 : ℝ) else 0 := by
        refine (Nat.cast_le.mpr (Finset.card_le_card (t := E_surv.filter fun e ↦
            bernoulliExpect p (Z e) + t_gap < Z e ω) fun e he ↦ ?_)).trans_eq ?_
        · obtain ⟨heTil, hgt⟩ := mem_filter.mp he; have heS : e ∈ E_surv := (mem_filter.mp heTil).1
          exact mem_filter.mpr ⟨heS, lt_of_le_of_lt (hZ_cheb e heS).1 hgt⟩
        · rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      linarith [mul_le_mul_of_nonneg_left hB_le hD.le]
    refine le_trans ?_ (bernoulliExpect_mono hp_val hpt_loss)
    rw [bernoulliExpect_sub, bernoulliExpect_mul_const, bernoulliExpect_sum]
    have hsum_cheb : D * (∑ e ∈ E_surv, bernoulliExpect p
        (fun ω ↦ if bernoulliExpect p (Z e) + t_gap < Z e ω then (1 : ℝ) else 0)) ≤
        (32 * μ / η ^ 4) * (H.edgeFinset.card : ℝ) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ (hZ_cheb e he).2) hD.le).trans
        ((show D * ∑ _e ∈ E_surv, (32 * μ / (η ^ 4 * D)) = (32 * μ / η ^ 4) * (E_surv.card : ℝ) by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp).trans_le
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hE_sub)) (by positivity)))
    linarith
  let Score : Ω → ℝ := fun ω ↦ ((M_of ω).card : ℝ) +
    (1 - 4 * η) * (survivingWeight H w₀ (E_next_of ω) / D_next) - c_card * ((E_next_of ω).card : ℝ)
  obtain ⟨ω₀, hω₀⟩ := exists_ge_bernoulliExpect hp_val Score
  refine ⟨M_of ω₀, E_next_of ω₀, ?_, ?_, (filter_subset _ _).trans (filter_subset _ E_surv), ?_, ?_⟩
  · refine ⟨fun T hT ↦ mem_cliqueFinset_iff.mp (mem_filter.mp (mem_filter.mp hT).1).1, ?_⟩
    rw [isEdgeDisjointFamily_iff_disjoint_edges]
    intro T₁ h₁ T₂ h₂ hne; simp only [mem_coe, M_of, mem_filter] at h₁ h₂; by_contra hnd
    have hf := h₁.2.2 (Sum.inr T₂) (mem_image_of_mem _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, h₂.1⟩, hnd⟩))
    have ht := h₂.2.1 (Sum.inr T₂) (mem_singleton_self _); rw [hf] at ht; cases ht
  · intro T hT e heT; obtain ⟨hTS, hTtrue, _⟩ := mem_filter.mp hT
    refine mem_sdiff.mpr ⟨hT_sub T hTS heT, fun heNext ↦ ?_⟩
    have hf := (mem_filter.mp (mem_filter.mp heNext).1).2.2 (Sum.inr T)
      (mem_image_of_mem _ (mem_filter.mpr ⟨hTS, heT⟩))
    have ht := hTtrue (Sum.inr T) (mem_singleton_self _); rw [hf] at ht; cases ht
  · intro e he; refine le_trans ?_ (mem_filter.mp he).2; dsimp only [Z, nibbleNeighborDeg]
    rw [show ∑ T ∈ incTriangles (activeTriangles H (E_next_of ω₀)) e, (w₀ T : ℝ) =
        ∑ T ∈ incTriangles (activeTriangles H (E_next_of ω₀)) e, (w₀ T : ℝ) *
          indEvent ((otherEdges e T).image Sum.inl)
            (((otherEdges e T).biUnion (incTriangles T_surv)).image Sum.inr) ω₀ from
      Finset.sum_congr rfl fun T hT ↦ by
        have hsub_next := (mem_filter.mp (mem_filter.mp hT).1).2
        have hind1 : indEvent ((otherEdges e T).image Sum.inl)
            (((otherEdges e T).biUnion (incTriangles T_surv)).image Sum.inr) ω₀ = 1 := by
          unfold indEvent
          have hcond : (∀ i ∈ (otherEdges e T).image Sum.inl, ω₀ i = true) ∧
              (∀ j ∈ ((otherEdges e T).biUnion (incTriangles T_surv)).image Sum.inr, ω₀ j = false) := by
            refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
            · obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
              exact (mem_filter.mp (mem_filter.mp (hsub_next (mem_of_mem_erase ha))).1).2.1 _ (mem_singleton_self _)
            · obtain ⟨T', hT', rfl⟩ := mem_image.mp hj; obtain ⟨a, ha, hTa⟩ := mem_biUnion.mp hT'
              exact (mem_filter.mp (mem_filter.mp (hsub_next (mem_of_mem_erase ha))).1).2.2 _ (mem_image_of_mem _ hTa)
          split_ifs; rfl
        rw [hind1, mul_one]]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun T ↦ (w₀ T : ℝ) * indEvent ((otherEdges e T).image Sum.inl)
        (((otherEdges e T).biUnion (incTriangles T_surv)).image Sum.inr) ω₀)
      (fun T hT ↦ ?_) fun _ _ _ ↦ by
      unfold indEvent; split_ifs <;> positivity
    obtain ⟨hcl_n, heT⟩ := mem_filter.mp hT; obtain ⟨hcl, hsub_n⟩ := mem_filter.mp hcl_n
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hcl,
      hsub_n.trans ((filter_subset _ _).trans (filter_subset _ E_surv))⟩, heT⟩
  · refine le_trans ?_ hω₀
    have hcard_le : bernoulliExpect p (fun ω ↦ ((E_next_of ω).card : ℝ)) ≤ (1 - η) * (E_surv.card : ℝ) := by
      rw [← hE_card_tilde]
      exact bernoulliExpect_mono hp_val fun ω ↦ Nat.cast_le.mpr (Finset.card_le_card (filter_subset _ _))
    have hScore_exp : bernoulliExpect p Score = bernoulliExpect p (fun ω ↦ ((M_of ω).card : ℝ)) +
        ((1 - 4 * η) / D_next) * bernoulliExpect p (fun ω ↦ survivingWeight H w₀ (E_next_of ω)) -
        c_card * bernoulliExpect p (fun ω ↦ ((E_next_of ω).card : ℝ)) := by
      have hSc_eq : Score = fun ω ↦ (((M_of ω).card : ℝ) +
          ((1 - 4 * η) / D_next) * survivingWeight H w₀ (E_next_of ω)) -
          c_card * ((E_next_of ω).card : ℝ) := funext fun _ ↦ by dsimp only [Score]; ring
      rw [hSc_eq, bernoulliExpect_sub, bernoulliExpect_add, bernoulliExpect_mul_const, bernoulliExpect_mul_const]
    change _ ≤ bernoulliExpect p Score
    rw [hScore_exp]
    have hW_sc := mul_le_mul_of_nonneg_left hW_next_ge (div_nonneg (by linarith : 0 ≤ 1 - 4 * η) hDn_pos.le)
    have hc_sc := mul_le_mul_of_nonneg_left hcard_le hc_card
    have hW0_nn : 0 ≤ survivingWeight H w₀ E_surv := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
    have hcoef_tele : 1 - 4 * η ≤ η * (1 - 3 * η) + (1 - 4 * η) * ((1 - η) / (1 + η ^ 2)) := by
      have h1 : 1 - η - η ^ 2 ≤ (1 - η) / (1 + η ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hid1 : 1 - η - (1 - η - η ^ 2) * (1 + η ^ 2) = η ^ 3 + η ^ 4 := by ring
        linarith [hid1, pow_nonneg hη0.le 3, pow_nonneg hη0.le 4]
      have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - 4 * η)
      have hid2 : η * (1 - 3 * η) + (1 - 4 * η) * (1 - η - η ^ 2) - (1 - 4 * η) = 4 * η ^ 3 := by ring
      linarith [hm1, hid2, pow_nonneg hη0.le 3]
    have htele_W : (1 - 4 * η) * (survivingWeight H w₀ E_surv / D) ≤
        (η * (1 - 3 * η) / D) * survivingWeight H w₀ E_surv +
        ((1 - 4 * η) / D_next) * ((1 - η) ^ 3 * survivingWeight H w₀ E_surv) := by
      rw [show ((1 - 4 * η) / D_next) * ((1 - η) ^ 3 * survivingWeight H w₀ E_surv) =
        ((1 - 4 * η) * ((1 - η) / (1 + η ^ 2))) * (survivingWeight H w₀ E_surv / D) by
        dsimp only [D_next]; field_simp]
      linarith [mul_le_mul_of_nonneg_right hcoef_tele (div_nonneg hW0_nn hD.le),
        show (η * (1 - 3 * η) + (1 - 4 * η) * ((1 - η) / (1 + η ^ 2))) * (survivingWeight H w₀ E_surv / D) =
          (η * (1 - 3 * η) / D) * survivingWeight H w₀ E_surv +
            ((1 - 4 * η) * ((1 - η) / (1 + η ^ 2))) * (survivingWeight H w₀ E_surv / D) by ring]
    have herr_le : ((1 - 4 * η) / D_next) * ((32 * μ / η ^ 4) * (H.edgeFinset.card : ℝ)) ≤
        (48 * μ / (η ^ 4 * D_next)) * (H.edgeFinset.card : ℝ) := by
      have hcoef_err : ((1 - 4 * η) / D_next) * (32 * μ / η ^ 4) ≤ 48 * μ / (η ^ 4 * D_next) := by
        rw [div_mul_div_comm, mul_comm D_next (η ^ 4)]
        exact (div_le_div_iff_of_pos_right (by positivity)).mpr (by nlinarith)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef_err (Nat.cast_nonneg _)
    linarith

/-- Multi-round inductive iteration of `nibble_one_step` for `k` rounds. -/
theorem nibble_iter (H : SimpleGraph V) [DecidableRel H.Adj]
    (w₀ : Finset V → ℝ≥0) {μ η : ℝ}
    (hμ : 0 < μ) (hw₀_max : ∀ T, (w₀ T : ℝ) ≤ μ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    ∀ (k : ℕ) {E_surv : Finset (Sym2 V)} (_ : E_surv ⊆ H.edgeFinset) {D : ℝ} (_ : 0 < D),
      (∀ e ∈ E_surv, ∑ T ∈ incTriangles (activeTriangles H E_surv) e, (w₀ T : ℝ) ≤ D) →
      (∀ j < k, η * μ / (((1 - η) ^ 2 * (1 + η ^ 2)) ^ j * D) ≤ η ^ 2 / 4) →
      ∃ M : Finset (Finset V), IsTrianglePacking H M ∧ (∀ T ∈ M, triangleEdges T ⊆ E_surv) ∧
        (1 - 4 * η) * (survivingWeight H w₀ E_surv / D) - (1 / 3) * (1 - η) ^ k * (E_surv.card : ℝ) -
            (∑ j ∈ Finset.range k, 48 * μ / (η ^ 4 * (((1 - η) ^ 2 * (1 + η ^ 2)) ^ (j + 1) * D))) *
              (H.edgeFinset.card : ℝ) ≤ (M.card : ℝ) := by
  let γ := (1 - η) ^ 2 * (1 + η ^ 2)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; exact mul_pos (pow_pos (by linarith) 2) (by positivity)
  intro k; induction k with
  | zero =>
    intro E_surv _ D hD hdeg _
    refine ⟨∅, isTrianglePacking_empty H, by simp, ?_⟩
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, zero_mul, sub_zero,
      Finset.card_empty, Nat.cast_zero]
    have h3W : 3 * survivingWeight H w₀ E_surv ≤ (E_surv.card : ℝ) * D := by
      calc 3 * survivingWeight H w₀ E_surv
        _ = ∑ T ∈ activeTriangles H E_surv, ∑ _e ∈ triangleEdges T, (w₀ T : ℝ) := by
            unfold survivingWeight; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
            rw [Finset.sum_const, triangleEdges_card_of_card_three
              (mem_cliqueFinset_iff.mp (mem_filter.mp hT).1).card_eq, nsmul_eq_mul]; ring
        _ = ∑ T ∈ activeTriangles H E_surv, ∑ e ∈ E_surv, (if e ∈ triangleEdges T then (w₀ T : ℝ) else 0) :=
            Finset.sum_congr rfl fun T hT ↦ by
              rw [← Finset.sum_filter, show E_surv.filter (· ∈ triangleEdges T) = triangleEdges T by
                ext e; simp; exact fun he ↦ (mem_filter.mp hT).2 he]
        _ = ∑ e ∈ E_surv, ∑ T ∈ incTriangles (activeTriangles H E_surv) e, (w₀ T : ℝ) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [incTriangles, Finset.sum_filter]
        _ ≤ (E_surv.card : ℝ) * D :=
            (Finset.sum_le_sum hdeg).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hWD : survivingWeight H w₀ E_surv / D ≤ (1 / 3) * (E_surv.card : ℝ) := by rw [div_le_iff₀ hD]; linarith
    have hW_nn : 0 ≤ survivingWeight H w₀ E_surv / D :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) hD.le
    nlinarith
  | succ k ih =>
    intro E_surv hE_sub D hD hdeg hsmall_all
    have hsmall0 : η * μ / D ≤ η ^ 2 / 4 := by simpa using hsmall_all 0 (Nat.zero_lt_succ k)
    have hc_nn : (0 : ℝ) ≤ (1 / 3) * (1 - η) ^ k := mul_nonneg (by norm_num) (pow_nonneg (by linarith) k)
    obtain ⟨M_step, E_next, hM_step, hM_step_edges, hEn_sub, hEn_deg, hstep_ineq⟩ :=
      nibble_one_step H w₀ hμ hw₀_max hη0 hη8 hD hc_nn hE_sub hdeg hsmall0
    obtain ⟨M_rest, hM_rest, hM_rest_edges, hrest_ineq⟩ :=
      ih (hEn_sub.trans hE_sub) (mul_pos hγ_pos hD) hEn_deg fun j hj ↦ by
        simpa [γ, pow_succ, mul_assoc] using hsmall_all (j + 1) (Nat.succ_lt_succ hj)
    have hdisj_MR : Disjoint M_step M_rest := Finset.disjoint_left.mpr fun T hT1 hT2 ↦ by
      have hc3 := triangleEdges_card_of_card_three (hM_step.1 T hT1).card_eq
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (triangleEdges T).card)
      exact (mem_sdiff.mp (hM_step_edges T hT1 he)).2 (hM_rest_edges T hT2 he)
    refine ⟨M_step ∪ M_rest, ⟨fun T hT ↦ (mem_union.mp hT).elim (hM_step.1 T) (hM_rest.1 T), ?_⟩,
      fun T hT ↦ (mem_union.mp hT).elim (fun h1 ↦ (hM_step_edges T h1).trans sdiff_subset)
        (fun h2 ↦ (hM_rest_edges T h2).trans hEn_sub), ?_⟩
    · rw [isEdgeDisjointFamily_iff_disjoint_edges]
      have h1d := isEdgeDisjointFamily_iff_disjoint_edges.mp hM_step.2
      have h2d := isEdgeDisjointFamily_iff_disjoint_edges.mp hM_rest.2
      intro T₁ h₁ T₂ h₂ hne
      rcases mem_union.mp (mem_coe.mp h₁) with h₁s | h₁r <;> rcases mem_union.mp (mem_coe.mp h₂) with h₂s | h₂r
      · exact h1d h₁s h₂s hne
      · exact Finset.disjoint_left.mpr fun e he1 he2 ↦
          (mem_sdiff.mp (hM_step_edges T₁ h₁s he1)).2 (hM_rest_edges T₂ h₂r he2)
      · exact Finset.disjoint_left.mpr fun e he1 he2 ↦
          (mem_sdiff.mp (hM_step_edges T₂ h₂s he2)).2 (hM_rest_edges T₁ h₁r he1)
      · exact h2d h₁r h₂r hne
    · rw [Finset.card_union_of_disjoint hdisj_MR, Nat.cast_add]
      have hpow_k1 : (1 / 3 : ℝ) * (1 - η) ^ k * (1 - η) = (1 / 3) * (1 - η) ^ (k + 1) := by rw [pow_succ]; ring
      have hsum_k1 : 48 * μ / (η ^ 4 * (γ * D)) +
          ∑ j ∈ Finset.range k, 48 * μ / (η ^ 4 * (γ ^ (j + 1) * (γ * D))) =
          ∑ j ∈ Finset.range (k + 1), 48 * μ / (η ^ 4 * (γ ^ (j + 1) * D)) := by
        rw [Finset.sum_range_succ', add_comm (∑ _ ∈ _, _)]; congr 1
        · rw [zero_add, pow_one]
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [show γ ^ (j + 1 + 1) * D = γ ^ (j + 1) * (γ * D) by rw [pow_succ]; ring]
      have hsum_mul : (48 * μ / (η ^ 4 * (γ * D))) * (H.edgeFinset.card : ℝ) +
          (∑ j ∈ Finset.range k, 48 * μ / (η ^ 4 * (γ ^ (j + 1) * (γ * D)))) * (H.edgeFinset.card : ℝ) =
          (∑ j ∈ Finset.range (k + 1), 48 * μ / (η ^ 4 * (γ ^ (j + 1) * D))) * (H.edgeFinset.card : ℝ) := by
        rw [← add_mul, hsum_k1]
      dsimp only [γ] at hrest_ineq hsum_mul
      rw [hpow_k1] at hstep_ineq
      change _ ≤ (M_step.card : ℝ) + (M_rest.card : ℝ); linarith

lemma one_add_mul_le_pow_nat {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hm := mul_le_mul_of_nonneg_right (one_add_mul_le_pow_nat hx n) (by linarith : 0 ≤ 1 + x)
    have hid : (1 + (n : ℝ) * x) * (1 + x) = 1 + ((n : ℝ) + 1) * x + (n : ℝ) * x ^ 2 := by ring
    linarith [hm, hid, mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
lemma pow_le_pow_of_le_one_nat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {j R : ℕ} (hj : j ≤ R) : x ^ R ≤ x ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hx0 j) (pow_le_one₀ hx0 hx1)
/-- **Small-Weight Fractional Triangle Nibble Theorem**: Any `μ`-small fractional triangle packing
`w₀` yields an integral edge-disjoint triangle packing `M` of size `≥ fractionalWeight w₀ - δ |E(H)|`. -/
theorem small_weight_nibble_packing {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj] (w₀ : Finset V → ℝ≥0),
      IsFractionalTrianglePacking H w₀ → (∀ T : Finset V, (w₀ T : ℝ) ≤ μ) →
      ∃ M : Finset (Finset V), IsTrianglePacking H M ∧
        fractionalWeight w₀ - δ * (H.edgeFinset.card : ℝ) ≤ (M.card : ℝ) := by
  let η : ℝ := δ / 8; have hη0 : 0 < η := by positivity
  have hη8 : η ≤ 1 / 8 := by dsimp only [η]; linarith
  let R : ℕ := ⌈4 / (δ * η)⌉₊; let γ : ℝ := (1 - η) ^ 2 * (1 + η ^ 2)
  have hγ0 : 0 < γ := by
    dsimp only [γ]; exact mul_pos (pow_pos (by linarith) 2) (by positivity)
  have hγ1 : γ ≤ 1 := by
    dsimp only [γ]
    have hid : 1 - (1 - η) ^ 2 * (1 + η ^ 2) = 2 * η * (1 - η) + η ^ 3 * (2 - η) := by ring
    have hp1 : 0 ≤ 2 * η * (1 - η) := mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ η ^ 3 * (2 - η) := mul_nonneg (pow_nonneg hη0.le 3) (by linarith)
    linarith
  let μ : ℝ := min (η * γ ^ R / 4) (δ * η ^ 4 * γ ^ R / (192 * ((R : ℝ) + 1)))
  have hμ0 : 0 < μ := lt_min (by positivity) (by positivity)
  refine ⟨μ, hμ0, fun {V} _ _ H _ w₀ hw₀ hw₀_max ↦ ?_⟩
  have hdeg0 : ∀ e ∈ H.edgeFinset,
      ∑ T ∈ incTriangles (activeTriangles H H.edgeFinset) e, (w₀ T : ℝ) ≤ 1 := fun e _ ↦ by
    unfold incTriangles
    refine (show ∑ T ∈ (activeTriangles H H.edgeFinset).filter (e ∈ triangleEdges ·), (w₀ T : ℝ) ≤
      (edgeLoad w₀ e : ℝ) by
        unfold edgeLoad; rw [NNReal.coe_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun T ↦ (w₀ T : ℝ))
          (fun T hT ↦ mem_filter.mpr ⟨mem_univ T, (mem_filter.mp hT).2⟩)
          fun _ _ _ ↦ NNReal.coe_nonneg _).trans (NNReal.coe_le_coe.mpr (hw₀.2 e))
  have hsmall_R : ∀ j < R, η * μ / (γ ^ j * 1) ≤ η ^ 2 / 4 := fun j hj ↦ by
    rw [mul_one, div_le_iff₀ (pow_pos hγ0 j)]
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left _ _ : μ ≤ η * γ ^ R / 4) hη0.le
    have hm2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one_nat hγ0.le hγ1 hj.le)
      (by positivity : 0 ≤ η ^ 2 / 4)
    linarith [show η * (η * γ ^ R / 4) = (η ^ 2 / 4) * γ ^ R by ring]
  obtain ⟨M, hM_pack, _, hM_ineq⟩ :=
    nibble_iter H w₀ hμ0 hw₀_max hη0 hη8 R Subset.rfl zero_lt_one hdeg0 hsmall_R
  refine ⟨M, hM_pack, ?_⟩
  have hW0_eq : survivingWeight H w₀ H.edgeFinset = fractionalWeight w₀ := by
    unfold survivingWeight fractionalWeight
    refine Finset.sum_subset (subset_univ _) fun T _ hnot ↦ ?_
    by_contra hne
    have hcl : H.IsNClique 3 T := hw₀.1 T (fun h0 ↦ hne (by simp [h0]))
    exact hnot (mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hcl, triangleEdges_subset_edgeFinset hcl.isClique⟩)
  have hpowR_le : (1 / 3 : ℝ) * (1 - η) ^ R ≤ δ / 4 := by
    have h1m : 1 - η ≤ 1 / (1 + η) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hp1 : (1 - η) ^ R ≤ ((1 + η) ^ R)⁻¹ := by
      simpa [one_div_pow] using pow_le_pow_left₀ (by linarith) h1m R
    have hRη : 4 / δ ≤ (R : ℝ) * η := by
      have h1 : 4 / (δ * η) ≤ (R : ℝ) := Nat.le_ceil _
      have h2 := mul_le_mul_of_nonneg_right h1 hη0.le
      linarith [show 4 / (δ * η) * η = 4 / δ by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hη0.ne']]
    have hp2 : (1 + (R : ℝ) * η)⁻¹ ≤ δ / 4 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      linarith [show (δ / 4)⁻¹ = 4 / δ by field_simp]
    linarith [inv_anti₀ (by positivity) (one_add_mul_le_pow_nat hη0.le R)]
  have herr_sum_le : (∑ j ∈ Finset.range R, 48 * μ / (η ^ 4 * (γ ^ (j + 1) * 1))) ≤ δ / 4 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ δ / (4 * ((R : ℝ) + 1))) fun j hj ↦ ?_).trans ?_
    · rw [mul_one, div_le_iff₀ (by positivity)]
      have h1 : 48 * μ ≤ 48 * (δ * η ^ 4 * γ ^ R / (192 * ((R : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 48)
      have h2 : 48 * (δ * η ^ 4 * γ ^ R / (192 * ((R : ℝ) + 1))) =
          (δ / (4 * ((R : ℝ) + 1))) * (η ^ 4 * γ ^ R) := by
        have : (R : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one_nat hγ0.le hγ1 (show j + 1 ≤ R from mem_range.mp hj))
        (by positivity : 0 ≤ (δ / (4 * ((R : ℝ) + 1))) * η ^ 4)
      linarith [show (δ / (4 * ((R : ℝ) + 1))) * η ^ 4 * γ ^ (j + 1) =
        (δ / (4 * ((R : ℝ) + 1))) * (η ^ 4 * γ ^ (j + 1)) by ring,
        show (δ / (4 * ((R : ℝ) + 1))) * η ^ 4 * γ ^ R =
          (δ / (4 * ((R : ℝ) + 1))) * (η ^ 4 * γ ^ R) by ring]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [hW0_eq, div_one, show 1 - 4 * η = 1 - δ / 2 by dsimp only [η]; ring] at hM_ineq
  have hfw_le_e : fractionalWeight w₀ ≤ (H.edgeFinset.card : ℝ) := by
    linarith [hw₀.three_mul_weight_le_card_edgeFinset, fractionalWeight_nonneg w₀]
  nlinarith [mul_le_mul_of_nonneg_right hpowR_le (Nat.cast_nonneg H.edgeFinset.card),
    mul_le_mul_of_nonneg_right herr_sum_le (Nat.cast_nonneg H.edgeFinset.card)]

end MultiRoundNibble

/-- **Theorem 2.1 of Gruslys–Letzter (`thm_haxell_rodl`; Haxell & Rödl 2001, Theorem 1 for $K_3$)**:
For every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that every graph $H$ on
$n \ge N_0$ vertices satisfies $\nu^*(H) - \nu(H) \le \varepsilon n^2$. -/
theorem thm_haxell_rodl :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        nuStar H - (maxTrianglePacking H : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 2)
  obtain ⟨μ, hμ0, hnibble⟩ := small_weight_nibble_packing hε'0 hε'1
  obtain ⟨N₀, _, hspread⟩ := exists_small_weight_fractionalPacking hε'0 hε'1 hμ0
  refine ⟨N₀, fun n hn H _ ↦ ?_⟩
  have hnu_le : nuStar H ≤ (maxTrianglePacking H : ℝ) + ε' * (n : ℝ) ^ 2 := by
    unfold nuStar; refine csSup_le (fractionalPackingWeights_nonempty H) ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w_sp, hw_sp, hw_sp_max, hw_sp_wt⟩ := hspread n hn H w hw
    obtain ⟨M, hM_pack, hM_card⟩ := hnibble H w_sp hw_sp hw_sp_max
    have hM_le_max : (M.card : ℝ) ≤ (maxTrianglePacking H : ℝ) := Nat.cast_le.mpr hM_pack.card_le
    have hedge_half : (H.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      linarith [two_mul_card_edgeFinset_le_sq H]
    nlinarith [mul_le_mul_of_nonneg_left hedge_half hε'0.le]
  linarith [mul_le_mul_of_nonneg_right hε'_le (sq_nonneg (n : ℝ))]

end Erdos76
