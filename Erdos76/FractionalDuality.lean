module

public import Erdos76.Definitions
public import Mathlib.Data.Fin.SuccPred

/-!
# Fractional Triangle Packings, LP Duality, and Keevash–Sudakov Averaging

Formalizes the linear-programming and inductive-averaging foundations of Gruslys and Letzter
(`arXiv:2008.05311`, Section 2.1 & Section 2.3):

1. **Integral-to-Fractional Embedding (`maxTrianglePacking_le_nuStar`,
   `three_mul_maxPackingNumber_le_fpack`)**: Every edge-disjoint triangle packing induces a
   `{0, 1}`-valued fractional triangle packing of equal cardinality.
2. **Edge-Load Double Counting (`fractionalEdgeSize_eq_three_mul_weight`)**: For every weight
   function supported on 3-element subsets, $\sum_e \omega(e) = 3 \sum_T \omega(T)$.
3. **Fractional Triangle Covers & Weak LP Duality (`weak_lp_duality`,
   `three_mul_nuStar_le_card_edgeFinset`)**: Every fractional triangle packing weight is bounded
   above by every fractional triangle cover weight; in particular $3 \nu^*(H) \le |E(H)|$.
4. **Convex Combinations (`IsFractionalTrianglePacking.convex_comb`)**: Convex combinations of
   fractional triangle packings remain fractional triangle packings.
5. **Keevash–Sudakov / Gruslys–Letzter Averaging (`nuStar_averaging`, `fpack_averaging`,
   `exists_deleteVertex_fpack_density_le` — Observation 2.5)**:
   $$\operatorname{pack}(G) \ge \frac{1}{n - 1} \sum_{u \in V(G)} \operatorname{pack}(G \setminus \{u\})$$
   and its normalized density-descent consequence on $K_{n+1} \to K_n$.

Every theorem in this module is proved unconditionally with **0 `sorry`s**.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. Edge-Load Double Counting & Integral-to-Fractional Embedding -/

section BasicFractional

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-counting identity: $\sum_{e} \omega(e) = 3 \sum_{T} \omega(T)$ whenever $\omega$ is
supported on 3-element vertex sets. -/
theorem fractionalEdgeSize_eq_three_mul_weight {w : Finset V → ℝ≥0}
    (hcard : ∀ T : Finset V, w T ≠ 0 → T.card = 3) :
    fractionalEdgeSize w = 3 * fractionalWeight w := by
  unfold fractionalEdgeSize fractionalWeight edgeLoad
  simp_rw [NNReal.coe_sum, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp_rw [← Finset.sum_filter]
  by_cases hw : w T = 0
  · simp [hw]
  · have hc3 : (triangleEdges T).card = 3 := triangleEdges_card_of_card_three (hcard T hw)
    have hfilt : (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ e ∈ triangleEdges T) =
        triangleEdges T := by
      ext e
      simp
    rw [hfilt, Finset.sum_const, hc3, nsmul_eq_mul]
    ring

lemma IsFractionalTrianglePacking.fractionalEdgeSize_eq
    {H : SimpleGraph V} {w : Finset V → ℝ≥0} (hw : IsFractionalTrianglePacking H w) :
    fractionalEdgeSize w = 3 * fractionalWeight w :=
  fractionalEdgeSize_eq_three_mul_weight fun T hT ↦ (hw.1 T hT).card_eq

/-- Indicator `{0, 1}`-weight associated to an integral triangle packing `P`. -/
def indicatorPacking (P : Finset (Finset V)) : Finset V → ℝ≥0 :=
  fun T ↦ if T ∈ P then 1 else 0

lemma IsTrianglePacking.isFractionalTrianglePacking
    {H : SimpleGraph V} {P : Finset (Finset V)} (hP : IsTrianglePacking H P) :
    IsFractionalTrianglePacking H (indicatorPacking P) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    by_cases hmem : T ∈ P
    · exact hP.1 T hmem
    · simp [indicatorPacking, hmem] at hT
  · intro e
    unfold edgeLoad indicatorPacking
    rw [← Finset.sum_filter]
    let S := ((Finset.univ : Finset (Finset V)).filter (fun T ↦ e ∈ triangleEdges T)).filter
      (fun T ↦ T ∈ P)
    have hsub : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun T₁ h₁ T₂ h₂ ↦ ?_
      simp only [S, mem_filter, mem_univ, true_and] at h₁ h₂
      by_contra hne
      have hdisj := card_inter_le_one_iff_disjoint_triangleEdges.mp (hP.2 h₁.2 h₂.2 hne)
      exact Finset.disjoint_left.mp hdisj h₁.1 h₂.1
    calc
      (∑ _T ∈ S, (1 : ℝ≥0)) = (S.card : ℝ≥0) := by simp
      _ ≤ 1 := by exact_mod_cast hsub

lemma fractionalWeight_indicatorPacking (P : Finset (Finset V)) :
    fractionalWeight (indicatorPacking P) = (P.card : ℝ) := by
  unfold fractionalWeight indicatorPacking
  have hite : ∀ T : Finset V,
      (((if T ∈ P then (1 : ℝ≥0) else 0) : ℝ≥0) : ℝ) = if T ∈ P then (1 : ℝ) else 0 := by
    intro T; split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- Every integral triangle packing has size at most $\nu^*(H)$: $\nu(H) \le \nu^*(H)$. -/
theorem maxTrianglePacking_le_nuStar (H : SimpleGraph V) [DecidableRel H.Adj] :
    (maxTrianglePacking H : ℝ) ≤ nuStar H := by
  obtain ⟨P, hP, hcard⟩ := exists_maxTrianglePacking H
  rw [← hcard, ← fractionalWeight_indicatorPacking P]
  exact hP.isFractionalTrianglePacking.fractionalWeight_le_nuStar

/-- Three times the maximum monochromatic edge-disjoint triangle packing size is at most
$\operatorname{pack}(G)$. -/
theorem three_mul_maxPackingNumber_le_fpack (G : SimpleGraph V) [DecidableRel G.Adj] :
    3 * (maxPackingNumber G : ℝ) ≤ fpack G := by
  rw [maxPackingNumber_eq_add, Nat.cast_add]
  unfold fpack
  have hR := maxTrianglePacking_le_nuStar G
  have hB := maxTrianglePacking_le_nuStar Gᶜ
  linarith

end BasicFractional

/-! ### 2. Fractional Triangle Covers & Weak LP Duality -/

section WeakDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `y : Sym2 V → ℝ≥0` is a fractional triangle cover of `H` (the LP dual to fractional triangle
packing) if every 3-clique of `H` has edge-weight sum at least `1`. -/
def IsFractionalTriangleCover (H : SimpleGraph V) (y : Sym2 V → ℝ≥0) : Prop :=
  ∀ T : Finset V, H.IsNClique 3 T → 1 ≤ ∑ e ∈ triangleEdges T, y e

/-- Total dual weight of a fractional triangle cover. -/
def fractionalCoverWeight (y : Sym2 V → ℝ≥0) : ℝ :=
  ∑ e : Sym2 V, (y e : ℝ)

/-- **Weak LP Duality**: Every fractional triangle packing `w` and fractional triangle cover `y`
satisfy $\sum_T w(T) \le \sum_e y(e)$. -/
theorem weak_lp_duality {H : SimpleGraph V} {w : Finset V → ℝ≥0} {y : Sym2 V → ℝ≥0}
    (hw : IsFractionalTrianglePacking H w) (hy : IsFractionalTriangleCover H y) :
    fractionalWeight w ≤ fractionalCoverWeight y := by
  suffices hnn : ∑ T : Finset V, w T ≤ ∑ e : Sym2 V, y e by
    unfold fractionalWeight fractionalCoverWeight
    exact_mod_cast hnn
  calc
    ∑ T : Finset V, w T
      ≤ ∑ T : Finset V, w T * (∑ e ∈ triangleEdges T, y e) := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        by_cases h0 : w T = 0
        · simp [h0]
        · calc
            w T = w T * 1 := (mul_one _).symm
            _ ≤ w T * ∑ e ∈ triangleEdges T, y e :=
                mul_le_mul_of_nonneg_left (hy T (hw.1 T h0)) zero_le
    _ = ∑ T : Finset V, ∑ e ∈ triangleEdges T, w T * y e := by
        refine Finset.sum_congr rfl fun T _ ↦ Finset.mul_sum _ _ _
    _ = ∑ T : Finset V, ∑ e : Sym2 V, (if e ∈ triangleEdges T then w T * y e else 0) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← Finset.sum_filter]
        have hEq : (Finset.univ : Finset (Sym2 V)).filter (· ∈ triangleEdges T) =
            triangleEdges T := by ext e; simp
        rw [hEq]
    _ = ∑ e : Sym2 V, ∑ T : Finset V, (if e ∈ triangleEdges T then w T * y e else 0) :=
        Finset.sum_comm
    _ = ∑ e : Sym2 V, (edgeLoad w e) * y e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        unfold edgeLoad
        rw [Finset.sum_mul, ← Finset.sum_filter]
    _ ≤ ∑ e : Sym2 V, y e := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        calc
          edgeLoad w e * y e ≤ 1 * y e := mul_le_mul_of_nonneg_right (hw.2 e) zero_le
          _ = y e := one_mul _

theorem nuStar_le_fractionalCoverWeight {H : SimpleGraph V} {y : Sym2 V → ℝ≥0}
    (hy : IsFractionalTriangleCover H y) :
    nuStar H ≤ fractionalCoverWeight y := by
  unfold nuStar
  refine csSup_le (fractionalPackingWeights_nonempty H) ?_
  rintro x ⟨w, hw, rfl⟩
  exact weak_lp_duality hw hy

/-- For every fractional triangle packing `w` in `H`, $3 \sum_T w(T) \le |E(H)|$. -/
theorem IsFractionalTrianglePacking.three_mul_weight_le_card_edgeFinset
    {H : SimpleGraph V} [DecidableRel H.Adj] {w : Finset V → ℝ≥0}
    (hw : IsFractionalTrianglePacking H w) :
    3 * fractionalWeight w ≤ (H.edgeFinset.card : ℝ) := by
  rw [← hw.fractionalEdgeSize_eq]
  unfold fractionalEdgeSize
  have hsplit : ∑ e : Sym2 V, (edgeLoad w e : ℝ) =
      ∑ e ∈ H.edgeFinset, (edgeLoad w e : ℝ) := by
    symm
    refine Finset.sum_subset (subset_univ _) fun e _ hnot ↦ ?_
    rw [mem_edgeFinset] at hnot
    simp [edgeLoad_eq_zero_of_not_mem_edgeSet hw.1 hnot]
  rw [hsplit]
  calc
    ∑ e ∈ H.edgeFinset, (edgeLoad w e : ℝ)
      ≤ ∑ _e ∈ H.edgeFinset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        exact_mod_cast hw.2 e
    _ = (H.edgeFinset.card : ℝ) := by simp

/-- Universal edge-count upper bound on $\nu^*(H)$: $3 \nu^*(H) \le |E(H)|$. -/
theorem three_mul_nuStar_le_card_edgeFinset (H : SimpleGraph V) [DecidableRel H.Adj] :
    3 * nuStar H ≤ (H.edgeFinset.card : ℝ) := by
  have hle : nuStar H ≤ (H.edgeFinset.card : ℝ) / 3 := by
    unfold nuStar
    refine csSup_le (fractionalPackingWeights_nonempty H) ?_
    rintro x ⟨w, hw, rfl⟩
    have h3 := hw.three_mul_weight_le_card_edgeFinset
    linarith
  linarith

end WeakDuality

/-! ### 3. Convex Combinations of Fractional Packings -/

section ConvexCombinations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any sub-convex combination ($\sum_i \alpha_i \le 1$, $\alpha_i \ge 0$) of fractional triangle
packings in `H` is a fractional triangle packing in `H`. -/
theorem IsFractionalTrianglePacking.convex_comb {ι : Type*} (s : Finset ι)
    (α : ι → ℝ≥0) (w : ι → Finset V → ℝ≥0) {H : SimpleGraph V}
    (hα : ∑ i ∈ s, α i ≤ 1)
    (hw : ∀ i ∈ s, IsFractionalTrianglePacking H (w i)) :
    IsFractionalTrianglePacking H (fun T ↦ ∑ i ∈ s, α i * w i T) := by
  refine ⟨?_, ?_⟩
  · intro T hne
    obtain ⟨i, his, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hwi : w i T ≠ 0 := right_ne_zero_of_mul hi_ne
    exact (hw i his).1 T hwi
  · intro e
    unfold edgeLoad
    calc
      ∑ T : Finset V with e ∈ triangleEdges T, ∑ i ∈ s, α i * w i T
        = ∑ i ∈ s, α i * (∑ T : Finset V with e ∈ triangleEdges T, w i T) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ s, α i * 1 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hw i hi).2 e) zero_le
      _ = ∑ i ∈ s, α i := by simp
      _ ≤ 1 := hα

end ConvexCombinations

/-! ### 4. Vertex Deletion & Keevash–Sudakov / Gruslys–Letzter Averaging (Observation 2.5) -/

section Averaging

/-- Induced subgraph $G \setminus \{u\}$ on `Fin n` obtained by deleting vertex `u : Fin (n + 1)`
via the order embedding `u.succAboveEmb`. -/
def deleteVertex {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1)) :
    SimpleGraph (Fin n) :=
  G.comap u.succAboveEmb

instance instDecidableRelDeleteVertex {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (u : Fin (n + 1)) :
    DecidableRel (deleteVertex G u).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (G.Adj (u.succAbove i) (u.succAbove j)))

lemma deleteVertex_compl {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1)) :
    deleteVertex Gᶜ u = (deleteVertex G u)ᶜ := by
  ext i j
  simp only [deleteVertex, comap_adj, Fin.coe_succAboveEmb, compl_adj,
    (Fin.succAbove_right_injective).ne_iff]

/-- Preimage of `T : Finset (Fin (n + 1))` under `u.succAbove`. -/
def preimageSuccAbove {n : ℕ} (u : Fin (n + 1)) (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ u.succAbove i ∈ T)

lemma preimageSuccAbove_map {n : ℕ} (u : Fin (n + 1)) (S : Finset (Fin n)) :
    preimageSuccAbove u (S.map u.succAboveEmb) = S := by
  ext i
  simp [preimageSuccAbove, Fin.succAbove_right_injective.eq_iff]

lemma map_preimageSuccAbove_of_notMem {n : ℕ} {u : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hu : u ∉ T) :
    (preimageSuccAbove u T).map u.succAboveEmb = T := by
  ext x
  simp only [mem_map, preimageSuccAbove, mem_filter, mem_univ, true_and, Fin.coe_succAboveEmb]
  constructor
  · rintro ⟨i, hiT, rfl⟩
    exact hiT
  · intro hxT
    have hne : x ≠ u := fun h ↦ hu (h ▸ hxT)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨i, hxT, rfl⟩

lemma notMem_map_succAbove {n : ℕ} (u : Fin (n + 1)) (S : Finset (Fin n)) :
    u ∉ S.map u.succAboveEmb := by
  simp only [mem_map, Fin.coe_succAboveEmb, not_exists, not_and]
  intro i _
  exact Fin.succAbove_ne u i

/-- Pushforward of a fractional triangle packing `w₀` on $H \setminus \{u\}$ to $H$. -/
def liftPacking {n : ℕ} (u : Fin (n + 1)) (w₀ : Finset (Fin n) → ℝ≥0) :
    Finset (Fin (n + 1)) → ℝ≥0 :=
  fun T ↦ if u ∈ T then 0 else w₀ (preimageSuccAbove u T)

lemma liftPacking_map {n : ℕ} (u : Fin (n + 1)) (w₀ : Finset (Fin n) → ℝ≥0)
    (S : Finset (Fin n)) :
    liftPacking u w₀ (S.map u.succAboveEmb) = w₀ S := by
  unfold liftPacking
  have hnot := notMem_map_succAbove u S
  simp only [hnot, ↓reduceIte, preimageSuccAbove_map]

lemma fractionalWeight_liftPacking {n : ℕ} (u : Fin (n + 1)) (w₀ : Finset (Fin n) → ℝ≥0) :
    fractionalWeight (liftPacking u w₀) = fractionalWeight w₀ := by
  unfold fractionalWeight
  have hsplit :
      ∑ T : Finset (Fin (n + 1)), (liftPacking u w₀ T : ℝ) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦ u ∉ T),
          (w₀ (preimageSuccAbove u T) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin (n + 1)) ↦ u ∈ T)]
    have hzero : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦ u ∈ T),
        (liftPacking u w₀ T : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [mem_filter] at hT
      simp [liftPacking, hT.2]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [mem_filter] at hT
    simp [liftPacking, hT.2]
  rw [hsplit]
  symm
  refine Finset.sum_bij
    (fun (S : Finset (Fin n)) _ ↦ S.map u.succAboveEmb)
    (fun S _ ↦ mem_filter.mpr ⟨mem_univ _, notMem_map_succAbove u S⟩)
    (fun S₁ _ S₂ _ h ↦ Finset.map_injective u.succAboveEmb h)
    (fun T hT ↦ ⟨preimageSuccAbove u T, mem_univ _,
      map_preimageSuccAbove_of_notMem (mem_filter.mp hT).2⟩)
    (fun S _ ↦ by rw [preimageSuccAbove_map])

lemma edgeLoad_liftPacking_incident_eq_zero {n : ℕ} (u v : Fin (n + 1))
    (w₀ : Finset (Fin n) → ℝ≥0) :
    edgeLoad (liftPacking u w₀) s(u, v) = 0 := by
  unfold edgeLoad
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  rw [mem_filter, mem_triangleEdges_iff] at hT
  simp [liftPacking, hT.2.2.1]

lemma edgeLoad_liftPacking_succAbove {n : ℕ} (u : Fin (n + 1))
    (w₀ : Finset (Fin n) → ℝ≥0) (i j : Fin n) :
    edgeLoad (liftPacking u w₀) s(u.succAbove i, u.succAbove j) = edgeLoad w₀ s(i, j) := by
  by_cases hij : i = j
  · subst hij
    unfold edgeLoad
    have h1 : (Finset.univ : Finset (Finset (Fin (n + 1)))).filter
        (fun T ↦ s(u.succAbove i, u.succAbove i) ∈ triangleEdges T) = ∅ := by
      ext T; simp
    have h2 : (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S ↦ s(i, i) ∈ triangleEdges S) = ∅ := by
      ext S; simp
    rw [h1, h2]
    simp
  · unfold edgeLoad
    have hzero :
        ∑ T : Finset (Fin (n + 1)) with s(u.succAbove i, u.succAbove j) ∈ triangleEdges T,
          liftPacking u w₀ T =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦
            u ∉ T ∧ s(u.succAbove i, u.succAbove j) ∈ triangleEdges T),
          w₀ (preimageSuccAbove u T) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦
          s(u.succAbove i, u.succAbove j) ∈ triangleEdges T))
        (fun T ↦ u ∈ T)]
      have h0 : ∑ T ∈ (Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦
            s(u.succAbove i, u.succAbove j) ∈ triangleEdges T)).filter (fun T ↦ u ∈ T),
          liftPacking u w₀ T = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [mem_filter] at hT
        simp [liftPacking, hT.2]
      rw [h0, zero_add]
      have hfiltEq :
          (Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦
            s(u.succAbove i, u.succAbove j) ∈ triangleEdges T)).filter (fun T ↦ u ∉ T) =
          Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦
            u ∉ T ∧ s(u.succAbove i, u.succAbove j) ∈ triangleEdges T) := by
        ext T; simp [and_comm]
      rw [hfiltEq]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [mem_filter] at hT
      simp [liftPacking, hT.2.1]
    rw [hzero]
    symm
    refine Finset.sum_bij
      (fun (S : Finset (Fin n)) _ ↦ S.map u.succAboveEmb)
      (fun S hS ↦ ?_)
      (fun S₁ _ S₂ _ h ↦ Finset.map_injective u.succAboveEmb h)
      (fun T hT ↦ ?_)
      (fun S _ ↦ by rw [preimageSuccAbove_map])
    · rw [mem_filter] at hS ⊢
      rw [mem_triangleEdges_iff] at hS
      refine ⟨mem_univ _, notMem_map_succAbove u S, ?_⟩
      rw [mem_triangleEdges_iff]
      exact ⟨Fin.succAbove_right_injective.ne hij,
        mem_map_of_mem _ hS.2.2.1, mem_map_of_mem _ hS.2.2.2⟩
    · rw [mem_filter] at hT
      refine ⟨preimageSuccAbove u T, ?_, map_preimageSuccAbove_of_notMem hT.2.1⟩
      rw [mem_filter, mem_triangleEdges_iff]
      have hedge := mem_triangleEdges_iff.mp hT.2.2
      exact ⟨mem_univ _, hij,
        mem_filter.mpr ⟨mem_univ _, hedge.2.1⟩,
        mem_filter.mpr ⟨mem_univ _, hedge.2.2⟩⟩

lemma IsFractionalTrianglePacking.lift {n : ℕ} {H : SimpleGraph (Fin (n + 1))}
    (u : Fin (n + 1)) {w₀ : Finset (Fin n) → ℝ≥0}
    (hw₀ : IsFractionalTrianglePacking (deleteVertex H u) w₀) :
    IsFractionalTrianglePacking H (liftPacking u w₀) := by
  refine ⟨?_, ?_⟩
  · intro T hne
    unfold liftPacking at hne
    by_cases hu : u ∈ T
    · simp [hu] at hne
    · simp only [hu, ↓reduceIte] at hne
      have hcl := hw₀.1 (preimageSuccAbove u T) hne
      rw [← map_preimageSuccAbove_of_notMem hu]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_map, Fin.coe_succAboveEmb, Set.mem_image, mem_coe] at hx hy
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := hy
        have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
        exact hcl.isClique hi hj hij
      · rw [card_map, hcl.card_eq]
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hux : x = u
      · subst hux
        rw [edgeLoad_liftPacking_incident_eq_zero]
        exact zero_le
      · by_cases huy : y = u
        · subst huy
          rw [Sym2.eq_swap, edgeLoad_liftPacking_incident_eq_zero]
          exact zero_le
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hux
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq huy
          rw [edgeLoad_liftPacking_succAbove]
          exact hw₀.2 s(i, j)

/-- Averaged fractional triangle packing $\frac{1}{n - 1} \sum_u \mathrm{lift}_u(w_u)$ on
`H : SimpleGraph (Fin (n + 1))` for $n \ge 2$. -/
noncomputable def averagedLiftPacking {n : ℕ}
    (w : Fin (n + 1) → Finset (Fin n) → ℝ≥0) : Finset (Fin (n + 1)) → ℝ≥0 :=
  fun T ↦ ((1 : ℝ≥0) / ((n - 1 : ℕ) : ℝ≥0)) * ∑ u : Fin (n + 1), liftPacking u (w u) T

lemma isFractionalTrianglePacking_averagedLiftPacking {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph (Fin (n + 1))}
    {w : Fin (n + 1) → Finset (Fin n) → ℝ≥0}
    (hw : ∀ u : Fin (n + 1), IsFractionalTrianglePacking (deleteVertex H u) (w u)) :
    IsFractionalTrianglePacking H (averagedLiftPacking w) := by
  refine ⟨?_, ?_⟩
  · intro T hne
    unfold averagedLiftPacking at hne
    have hsum_ne : ∑ u : Fin (n + 1), liftPacking u (w u) T ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨u, _, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact ((hw u).lift u).1 T hu_ne
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hxy : x = y
      · subst hxy
        have h0 : edgeLoad (averagedLiftPacking w) s(x, x) = 0 := by
          unfold edgeLoad
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          rw [mem_filter] at hT
          simp at hT
        simp [h0]
      · have hex : edgeLoad (averagedLiftPacking w) s(x, y) =
            ((1 : ℝ≥0) / ((n - 1 : ℕ) : ℝ≥0)) *
              ∑ u : Fin (n + 1), edgeLoad (liftPacking u (w u)) s(x, y) := by
          unfold edgeLoad averagedLiftPacking
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
        rw [hex]
        let S := ((Finset.univ : Finset (Fin (n + 1))).erase x).erase y
        have hcardS : S.card = n - 1 := by
          have hy : y ∈ (Finset.univ : Finset (Fin (n + 1))).erase x :=
            mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩
          rw [card_erase_of_mem hy, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
          omega
        have hsumS : ∑ u : Fin (n + 1), edgeLoad (liftPacking u (w u)) s(x, y) =
            ∑ u ∈ S, edgeLoad (liftPacking u (w u)) s(x, y) := by
          symm
          refine Finset.sum_subset (subset_univ _) fun u _ hnot ↦ ?_
          by_cases hux : u = x
          · subst hux
            exact edgeLoad_liftPacking_incident_eq_zero u y (w u)
          · have huy : u = y := by
              by_contra hney
              exact hnot (mem_erase.mpr ⟨hney, mem_erase.mpr ⟨hux, mem_univ u⟩⟩)
            subst huy
            rw [Sym2.eq_swap]
            exact edgeLoad_liftPacking_incident_eq_zero u x (w u)
        rw [hsumS]
        have hpos : (0 : ℝ≥0) < ((n - 1 : ℕ) : ℝ≥0) := by
          exact_mod_cast (show 0 < n - 1 by omega)
        calc
          ((1 : ℝ≥0) / ((n - 1 : ℕ) : ℝ≥0)) *
              ∑ u ∈ S, edgeLoad (liftPacking u (w u)) s(x, y)
            ≤ ((1 : ℝ≥0) / ((n - 1 : ℕ) : ℝ≥0)) * ∑ _u ∈ S, (1 : ℝ≥0) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              refine Finset.sum_le_sum fun u _ ↦ ((hw u).lift u).2 s(x, y)
          _ = ((1 : ℝ≥0) / ((n - 1 : ℕ) : ℝ≥0)) * ((n - 1 : ℕ) : ℝ≥0) := by
              simp [hcardS]
          _ = 1 := one_div_mul_cancel hpos.ne'

lemma fractionalWeight_averagedLiftPacking {n : ℕ}
    (w : Fin (n + 1) → Finset (Fin n) → ℝ≥0) :
    fractionalWeight (averagedLiftPacking w) =
      ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) * ∑ u : Fin (n + 1), fractionalWeight (w u) := by
  unfold fractionalWeight averagedLiftPacking
  simp_rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, NNReal.coe_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact fractionalWeight_liftPacking u (w u)

/-- **Keevash–Sudakov Fractional Averaging Lemma** ($\nu^*$ form):
For $n \ge 2$ and any graph `H : SimpleGraph (Fin (n + 1))`,
$\sum_{u \in V} \nu^*(H \setminus \{u\}) \le (n - 1) \, \nu^*(H)$. -/
theorem nuStar_averaging {n : ℕ} (hn : 2 ≤ n) (H : SimpleGraph (Fin (n + 1))) :
    ∑ u : Fin (n + 1), nuStar (deleteVertex H u) ≤ ((n - 1 : ℕ) : ℝ) * nuStar H := by
  by_contra! hgt
  set δ := (∑ u : Fin (n + 1), nuStar (deleteVertex H u) - ((n - 1 : ℕ) : ℝ) * nuStar H) /
      (2 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by
    apply div_pos <;> linarith
  have hex : ∀ u : Fin (n + 1), ∃ w₀ : Finset (Fin n) → ℝ≥0,
      IsFractionalTrianglePacking (deleteVertex H u) w₀ ∧
      nuStar (deleteVertex H u) - δ < fractionalWeight w₀ := by
    intro u
    have hlt : nuStar (deleteVertex H u) - δ < nuStar (deleteVertex H u) := by linarith
    obtain ⟨x, ⟨w₀, hw₀, rfl⟩, hwx⟩ :=
      exists_lt_of_lt_csSup (fractionalPackingWeights_nonempty _) hlt
    exact ⟨w₀, hw₀, hwx⟩
  choose w hw hw_gt using hex
  have hpack := isFractionalTrianglePacking_averagedLiftPacking hn hw
  have hle := hpack.fractionalWeight_le_nuStar
  rw [fractionalWeight_averagedLiftPacking] at hle
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hmul : ∑ u : Fin (n + 1), fractionalWeight (w u) ≤ ((n - 1 : ℕ) : ℝ) * nuStar H := by
    have := mul_le_mul_of_nonneg_left hle hn1_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hn1_pos.ne', one_mul] at this
  have hsum_gt :
      ∑ u : Fin (n + 1), (nuStar (deleteVertex H u) - δ) <
        ∑ u : Fin (n + 1), fractionalWeight (w u) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hw_gt u
  have hsum_eq :
      ∑ u : Fin (n + 1), (nuStar (deleteVertex H u) - δ) =
        (∑ u : Fin (n + 1), nuStar (deleteVertex H u)) - ((n : ℝ) + 1) * δ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  rw [hsum_eq] at hsum_gt
  have h2 : ((n : ℝ) + 1) * δ =
      (∑ u : Fin (n + 1), nuStar (deleteVertex H u) - ((n - 1 : ℕ) : ℝ) * nuStar H) / 2 := by
    dsimp only [δ]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  linarith

/-- **Observation 2.5 of Gruslys–Letzter (`arXiv:2008.05311`)**:
For every $n \ge 2$ and every 2-coloring `G : SimpleGraph (Fin (n + 1))` of $K_{n+1}$,
$$\sum_{u \in V(G)} \operatorname{pack}(G \setminus \{u\}) \le (n - 1) \, \operatorname{pack}(G).$$ -/
theorem fpack_averaging {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin (n + 1))) :
    ∑ u : Fin (n + 1), fpack (deleteVertex G u) ≤ ((n - 1 : ℕ) : ℝ) * fpack G := by
  have hR := nuStar_averaging hn G
  have hB := nuStar_averaging hn Gᶜ
  have hEq : ∑ u : Fin (n + 1), fpack (deleteVertex G u) =
      3 * (∑ u : Fin (n + 1), nuStar (deleteVertex G u) +
           ∑ u : Fin (n + 1), nuStar (deleteVertex Gᶜ u)) := by
    unfold fpack
    rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [deleteVertex_compl]
  rw [hEq]
  unfold fpack
  linarith

/-- **Inductive Density-Descent Corollary** (Gruslys–Letzter Section 2.3):
If $n \ge 2$ and $\operatorname{pack}(G) \le \alpha \, n (n + 1)$ on $K_{n+1}$, then there exists a
vertex $u \in V(K_{n+1})$ whose deletion $H = G \setminus \{u\}$ on $K_n$ satisfies
$\operatorname{pack}(H) \le \alpha \, n (n - 1)$. -/
theorem exists_deleteVertex_fpack_density_le {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin (n + 1))) (α : ℝ)
    (hG : fpack G ≤ α * (n : ℝ) * ((n : ℝ) + 1)) :
    ∃ u : Fin (n + 1), fpack (deleteVertex G u) ≤ α * (n : ℝ) * ((n : ℝ) - 1) := by
  by_contra! hall
  have hsum_gt :
      ∑ _u : Fin (n + 1), (α * (n : ℝ) * ((n : ℝ) - 1)) <
        ∑ u : Fin (n + 1), fpack (deleteVertex G u) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hall u
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum_gt
  have hav := fpack_averaging hn G
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
  rw [hsub] at hav
  have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hbound : ((n : ℝ) - 1) * fpack G ≤ ((n : ℝ) - 1) * (α * (n : ℝ) * ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hG hn1_nonneg
  linarith

end Averaging

end Erdos76
