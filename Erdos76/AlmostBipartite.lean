module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Erdos76.UpperBound

/-!
# Almost-Bipartite Colorings & Inductive Step (`arXiv:2008.05311` Section 4 & Section 6 L725–L734)

Completely proves (`0` `sorry`s, `0` `native_decide`, standard axioms only, parameterized cleanly by
`NFourHyp`, the companion-paper statement `thm_n_four` from `arXiv:2008.05313`):

1. **Cyclic Interval Slicing & Weighted Almost-Complete Decompositions (`cyclic_interval_slicing`,
   `exists_blob_decomposition`, `exists_rational_blob_completion`)**.
2. **Part-Size Lower Bounds (`prop_min_four_applicable` — Proposition 4.1, `L470–L521`)**.
3. **Covering Intra-Part Blue Edges Avoiding a Cross Matching (`prop_cover_k_triangles` —
   Proposition 4.2, `L482–L616`)**.
4. **Extremal Lower Bound on Almost-Bipartite Graphs (`prop_almost_bip_extremal_bound_of_n_four` —
   Section 6 `L725–L734`)**.
5. **Inductive Bipartiteness Step (`lem_almost_bip_step_of_n_four` — Lemma 2.7, Section 4
   `L620–L709`)**.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

/-- Companion theorem hypothesis (`arXiv:2008.05313` Theorem 1.1 / `arXiv:2008.05311` Theorem 2.8):
every graph on $n \ge 7$ vertices with at least $\binom{n}{2} - (n - 4)$ edges admits a fractional
triangle decomposition ($3 \nu^*(H) = |E(H)|$). -/
def NFourHyp : Prop :=
  ∀ {n : ℕ}, 7 ≤ n → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    n.choose 2 - (n - 4) ≤ H.edgeFinset.card →
      3 * nuStar H = (H.edgeFinset.card : ℝ)

/-! ### 1. Arithmetic & Fractional Packing Helpers -/

lemma two_mul_choose_two : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := two_mul_choose_two (k + 1)
    have hs1 : k + 1 - 1 = k := by omega
    have hs2 : k + 2 - 1 = k + 1 := by omega
    rw [hs1] at ih
    rw [hs2, show (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 from
      Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    linarith

lemma two_mul_choose_two_real (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  rcases m with _ | m'
  · simp
  · have hm := two_mul_choose_two (m' + 1)
    have hc : ((2 * (m' + 1).choose 2 : ℕ) : ℝ) = (((m' + 1) * (m' + 1 - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hm
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hc
    simpa using hc

lemma add_choose_two_eq_sq_diff {a b n : ℕ} (hab : a + b = n) :
    (a.choose 2 : ℝ) + (b.choose 2 : ℝ) =
      ((n : ℝ) ^ 2 - 2 * (n : ℝ) + ((a : ℝ) - (b : ℝ)) ^ 2) / 4 := by
  have ha := two_mul_choose_two_real a
  have hb := two_mul_choose_two_real b
  have hn : (a : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hab
  nlinarith only [ha, hb, hn]

lemma choose_two_ge_sub_four {m : ℕ} (hm : 7 ≤ m) : m - 4 ≤ m.choose 2 := by
  have h2 := two_mul_choose_two m
  have hmul : m * 6 ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  omega

section PackingAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma edgeLoad_add (w₁ w₂ : Finset V → ℝ≥0) (e : Sym2 V) :
    edgeLoad (fun T ↦ w₁ T + w₂ T) e = edgeLoad w₁ e + edgeLoad w₂ e := by
  unfold edgeLoad
  exact Finset.sum_add_distrib

omit [DecidableEq V] in
lemma fractionalWeight_add (w₁ w₂ : Finset V → ℝ≥0) :
    fractionalWeight (fun T ↦ w₁ T + w₂ T) = fractionalWeight w₁ + fractionalWeight w₂ := by
  unfold fractionalWeight
  simp_rw [NNReal.coe_add]
  exact Finset.sum_add_distrib

lemma edgeLoad_sum {ι : Type*} (s : Finset ι) (w : ι → Finset V → ℝ≥0) (e : Sym2 V) :
    edgeLoad (fun T ↦ ∑ i ∈ s, w i T) e = ∑ i ∈ s, edgeLoad (w i) e := by
  unfold edgeLoad
  exact Finset.sum_comm

omit [DecidableEq V] in
lemma fractionalWeight_sum {ι : Type*} (s : Finset ι) (w : ι → Finset V → ℝ≥0) :
    fractionalWeight (fun T ↦ ∑ i ∈ s, w i T) = ∑ i ∈ s, fractionalWeight (w i) := by
  unfold fractionalWeight
  simp_rw [NNReal.coe_sum]
  exact Finset.sum_comm

lemma edgeLoad_smul (c : ℝ≥0) (w : Finset V → ℝ≥0) (e : Sym2 V) :
    edgeLoad (fun T ↦ c * w T) e = c * edgeLoad w e := by
  unfold edgeLoad
  rw [Finset.mul_sum]

omit [DecidableEq V] in
lemma fractionalWeight_smul (c : ℝ≥0) (w : Finset V → ℝ≥0) :
    fractionalWeight (fun T ↦ c * w T) = (c : ℝ) * fractionalWeight w := by
  unfold fractionalWeight
  simp_rw [NNReal.coe_mul]
  rw [Finset.mul_sum]

lemma isFractionalTrianglePacking_add {H : SimpleGraph V} {w₁ w₂ : Finset V → ℝ≥0}
    (h₁ : ∀ T, w₁ T ≠ 0 → H.IsNClique 3 T)
    (h₂ : ∀ T, w₂ T ≠ 0 → H.IsNClique 3 T)
    (hload : ∀ e : Sym2 V, edgeLoad w₁ e + edgeLoad w₂ e ≤ 1) :
    IsFractionalTrianglePacking H (fun T ↦ w₁ T + w₂ T) := by
  refine ⟨fun T hne ↦ ?_, fun e ↦ ?_⟩
  · by_cases h1 : w₁ T = 0
    · simp [h1] at hne
      exact h₂ T hne
    · exact h₁ T h1
  · rw [edgeLoad_add]
    exact hload e

lemma isFractionalTrianglePacking_sum {ι : Type*} (s : Finset ι) {H : SimpleGraph V}
    (w : ι → Finset V → ℝ≥0)
    (hsupp : ∀ i ∈ s, ∀ T, w i T ≠ 0 → H.IsNClique 3 T)
    (hload : ∀ e : Sym2 V, ∑ i ∈ s, edgeLoad (w i) e ≤ 1) :
    IsFractionalTrianglePacking H (fun T ↦ ∑ i ∈ s, w i T) := by
  refine ⟨fun T hne ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨i, his, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hsupp i his T hi
  · rw [edgeLoad_sum]
    exact hload e

/-! ### 2. Bipartition Edge Decomposition (`intraEdges`, `crossEdges`, `bipartiteCutDefect`) -/

/-- Non-loop unordered pairs `s(u, v)` (`u ≠ v`) having both endpoints in `S`. -/
def intraEdges (S : Finset V) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S)

/-- Non-loop unordered pairs `s(x, y)` with one endpoint in `X` and one endpoint in `Y`. -/
def crossEdges (X Y : Finset V) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter (fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y))

/-- Edges of `G` with both endpoints in `S`. -/
def graphEdgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset ∩ intraEdges S

lemma mem_intraEdges_iff {S : Finset V} {u v : V} :
    s(u, v) ∈ intraEdges S ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  rw [intraEdges, mem_filter, mem_edgeFinset]
  change (u ≠ v ∧ ∀ z ∈ s(u, v), z ∈ S) ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨hne, hall⟩
    exact ⟨hne, hall u (Or.inl rfl), hall v (Or.inr rfl)⟩
  · rintro ⟨hne, hu, hv⟩
    refine ⟨hne, fun z hz ↦ ?_⟩
    rcases hz with rfl | rfl <;> assumption

lemma mem_crossEdges_iff {X Y : Finset V} (hdisj : Disjoint X Y) {u v : V} :
    s(u, v) ∈ crossEdges X Y ↔ (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := by
  rw [crossEdges, mem_filter, mem_edgeFinset]
  change (u ≠ v ∧ ∃ x ∈ X, ∃ y ∈ Y, s(u, v) = s(x, y)) ↔ (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)
  simp only [Sym2.eq_iff]
  constructor
  · rintro ⟨_, x, hx, y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · refine ⟨fun h ↦ by subst h; exact Finset.disjoint_left.mp hdisj hu hv,
        u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨fun h ↦ by subst h; exact Finset.disjoint_left.mp hdisj hv hu,
        v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

lemma disjoint_intraEdges {X Y : Finset V} (hdisj : Disjoint X Y) :
    Disjoint (intraEdges X) (intraEdges Y) := by
  rw [Finset.disjoint_left]
  intro e heX heY
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_intraEdges_iff] at heX heY
    exact Finset.disjoint_left.mp hdisj heX.2.1 heY.2.1

lemma card_intraEdges (S : Finset V) :
    (intraEdges S).card = S.card.choose 2 := by
  let H : SimpleGraph S := ⊤
  have hbij : H.edgeFinset.card = (intraEdges S).card := by
    refine Finset.card_bij (fun e' _ ↦ Sym2.map Subtype.val e') ?_ ?_ ?_
    · intro e' he'
      induction e' using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinset] at he'
        have hne : (u : V) ≠ (v : V) := fun h ↦ he' (Subtype.ext h)
        exact mem_intraEdges_iff.mpr ⟨hne, u.2, v.2⟩
    · intro e₁ _ e₂ _ hEq
      exact Sym2.map.injective Subtype.val_injective hEq
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_intraEdges_iff] at he
        have hne_sub : (⟨u, he.2.1⟩ : S) ≠ ⟨v, he.2.2⟩ := fun h ↦
          he.1 (congrArg Subtype.val h)
        refine ⟨s(⟨u, he.2.1⟩, ⟨v, he.2.2⟩), ?_, rfl⟩
        rw [mem_edgeFinset]
        exact hne_sub
  rw [← hbij, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

lemma card_crossEdges {X Y : Finset V} (hdisj : Disjoint X Y) :
    (crossEdges X Y).card = X.card * Y.card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [mem_product] at hp
    exact (mem_crossEdges_iff hdisj).mpr (Or.inl hp)
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
    rw [mem_product] at hp₁ hp₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1 hp₂.2)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_crossEdges_iff hdisj] at he
      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
      · exact ⟨(v, u), mem_product.mpr ⟨hv, hu⟩, Sym2.eq_swap⟩

lemma top_edgeFinset_eq_union_bipartition (X : Finset V) :
    (⊤ : SimpleGraph V).edgeFinset =
      (intraEdges X ∪ intraEdges (Finset.univ \ X)) ∪ crossEdges X (Finset.univ \ X) := by
  have hdisj : Disjoint X (Finset.univ \ X) := disjoint_sdiff_self_right
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_union, mem_union, mem_intraEdges_iff, mem_intraEdges_iff,
      mem_crossEdges_iff hdisj, mem_edgeFinset]
    change u ≠ v ↔ _
    simp only [mem_sdiff, mem_univ, true_and]
    by_cases huv : u = v
    · subst huv; tauto
    · by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> tauto

lemma choose_two_eq_intra_add_cross (X : Finset V) :
    (Fintype.card V).choose 2 =
      X.card.choose 2 + (Finset.univ \ X).card.choose 2 + X.card * (Finset.univ \ X).card := by
  have hdisj : Disjoint X (Finset.univ \ X) := disjoint_sdiff_self_right
  have h1 : Disjoint (intraEdges X) (intraEdges (Finset.univ \ X)) := disjoint_intraEdges hdisj
  have h2 : Disjoint (intraEdges X ∪ intraEdges (Finset.univ \ X))
      (crossEdges X (Finset.univ \ X)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_union, mem_intraEdges_iff, mem_intraEdges_iff] at he1
      rw [mem_crossEdges_iff hdisj] at he2
      simp only [mem_sdiff, mem_univ, true_and] at he1 he2
      tauto
  have hcard := congrArg Finset.card (top_edgeFinset_eq_union_bipartition X)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    card_union_of_disjoint h2, card_union_of_disjoint h1,
    card_intraEdges, card_intraEdges, card_crossEdges hdisj] at hcard
  exact hcard

lemma bipartiteCutDefect_eq_add_graphEdgesIn (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) :
    bipartiteCutDefect H X =
      (graphEdgesIn H X).card + (graphEdgesIn H (Finset.univ \ X)).card := by
  have hdisj : Disjoint (graphEdgesIn H X) (graphEdgesIn H (Finset.univ \ X)) :=
    Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges disjoint_sdiff_self_right)
  rw [← card_union_of_disjoint hdisj]
  unfold bipartiteCutDefect graphEdgesIn
  congr 1
  rw [Finset.ext_iff]
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_filter, mem_union, mem_inter, mem_inter, mem_intraEdges_iff, mem_intraEdges_iff,
      mem_edgeFinset]
    simp only [Sym2.lift_mk, decide_eq_true_eq, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hiff⟩
      have hne : u ≠ v := H.ne_of_adj hadj
      by_cases hu : u ∈ X
      · exact Or.inl ⟨hadj, hne, hu, hiff.mp hu⟩
      · exact Or.inr ⟨hadj, hne, hu, fun hv ↦ hu (hiff.mpr hv)⟩
    · rintro (⟨hadj, _, hu, hv⟩ | ⟨hadj, _, hu, hv⟩)
      · exact ⟨hadj, by tauto⟩
      · exact ⟨hadj, by tauto⟩

lemma bipartiteCutDefect_compl_set (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) :
    bipartiteCutDefect H (Finset.univ \ X) = bipartiteCutDefect H X := by
  rw [bipartiteCutDefect_eq_add_graphEdgesIn, bipartiteCutDefect_eq_add_graphEdgesIn]
  have hEq : Finset.univ \ (Finset.univ \ X) = X := by ext v; simp
  rw [hEq, add_comm]

lemma partition_intraEdges_red_blue (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    intraEdges S = graphEdgesIn G S ∪ graphEdgesIn Gᶜ S ∧
    Disjoint (graphEdgesIn G S) (graphEdgesIn Gᶜ S) := by
  refine ⟨?_, ?_⟩
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_union, graphEdgesIn, graphEdgesIn, mem_inter, mem_inter,
        mem_edgeFinset, mem_edgeFinset, mem_intraEdges_iff]
      change (u ≠ v ∧ u ∈ S ∧ v ∈ S) ↔
        (G.Adj u v ∧ u ≠ v ∧ u ∈ S ∧ v ∈ S) ∨ (Gᶜ.Adj u v ∧ u ≠ v ∧ u ∈ S ∧ v ∈ S)
      rw [compl_adj]
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : G.Adj u v <;> tauto
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rw [graphEdgesIn, mem_inter, mem_edgeFinset] at he1 he2
    induction e using Sym2.ind with
    | _ u v => exact (compl_adj G u v |>.mp he2.1).2 he1.1

lemma card_graphEdgesIn_add_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (graphEdgesIn G S).card + (graphEdgesIn Gᶜ S).card = S.card.choose 2 := by
  obtain ⟨hpart, hdisj⟩ := partition_intraEdges_red_blue G S
  rw [← card_union_of_disjoint hdisj, ← hpart, card_intraEdges]

/-- Complete-clique uniform red packing (`arXiv:2008.05311` L500 & L514, `0` `thm_n_four` needed!). -/
lemma exists_complete_blob_red_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : 3 ≤ S.card) :
    ∃ w : Finset V → ℝ≥0,
      (∀ T, w T ≠ 0 → T ⊆ S ∧ G.IsNClique 3 T) ∧
      (∀ e : Sym2 V, e ∉ intraEdges S → edgeLoad w e = 0) ∧
      (∀ e : Sym2 V, edgeLoad w e ≤ 1) ∧
      ((S.card.choose 2 : ℝ) - 3 * ((graphEdgesIn Gᶜ S).card : ℝ)) ≤ 3 * fractionalWeight w := by
  classical
  let d : ℕ := S.card - 2
  have hd_pos : 0 < d := by omega
  let c : ℝ≥0 := 1 / (d : ℝ≥0)
  let allTri : Finset (Finset V) := S.powersetCard 3
  let redTri : Finset (Finset V) := allTri.filter (fun T ↦ G.IsNClique 3 T)
  let w : Finset V → ℝ≥0 := fun T ↦ if T ∈ redTri then c else 0
  have hcard_containing_edge : ∀ e ∈ intraEdges S,
      (allTri.filter (fun T ↦ e ∈ triangleEdges T)).card = d := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_intraEdges_iff] at he
      rcases he with ⟨huv, huS, hvS⟩
      have hbij : ((S.erase u).erase v).card =
          (allTri.filter (fun T ↦ s(u, v) ∈ triangleEdges T)).card := by
        refine Finset.card_bij (fun z _ ↦ ({u, v, z} : Finset V)) ?_ ?_ ?_
        · intro z hz
          rw [mem_erase, mem_erase] at hz
          rcases hz with ⟨hzv, hzu, hzS⟩
          have hsub : ({u, v, z} : Finset V) ⊆ S := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : ({u, v, z} : Finset V).card = 3 := by
            rw [card_insert_of_notMem (by simp [huv, hzu.symm]),
              card_insert_of_notMem (by simp [hzv.symm]), card_singleton]
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard3⟩,
            mem_triangleEdges_iff.mpr ⟨huv, by simp, by simp⟩⟩
        · intro z₁ hz₁ z₂ hz₂ hEq
          rw [mem_erase, mem_erase] at hz₁ hz₂
          have hz₁_in : z₁ ∈ ({u, v, z₂} : Finset V) := hEq ▸ by simp
          simp only [mem_insert, mem_singleton] at hz₁_in
          rcases hz₁_in with rfl | rfl | rfl
          · exact False.elim (hz₁.2.1 rfl)
          · exact False.elim (hz₁.1 rfl)
          · rfl
        · intro T hT
          rw [mem_filter] at hT
          have hpow := mem_powersetCard.mp hT.1
          have hte := mem_triangleEdges_iff.mp hT.2
          have hc1 : (T.erase u).card = 2 := by rw [card_erase_of_mem hte.2.1, hpow.2]
          have hvin : v ∈ T.erase u := mem_erase.mpr ⟨huv.symm, hte.2.2⟩
          have hc2 : ((T.erase u).erase v).card = 1 := by rw [card_erase_of_mem hvin, hc1]
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc2
          have hz_in : z ∈ (T.erase u).erase v := hz_eq ▸ by simp
          rw [mem_erase, mem_erase] at hz_in
          refine ⟨z, mem_erase.mpr ⟨hz_in.1, mem_erase.mpr ⟨hz_in.2.1, hpow.1 hz_in.2.2⟩⟩, ?_⟩
          have hcard3 : ({u, v, z} : Finset V).card = 3 := by
            rw [card_insert_of_notMem (by simp [huv, hz_in.2.1.symm]),
              card_insert_of_notMem (by simp [hz_in.1.symm]), card_singleton]
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hpow.2, hcard3])
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hte.2.1
          · exact hte.2.2
          · exact hz_in.2.2
      rw [← hbij, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvS⟩), card_erase_of_mem huS]
      dsimp only [d]; omega
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro T hne
    have hmem : T ∈ redTri := by by_contra hnot; simp [w, hnot] at hne
    have hp := mem_filter.mp hmem
    exact ⟨(mem_powersetCard.mp hp.1).1, hp.2⟩
  · intro e he
    unfold edgeLoad
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [mem_filter] at hT
    by_cases hmem : T ∈ redTri
    · exfalso
      have hp := mem_powersetCard.mp (mem_filter.mp hmem).1
      induction e using Sym2.ind with
      | _ u v =>
        have hte := mem_triangleEdges_iff.mp hT.2
        exact he (mem_intraEdges_iff.mpr ⟨hte.1, hp.1 hte.2.1, hp.1 hte.2.2⟩)
    · simp [w, hmem]
  · intro e
    by_cases he : e ∈ intraEdges S
    · unfold edgeLoad w
      calc
        ∑ T : Finset V with e ∈ triangleEdges T, (if T ∈ redTri then c else 0)
          ≤ ∑ T : Finset V with e ∈ triangleEdges T, (if T ∈ allTri then c else 0) := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            by_cases hr : T ∈ redTri
            · have ha : T ∈ allTri := (mem_filter.mp hr).1
              simp [hr, ha]
            · split_ifs <;> exact zero_le
        _ = ((allTri.filter (fun T ↦ e ∈ triangleEdges T)).card : ℝ≥0) * c := by
            rw [← Finset.sum_filter]
            have hEq : ((Finset.univ : Finset (Finset V)).filter (fun T ↦ e ∈ triangleEdges T)).filter
                (fun T ↦ T ∈ allTri) = allTri.filter (fun T ↦ e ∈ triangleEdges T) := by
              ext T; simp [and_comm]
            rw [hEq, Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [hcard_containing_edge e he]
            simp only [c, one_div]
            exact mul_inv_cancel₀ (by exact_mod_cast hd_pos.ne')
        _ ≤ 1 := le_rfl
    · unfold edgeLoad
      have h0 : ∑ T : Finset V with e ∈ triangleEdges T, w T = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [mem_filter] at hT
        by_cases hmem : T ∈ redTri
        · exfalso
          have hp := mem_powersetCard.mp (mem_filter.mp hmem).1
          induction e using Sym2.ind with
          | _ u v =>
            have hte := mem_triangleEdges_iff.mp hT.2
            exact he (mem_intraEdges_iff.mpr ⟨hte.1, hp.1 hte.2.1, hp.1 hte.2.2⟩)
        · simp [w, hmem]
      rw [h0]; exact zero_le
  · have hbad_sub : allTri \ redTri ⊆
        (graphEdgesIn Gᶜ S).biUnion (fun e ↦ allTri.filter (fun T ↦ e ∈ triangleEdges T)) := by
      intro T hT
      have hTs := mem_sdiff.mp hT
      have hpow := mem_powersetCard.mp hTs.1
      have hnotCliq : ¬ G.IsNClique 3 T := fun hcl ↦ hTs.2 (mem_filter.mpr ⟨hTs.1, hcl⟩)
      have hex_nonadj : ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ G.Adj u v := by
        by_contra hall
        apply hnotCliq
        rw [isNClique_iff]
        refine ⟨fun u hu v hv huv ↦ ?_, hpow.2⟩
        by_contra hna
        exact hall ⟨u, hu, v, hv, huv, hna⟩
      obtain ⟨u, huT, v, hvT, huv, hnotAdj⟩ := hex_nonadj
      rw [mem_biUnion]
      refine ⟨s(u, v), ?_, mem_filter.mpr ⟨hTs.1, mem_triangleEdges_iff.mpr ⟨huv, huT, hvT⟩⟩⟩
      exact mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj G u v).mpr ⟨huv, hnotAdj⟩),
        mem_intraEdges_iff.mpr ⟨huv, hpow.1 huT, hpow.1 hvT⟩⟩
    have hbad_card : (allTri \ redTri).card ≤ (graphEdgesIn Gᶜ S).card * d := by
      calc
        (allTri \ redTri).card
          ≤ ((graphEdgesIn Gᶜ S).biUnion
              (fun e ↦ allTri.filter (fun T ↦ e ∈ triangleEdges T))).card :=
            Finset.card_le_card hbad_sub
        _ ≤ ∑ e ∈ graphEdgesIn Gᶜ S, (allTri.filter (fun T ↦ e ∈ triangleEdges T)).card :=
            Finset.card_biUnion_le
        _ = ∑ _e ∈ graphEdgesIn Gᶜ S, d :=
            Finset.sum_congr rfl fun e he ↦ hcard_containing_edge e (mem_inter.mp he).2
        _ = (graphEdgesIn Gᶜ S).card * d := by simp
    have hpart : (allTri \ redTri).card + redTri.card = allTri.card :=
      Finset.card_sdiff_add_card_eq_card (filter_subset _ _)
    have hall_card : 3 * allTri.card = S.card.choose 2 * d := by
      have h1 : allTri.card = S.card.choose 3 := Finset.card_powersetCard 3 S
      have hc3 := Nat.choose_succ_right_eq S.card 2
      rw [h1]
      dsimp only [d]
      linarith only [hc3]
    have hfw : fractionalWeight w = (redTri.card : ℝ) / (d : ℝ) := by
      unfold fractionalWeight w
      have hite : ∀ T : Finset V, (((if T ∈ redTri then c else 0) : ℝ≥0) : ℝ) =
          if T ∈ redTri then (c : ℝ) else 0 := by
        intro T; split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const, nsmul_eq_mul]
      simp [c, div_eq_mul_inv]
    rw [hfw]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [← mul_div_assoc, le_div_iff₀ hdR]
    have hnat_ineq : S.card.choose 2 * d ≤ 3 * redTri.card + 3 * ((graphEdgesIn Gᶜ S).card * d) := by
      omega
    have hreal_ineq : ((S.card.choose 2 * d : ℕ) : ℝ) ≤
        ((3 * redTri.card + 3 * ((graphEdgesIn Gᶜ S).card * d) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_ineq
    push_cast at hreal_ineq
    linarith only [hreal_ineq]

end PackingAlgebra

/-! ### 3. Cyclic Interval Slicing & Rational Weighted Blob Decompositions (`cor:n-four-frac`) -/

section CyclicSlicingAndNFour

/-- **Explicit Cyclic Interval Slicing (`arXiv:2008.05313` Claim 3.1 without sorting)**. -/
theorem cyclic_interval_slicing {N r m : ℕ} (hr : 1 ≤ r) (f : Fin N → ℕ)
    (hf_le : ∀ i : Fin N, f i ≤ r) (hsum : ∑ i : Fin N, f i ≤ r * m) :
    ∃ S : Fin r → Finset (Fin N),
      (∀ j : Fin r, (S j).card ≤ m) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j : Fin r ↦ i ∈ S j)).card = f i) := by
  let P : Fin N → ℕ := fun i ↦ ∑ i' : Fin N with i' < i, f i'
  let S : Fin r → Finset (Fin N) := fun j ↦
    Finset.univ.filter (fun i : Fin N ↦ ∃ t ∈ Finset.range (f i), (P i + t) % r = j.val)
  have hP_mono : ∀ {i₁ i₂ : Fin N}, i₁ < i₂ → P i₁ + f i₁ ≤ P i₂ := by
    intro i₁ i₂ hlt
    dsimp only [P]
    have hsub : insert i₁ (Finset.univ.filter (fun x : Fin N ↦ x < i₁)) ⊆
        Finset.univ.filter (fun x : Fin N ↦ x < i₂) := by
      intro x hx
      rw [mem_insert] at hx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases hx with rfl | hx'
      · exact hlt
      · exact ((mem_filter.mp hx').2).trans hlt
    calc
      (∑ x : Fin N with x < i₁, f x) + f i₁
        = ∑ x ∈ insert i₁ (Finset.univ.filter (fun x : Fin N ↦ x < i₁)), f x := by
            rw [Finset.sum_insert (by simp), add_comm]
      _ ≤ ∑ x : Fin N with x < i₂, f x := Finset.sum_le_sum_of_subset hsub
  have hP_bound : ∀ i : Fin N, P i + f i ≤ r * m := by
    intro i
    calc
      P i + f i = ∑ x ∈ insert i (Finset.univ.filter (fun x : Fin N ↦ x < i)), f x := by
        dsimp only [P]; rw [Finset.sum_insert (by simp), add_comm]
      _ ≤ ∑ x : Fin N, f x := Finset.sum_le_sum_of_subset (subset_univ _)
      _ ≤ r * m := hsum
  refine ⟨S, ?_, ?_⟩
  · intro j
    let witnessT (i : Fin N) : ℕ :=
      if h : ∃ t ∈ Finset.range (f i), (P i + t) % r = j.val then Nat.find h else 0
    have hw_eq : ∀ {i : Fin N} (hex : ∃ t ∈ Finset.range (f i), (P i + t) % r = j.val),
        witnessT i = Nat.find hex := by
      intro i hex
      dsimp only [witnessT]
      simp only [hex, ↓reduceDIte]
    let g : Fin N → ℕ := fun i ↦ (P i + witnessT i) / r
    have hg_mem : ∀ i ∈ S j, g i ∈ Finset.range m := by
      intro i hi
      have hex : ∃ t ∈ Finset.range (f i), (P i + t) % r = j.val := (mem_filter.mp hi).2
      have ht : witnessT i < f i := by
        rw [hw_eq hex]; exact mem_range.mp (Nat.find_spec hex).1
      have hpb := hP_bound i
      rw [mem_range]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hg_inj : Set.InjOn g (S j : Set (Fin N)) := by
      intro i₁ hi₁ i₂ hi₂ hdiv
      have hex₁ : ∃ t ∈ Finset.range (f i₁), (P i₁ + t) % r = j.val := (mem_filter.mp hi₁).2
      have hex₂ : ∃ t ∈ Finset.range (f i₂), (P i₂ + t) % r = j.val := (mem_filter.mp hi₂).2
      have hm₁ : (P i₁ + witnessT i₁) % r = j.val := by
        rw [hw_eq hex₁]; exact (Nat.find_spec hex₁).2
      have hm₂ : (P i₂ + witnessT i₂) % r = j.val := by
        rw [hw_eq hex₂]; exact (Nat.find_spec hex₂).2
      have hval_eq : P i₁ + witnessT i₁ = P i₂ + witnessT i₂ := by
        have hd1 := Nat.div_add_mod (P i₁ + witnessT i₁) r
        have hd2 := Nat.div_add_mod (P i₂ + witnessT i₂) r
        change (P i₁ + witnessT i₁) / r = (P i₂ + witnessT i₂) / r at hdiv
        rw [hdiv, hm₁] at hd1
        rw [hm₂] at hd2
        exact hd1.symm.trans hd2
      have ht₁ : witnessT i₁ < f i₁ := by
        rw [hw_eq hex₁]; exact mem_range.mp (Nat.find_spec hex₁).1
      have ht₂ : witnessT i₂ < f i₂ := by
        rw [hw_eq hex₂]; exact mem_range.mp (Nat.find_spec hex₂).1
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hle := hP_mono hlt; omega
      · rfl
      · have hle := hP_mono hgt; omega
    calc
      (S j).card = ((S j).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.range m).card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
      _ = m := Finset.card_range m
  · intro i
    have hr_pos : 0 < r := by omega
    symm
    rw [← Finset.card_range (f i)]
    refine Finset.card_bij (fun t _ ↦ ⟨(P i + t) % r, Nat.mod_lt _ hr_pos⟩) ?_ ?_ ?_
    · intro t ht
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨t, ht, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      rw [Fin.ext_iff] at hEq
      dsimp only at hEq
      rw [mem_range] at ht₁ ht₂
      have hfi := hf_le i
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exfalso
        have hdiff_lt : (P i + t₂) - (P i + t₁) < r := by omega
        have hdvd : r ∣ (P i + t₂) - (P i + t₁) := by
          have h1 := Nat.div_add_mod (P i + t₁) r
          have h2 := Nat.div_add_mod (P i + t₂) r
          refine ⟨(P i + t₂) / r - (P i + t₁) / r, ?_⟩
          rw [Nat.mul_sub_left_distrib, hEq] at *
          omega
        exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hdiff_lt
      · rfl
      · exfalso
        have hdiff_lt : (P i + t₁) - (P i + t₂) < r := by omega
        have hdvd : r ∣ (P i + t₁) - (P i + t₂) := by
          have h1 := Nat.div_add_mod (P i + t₁) r
          have h2 := Nat.div_add_mod (P i + t₂) r
          refine ⟨(P i + t₁) / r - (P i + t₂) / r, ?_⟩
          rw [Nat.mul_sub_left_distrib, hEq] at *
          omega
        exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hdiff_lt
    · intro j hj
      simp only [S, mem_filter, mem_univ, true_and] at hj
      obtain ⟨t, ht, hmod⟩ := hj
      exact ⟨t, ht, Fin.ext hmod⟩

/-- Unweighted subset instantiation of `NFourHyp`. -/
lemma exists_blob_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (h_n_four : NFourHyp) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : 7 ≤ S.card)
    (E_allow : Finset (Sym2 V)) (hE_sub : E_allow ⊆ graphEdgesIn G S)
    (hE_card : S.card.choose 2 - (S.card - 4) ≤ E_allow.card)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Finset V → ℝ≥0,
      (∀ T, w T ≠ 0 → T ⊆ S ∧ G.IsNClique 3 T) ∧
      (∀ e : Sym2 V, e ∉ E_allow → edgeLoad w e = 0) ∧
      (∀ e : Sym2 V, edgeLoad w e ≤ 1) ∧
      (E_allow.card : ℝ) - ε ≤ 3 * fractionalWeight w := by
  classical
  let m := S.card
  let eS : Fin m ≃ {v : V // v ∈ S} := S.equivFin.symm
  let emb : Fin m ↪ V := ⟨fun i ↦ (eS i : V), fun i j h ↦ eS.injective (Subtype.ext h)⟩
  let H₀ : SimpleGraph (Fin m) :=
    { Adj := fun i j ↦ i ≠ j ∧ s(emb i, emb j) ∈ E_allow
      symm := ⟨fun i j h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel H₀.Adj := fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ _))
  have hH₀_card : H₀.edgeFinset.card = E_allow.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ i j => exact (mem_edgeFinset.mp he).2
    · intro e₁ _ e₂ _ hEq
      exact Sym2.map.injective emb.injective hEq
    · intro e he
      have he_in := mem_inter.mp (hE_sub he)
      induction e using Sym2.ind with
      | _ u v =>
        rcases mem_intraEdges_iff.mp he_in.2 with ⟨huv, huS, hvS⟩
        let i : Fin m := eS.symm ⟨u, huS⟩
        let j : Fin m := eS.symm ⟨v, hvS⟩
        have hi : emb i = u := congrArg Subtype.val (eS.apply_symm_apply ⟨u, huS⟩)
        have hj : emb j = v := congrArg Subtype.val (eS.apply_symm_apply ⟨v, hvS⟩)
        have hij : i ≠ j := fun h ↦ huv (by rw [← hi, ← hj, h])
        refine ⟨s(i, j), mem_edgeFinset.mpr ⟨hij, by simpa [hi, hj] using he⟩, ?_⟩
        simp [hi, hj]
  have hnu : 3 * nuStar H₀ = (E_allow.card : ℝ) := by
    rw [← hH₀_card]
    exact h_n_four hS H₀ (by omega)
  obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hwx⟩ :=
    exists_lt_of_lt_csSup (fractionalPackingWeights_nonempty H₀) (show nuStar H₀ - ε / 3 < nuStar H₀ by linarith)
  let pull (T : Finset V) : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m ↦ emb i ∈ T)
  let w (T : Finset V) : ℝ≥0 := if T ⊆ S then w₀ (pull T) else 0
  have hpull_push : ∀ T₀ : Finset (Fin m), pull (T₀.map emb) = T₀ := by
    intro T₀
    ext i
    simp [pull]
  have hpush_pull : ∀ {T : Finset V}, T ⊆ S → (pull T).map emb = T := by
    intro T hTS
    ext v
    simp only [pull, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hiT, rfl⟩; exact hiT
    · intro hvT
      have hvS : v ∈ S := hTS hvT
      let i : Fin m := eS.symm ⟨v, hvS⟩
      have hi : emb i = v := congrArg Subtype.val (eS.apply_symm_apply ⟨v, hvS⟩)
      exact ⟨i, hi.symm ▸ hvT, hi⟩
  have hpush_sub : ∀ T₀ : Finset (Fin m), T₀.map emb ⊆ S := by
    intro T₀ v hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hv
    exact (eS i).2
  have hsupp_edges : ∀ {T : Finset V}, w T ≠ 0 →
      T ⊆ S ∧ G.IsNClique 3 T ∧ ∀ e ∈ triangleEdges T, e ∈ E_allow := by
    intro T hne
    have hTS : T ⊆ S := by by_contra hnot; simp [w, hnot] at hne
    have hw₀_ne : w₀ (pull T) ≠ 0 := by simpa [w, hTS] using hne
    have hcl₀ : H₀.IsNClique 3 (pull T) := hw₀.1 (pull T) hw₀_ne
    have hT_eq : (pull T).map emb = T := hpush_pull hTS
    refine ⟨hTS, ?_, ?_⟩
    · rw [← hT_eq, isNClique_iff]
      refine ⟨?_, by rw [card_map, hcl₀.card_eq]⟩
      intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
      have hij : i ≠ j := fun h ↦ huv (congrArg emb h)
      exact mem_edgeFinset.mp (mem_inter.mp (hE_sub (hcl₀.isClique hi hj hij).2)).1
    · intro e he
      rw [← hT_eq] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hte := mem_triangleEdges_iff.mp he
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hte.2.1
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hte.2.2
        exact (hcl₀.isClique hi hj (fun h ↦ hte.1 (congrArg emb h))).2
  refine ⟨w, fun T hne ↦ ⟨(hsupp_edges hne).1, (hsupp_edges hne).2.1⟩, ?_, ?_, ?_⟩
  · intro e he
    unfold edgeLoad
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    by_contra hne
    exact he ((hsupp_edges hne).2.2 e (mem_filter.mp hT).2)
  · intro e
    by_cases he : e ∈ E_allow
    · have he_in : e ∈ intraEdges S := (mem_inter.mp (hE_sub he)).2
      induction e using Sym2.ind with
      | _ u v =>
        rcases mem_intraEdges_iff.mp he_in with ⟨huv, huS, hvS⟩
        let i : Fin m := eS.symm ⟨u, huS⟩
        let j : Fin m := eS.symm ⟨v, hvS⟩
        have hi : emb i = u := congrArg Subtype.val (eS.apply_symm_apply ⟨u, huS⟩)
        have hj : emb j = v := congrArg Subtype.val (eS.apply_symm_apply ⟨v, hvS⟩)
        have hij : i ≠ j := fun h ↦ huv (by rw [← hi, ← hj, h])
        have hload_eq : edgeLoad w s(u, v) = edgeLoad w₀ s(i, j) := by
          unfold edgeLoad
          have hsplit : ∑ T : Finset V with s(u, v) ∈ triangleEdges T, w T =
              ∑ T : Finset V with T ⊆ S ∧ s(u, v) ∈ triangleEdges T, w₀ (pull T) := by
            simp_rw [w, ← Finset.sum_filter]
            congr 1; ext T; simp [and_comm]
          rw [hsplit]
          refine Finset.sum_bij (fun T _ ↦ pull T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro T hT
            have hTf := mem_filter.mp hT
            have hte : s(u, v) ∈ triangleEdges ((pull T).map emb) :=
              (hpush_pull hTf.2.1).symm ▸ hTf.2.2
            have hte' := mem_triangleEdges_iff.mp hte
            obtain ⟨i', hi', hiu⟩ := mem_map.mp hte'.2.1
            obtain ⟨j', hj', hjv⟩ := mem_map.mp hte'.2.2
            have hi_eq : i' = i := emb.injective (hiu.trans hi.symm)
            have hj_eq : j' = j := emb.injective (hjv.trans hj.symm)
            exact mem_filter.mpr ⟨mem_univ _, mem_triangleEdges_iff.mpr ⟨hij, hi_eq ▸ hi', hj_eq ▸ hj'⟩⟩
          · intro T₁ hT₁ T₂ hT₂ hEq
            rw [← hpush_pull (mem_filter.mp hT₁).2.1, ← hpush_pull (mem_filter.mp hT₂).2.1, hEq]
          · intro T₀ hT₀
            have hte₀ := mem_triangleEdges_iff.mp (mem_filter.mp hT₀).2
            refine ⟨T₀.map emb, mem_filter.mpr ⟨mem_univ _, hpush_sub T₀, ?_⟩, hpull_push T₀⟩
            exact mem_triangleEdges_iff.mpr
              ⟨huv, mem_map.mpr ⟨i, hte₀.2.1, hi⟩, mem_map.mpr ⟨j, hte₀.2.2, hj⟩⟩
        rw [hload_eq]
        exact hw₀.2 s(i, j)
    · unfold edgeLoad
      have h0 : ∑ T : Finset V with e ∈ triangleEdges T, w T = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        by_contra hne
        exact he ((hsupp_edges hne).2.2 e (mem_filter.mp hT).2)
      rw [h0]; exact zero_le
  · have hfw_eq : fractionalWeight w = fractionalWeight w₀ := by
      unfold fractionalWeight
      have hite : ∀ T : Finset V, (w T : ℝ) = if T ⊆ S then (w₀ (pull T) : ℝ) else 0 := by
        intro T; unfold w; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun T _ ↦ pull T) (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · intro T₁ hT₁ T₂ hT₂ hEq
        rw [← hpush_pull (mem_filter.mp hT₁).2, ← hpush_pull (mem_filter.mp hT₂).2, hEq]
      · intro T₀ _
        exact ⟨T₀.map emb, mem_filter.mpr ⟨mem_univ _, hpush_sub T₀⟩, hpull_push T₀⟩
    rw [hfw_eq]
    linarith only [hnu, hwx]

/-- **Rational Weighted `cor:n-four-frac` (`arXiv:2008.05311` Corollary 2.9)**. -/
theorem exists_rational_blob_completion {V : Type*} [Fintype V] [DecidableEq V]
    (h_n_four : NFourHyp) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : 7 ≤ S.card) {r : ℕ} (hr : 1 ≤ r)
    (used : Sym2 V → ℕ)
    (hused_le : ∀ e ∈ graphEdgesIn G S, used e ≤ r)
    (hmissing : r * (graphEdgesIn Gᶜ S).card + ∑ e ∈ graphEdgesIn G S, used e ≤ r * (S.card - 4))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Finset V → ℝ≥0,
      (∀ T, w T ≠ 0 → T ⊆ S ∧ G.IsNClique 3 T) ∧
      (∀ e : Sym2 V, e ∉ graphEdgesIn G S → edgeLoad w e = 0) ∧
      (∀ e ∈ graphEdgesIn G S,
        ((used e : ℝ≥0) / (r : ℝ≥0)) + edgeLoad w e ≤ 1) ∧
      ((S.card.choose 2 : ℝ) - ((graphEdgesIn Gᶜ S).card : ℝ) -
        (∑ e ∈ graphEdgesIn G S, (used e : ℝ) / (r : ℝ))) - ε ≤ 3 * fractionalWeight w := by
  classical
  let N := (intraEdges S).card
  let eEdge : Fin N ≃ {e : Sym2 V // e ∈ intraEdges S} := (intraEdges S).equivFin.symm
  let demand : Sym2 V → ℕ := fun e ↦ if e ∈ graphEdgesIn G S then used e else r
  have hdemand_le : ∀ i : Fin N, demand (eEdge i : Sym2 V) ≤ r := by
    intro i; dsimp only [demand]; split_ifs with h
    · exact hused_le _ h
    · exact le_rfl
  obtain ⟨hpartition_edges, hdisj_rb⟩ := partition_intraEdges_red_blue G S
  have hsum_intra : ∑ e ∈ intraEdges S, demand e =
      r * (graphEdgesIn Gᶜ S).card + ∑ e ∈ graphEdgesIn G S, used e := by
    rw [hpartition_edges, Finset.sum_union hdisj_rb]
    have h1 : ∑ e ∈ graphEdgesIn G S, demand e = ∑ e ∈ graphEdgesIn G S, used e :=
      Finset.sum_congr rfl fun e he ↦ by dsimp only [demand]; simp only [he, ↓reduceIte]
    have h2 : ∑ e ∈ graphEdgesIn Gᶜ S, demand e = r * (graphEdgesIn Gᶜ S).card := by
      have hnot : ∀ e ∈ graphEdgesIn Gᶜ S, demand e = r := fun e he ↦ by
        have hn : e ∉ graphEdgesIn G S := Finset.disjoint_right.mp hdisj_rb he
        dsimp only [demand]; simp only [hn, ↓reduceIte]
      rw [Finset.sum_congr rfl hnot, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2, add_comm]
  have hsum_fin : ∑ i : Fin N, demand (eEdge i : Sym2 V) ≤ r * (S.card - 4) := by
    have heq : ∑ i : Fin N, demand (eEdge i : Sym2 V) = ∑ e ∈ intraEdges S, demand e := by
      rw [← Finset.sum_attach (intraEdges S) demand]
      exact Fintype.sum_equiv eEdge _ _ (fun _ ↦ rfl)
    rw [heq, hsum_intra]
    exact hmissing
  obtain ⟨F₀, hF₀_card, hF₀_count⟩ :=
    cyclic_interval_slicing hr (fun i ↦ demand (eEdge i : Sym2 V)) hdemand_le hsum_fin
  let F : Fin r → Finset (Sym2 V) := fun j ↦
    (F₀ j).map ⟨fun i ↦ (eEdge i : Sym2 V), fun a b h ↦ eEdge.injective (Subtype.ext h)⟩
  let E_allow : Fin r → Finset (Sym2 V) := fun j ↦ intraEdges S \ F j
  have hF_sub : ∀ j : Fin r, F j ⊆ intraEdges S := by
    intro j e he; obtain ⟨i, _, rfl⟩ := mem_map.mp he; exact (eEdge i).2
  have hE_sub : ∀ j : Fin r, E_allow j ⊆ graphEdgesIn G S := by
    intro j e he
    have hes := mem_sdiff.mp he
    have hu := hes.1
    rw [hpartition_edges, mem_union] at hu
    rcases hu with hred | hblue
    · exact hred
    · exfalso
      let i : Fin N := eEdge.symm ⟨e, hes.1⟩
      have hi_eq : (eEdge i : Sym2 V) = e := congrArg Subtype.val (eEdge.apply_symm_apply _)
      have hdem_r : demand (eEdge i : Sym2 V) = r := by
        rw [hi_eq]
        have hn : e ∉ graphEdgesIn G S := Finset.disjoint_right.mp hdisj_rb hblue
        dsimp only [demand]; simp only [hn, ↓reduceIte]
      have hall_j : (Finset.univ.filter (fun j' : Fin r ↦ i ∈ F₀ j')).card = r := by
        rw [hF₀_count i, hdem_r]
      have hEq_univ : Finset.univ.filter (fun j' : Fin r ↦ i ∈ F₀ j') = Finset.univ :=
        Finset.eq_of_subset_of_card_le (subset_univ _) (by simp [hall_j])
      have hij_mem : j ∈ Finset.univ.filter (fun j' : Fin r ↦ i ∈ F₀ j') := by
        rw [hEq_univ]; exact mem_univ j
      exact hes.2 (mem_map.mpr ⟨i, (mem_filter.mp hij_mem).2, hi_eq⟩)
  have hE_card : ∀ j : Fin r, S.card.choose 2 - (S.card - 4) ≤ (E_allow j).card := by
    intro j
    have h1 := Finset.card_sdiff_add_card_eq_card (hF_sub j)
    have h2 : (F j).card ≤ S.card - 4 := by rw [card_map]; exact hF₀_card j
    rw [card_intraEdges] at h1
    change (E_allow j).card + (F j).card = S.card.choose 2 at h1
    omega
  choose wj hwj_supp hwj_zero hwj_le hwj_wt using
    fun j : Fin r ↦ exists_blob_decomposition h_n_four G S hS (E_allow j) (hE_sub j) (hE_card j) hε
  let α : ℝ≥0 := 1 / (r : ℝ≥0)
  let w : Finset V → ℝ≥0 := fun T ↦ ∑ j : Fin r, α * wj j T
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ne_NN : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro T hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hwj_supp j T (right_ne_zero_of_mul hj)
  · intro e he
    change edgeLoad (fun T ↦ ∑ j : Fin r, α * wj j T) e = 0
    rw [edgeLoad_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [edgeLoad_smul, hwj_zero j e (fun hmem ↦ he (hE_sub j hmem)), mul_zero]
  · intro e he
    have he_intra : e ∈ intraEdges S := (mem_inter.mp he).2
    let i : Fin N := eEdge.symm ⟨e, he_intra⟩
    have hi_eq : (eEdge i : Sym2 V) = e := congrArg Subtype.val (eEdge.apply_symm_apply _)
    have hcount_F : (Finset.univ.filter (fun j : Fin r ↦ e ∈ F j)).card = used e := by
      have hEq : Finset.univ.filter (fun j : Fin r ↦ e ∈ F j) =
          Finset.univ.filter (fun j : Fin r ↦ i ∈ F₀ j) := by
        ext j
        simp only [F, mem_filter, mem_univ, true_and, mem_map]
        constructor
        · rintro ⟨i', hi', hEq'⟩
          have hii' : i' = i := eEdge.injective (Subtype.ext (hEq'.trans hi_eq.symm))
          rwa [← hii']
        · intro hi'; exact ⟨i, hi', hi_eq⟩
      rw [hEq, hF₀_count i, hi_eq]
      dsimp only [demand]; simp only [he, ↓reduceIte]
    have hcount_allow : (Finset.univ.filter (fun j : Fin r ↦ e ∈ E_allow j)).card =
        r - used e := by
      let A_set := Finset.univ.filter (fun j : Fin r ↦ e ∈ E_allow j)
      let B_set := Finset.univ.filter (fun j : Fin r ↦ e ∈ F j)
      have hEq : A_set = Finset.univ \ B_set := by
        ext j; simp [A_set, B_set, E_allow, he_intra]
      have hadd := Finset.card_sdiff_add_card_eq_card (subset_univ B_set)
      rw [← hEq, Finset.card_univ, Fintype.card_fin] at hadd
      have hb : B_set.card = used e := hcount_F
      change A_set.card = r - used e
      omega
    change (used e : ℝ≥0) / (r : ℝ≥0) + edgeLoad (fun T ↦ ∑ j : Fin r, α * wj j T) e ≤ 1
    rw [edgeLoad_sum]
    have hle_sum : ∑ j : Fin r, edgeLoad (fun T ↦ α * wj j T) e ≤
        ((r - used e : ℕ) : ℝ≥0) / (r : ℝ≥0) := by
      calc
        ∑ j : Fin r, edgeLoad (fun T ↦ α * wj j T) e
          = ∑ j : Fin r, α * edgeLoad (wj j) e :=
              Finset.sum_congr rfl fun j _ ↦ edgeLoad_smul _ _ _
        _ ≤ ∑ j : Fin r, (if e ∈ E_allow j then α else 0) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hmem : e ∈ E_allow j
              · simp only [hmem, ↓reduceIte]
                calc
                  α * edgeLoad (wj j) e ≤ α * 1 :=
                    mul_le_mul_of_nonneg_left (hwj_le j e) zero_le
                  _ = α := mul_one _
              · simp [hmem, hwj_zero j e hmem]
        _ = ((Finset.univ.filter (fun j : Fin r ↦ e ∈ E_allow j)).card : ℝ≥0) * α := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ((r - used e : ℕ) : ℝ≥0) / (r : ℝ≥0) := by
              rw [hcount_allow]; simp [α, div_eq_mul_inv]
    calc
      (used e : ℝ≥0) / (r : ℝ≥0) + ∑ j : Fin r, edgeLoad (fun T ↦ α * wj j T) e
        ≤ (used e : ℝ≥0) / (r : ℝ≥0) + ((r - used e : ℕ) : ℝ≥0) / (r : ℝ≥0) :=
          add_le_add le_rfl hle_sum
      _ = ((used e + (r - used e) : ℕ) : ℝ≥0) / (r : ℝ≥0) := by
          rw [← add_div]; push_cast; rfl
      _ = 1 := by
          rw [Nat.add_sub_of_le (hused_le e he)]
          exact div_self hr_ne_NN
  · have hsum_allow : ∑ j : Fin r, (E_allow j).card =
        r * S.card.choose 2 - (r * (graphEdgesIn Gᶜ S).card + ∑ e ∈ graphEdgesIn G S, used e) := by
      have h1 : ∀ j : Fin r, (E_allow j).card + (F j).card = S.card.choose 2 := by
        intro j
        rw [← card_intraEdges S]
        exact Finset.card_sdiff_add_card_eq_card (hF_sub j)
      have h2 : ∑ j : Fin r, (E_allow j).card + ∑ j : Fin r, (F j).card =
          r * S.card.choose 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ h1 j,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hsum_F : ∑ j : Fin r, (F j).card =
          r * (graphEdgesIn Gᶜ S).card + ∑ e ∈ graphEdgesIn G S, used e := by
        have hF_eq : ∀ j : Fin r, (F j).card = (F₀ j).card := fun j ↦ card_map _
        have hones : ∀ j : Fin r, (F₀ j).card = ∑ i : Fin N, (if i ∈ F₀ j then 1 else 0) := by
          intro j
          rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const,
            smul_eq_mul, mul_one]
        simp_rw [hF_eq, hones]
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin N,
            (∑ j : Fin r, (if i ∈ F₀ j then 1 else 0)) = demand (eEdge i : Sym2 V) := by
          intro i
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hF₀_count i]
        simp_rw [hinner]
        have heq_e : ∑ i : Fin N, demand (eEdge i : Sym2 V) = ∑ e ∈ intraEdges S, demand e := by
          rw [← Finset.sum_attach (intraEdges S) demand]
          exact Fintype.sum_equiv eEdge _ _ (fun _ ↦ rfl)
        exact heq_e.trans hsum_intra
      rw [hsum_F] at h2
      omega
    have hfw : 3 * fractionalWeight w =
        (1 / (r : ℝ)) * ∑ j : Fin r, 3 * fractionalWeight (wj j) := by
      change 3 * fractionalWeight (fun T ↦ ∑ j : Fin r, α * wj j T) = _
      rw [fractionalWeight_sum]
      simp_rw [fractionalWeight_smul]
      rw [← Finset.mul_sum]
      have hα : (α : ℝ) = 1 / (r : ℝ) := by simp [α]
      rw [hα, ← mul_assoc, mul_comm (3 : ℝ) (1 / (r : ℝ)), mul_assoc, Finset.mul_sum]
    rw [hfw]
    have hsum_wt : (∑ j : Fin r, ((E_allow j).card : ℝ)) - (r : ℝ) * ε ≤
        ∑ j : Fin r, 3 * fractionalWeight (wj j) := by
      have hle := Finset.sum_le_sum fun (j : Fin r) (_ : j ∈ Finset.univ) ↦ hwj_wt j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hle
      exact hle
    have hmiss_le : r * (graphEdgesIn Gᶜ S).card + ∑ e ∈ graphEdgesIn G S, used e ≤
        r * S.card.choose 2 := hmissing.trans (Nat.mul_le_mul_left r (choose_two_ge_sub_four hS))
    have hallow_R : (∑ j : Fin r, ((E_allow j).card : ℝ)) =
        (r : ℝ) * (S.card.choose 2 : ℝ) - (r : ℝ) * ((graphEdgesIn Gᶜ S).card : ℝ) -
          ∑ e ∈ graphEdgesIn G S, (used e : ℝ) := by
      rw [← Nat.cast_sum, hsum_allow, Nat.cast_sub hmiss_le]
      push_cast; ring
    have hdiv_sum : (1 / (r : ℝ)) * (∑ e ∈ graphEdgesIn G S, (used e : ℝ)) =
        ∑ e ∈ graphEdgesIn G S, (used e : ℝ) / (r : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by ring
    have hmul_ineq := mul_le_mul_of_nonneg_left hsum_wt (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rw [hallow_R] at hmul_ineq
    have hr_cancel : (1 / (r : ℝ)) * (r : ℝ) = 1 := one_div_mul_cancel hr_pos_R.ne'
    calc
      ((S.card.choose 2 : ℝ) - ((graphEdgesIn Gᶜ S).card : ℝ) -
          (∑ e ∈ graphEdgesIn G S, (used e : ℝ) / (r : ℝ))) - ε
        = (1 / (r : ℝ)) * ((r : ℝ) * (S.card.choose 2 : ℝ) -
            (r : ℝ) * ((graphEdgesIn Gᶜ S).card : ℝ) -
            (∑ e ∈ graphEdgesIn G S, (used e : ℝ)) - (r : ℝ) * ε) := by
            rw [mul_sub, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
              hr_cancel, hdiv_sum]
            ring
      _ ≤ (1 / (r : ℝ)) * ∑ j : Fin r, 3 * fractionalWeight (wj j) := hmul_ineq

end CyclicSlicingAndNFour

/-! ### 4. Proposition 4.1 (`prop:min-four-applicable`, `arXiv:2008.05311` L470–L521) -/

section PropMinFourApplicable

private lemma min_four_part_arith {a b n k : ℕ} (hn : 19 ≤ n) (hab : a + b = n)
    (hk : (k : ℝ) ≤ (n : ℝ) / 8)
    (hsq : ((a : ℝ) - (b : ℝ)) ^ 2 ≤ 5 * (n : ℝ) / 2)
    (hlow : (a.choose 2 : ℝ) + (b.choose 2 : ℝ) - 3 * (k : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4) :
    k + 4 ≤ a ∧ 7 ≤ a := by
  have hnR : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have habR : (a : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hab
  have hk4 : k + 4 ≤ a := by
    by_contra! hlt
    have ha_le : (a : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast (show a ≤ k + 3 by omega)
    have hdiff_ge : 3 * (n : ℝ) / 4 - 6 ≤ (b : ℝ) - (a : ℝ) := by linarith only [habR, ha_le, hk]
    have hpos : 0 < 3 * (n : ℝ) / 4 - 6 := by linarith only [hnR]
    nlinarith only [hnR, hsq, hdiff_ge, hpos]
  refine ⟨hk4, ?_⟩
  by_cases hk3 : 3 ≤ k
  · omega
  · by_contra! ha6
    have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    have ha_le6 : (a : ℝ) ≤ 6 := by exact_mod_cast (show a ≤ 6 by omega)
    have ha_ge4 : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 4 ≤ a by omega)
    have ha2 := two_mul_choose_two_real a
    have hb2 := two_mul_choose_two_real b
    have hprod_le : (a : ℝ) * ((n : ℝ) - (a : ℝ)) ≤ 6 * ((n : ℝ) - 6) := by
      nlinarith only [hnR, ha_le6, ha_ge4]
    nlinarith only [hnR, habR, hk_le2, ha2, hb2, hprod_le, hlow]

/-- **Proposition 4.1 of Gruslys–Letzter (`prop:min-four-applicable`, `L470–L521`)**. -/
theorem prop_min_four_applicable {V : Type*} [Fintype V] [DecidableEq V]
    (h_n_four : NFourHyp) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 19 ≤ Fintype.card V)
    (hfpack : fpack H ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 4)
    (X : Finset V) (hk : (bipartiteCutDefect Hᶜ X : ℝ) ≤ (Fintype.card V : ℝ) / 8) :
    (((X.card : ℝ) - ((Finset.univ \ X).card : ℝ)) ^ 2 ≤ 5 * (Fintype.card V : ℝ) / 2) ∧
    bipartiteCutDefect Hᶜ X + 4 ≤ X.card ∧
    bipartiteCutDefect Hᶜ X + 4 ≤ (Finset.univ \ X).card ∧
    7 ≤ X.card ∧ 7 ≤ (Finset.univ \ X).card := by
  classical
  let n := Fintype.card V
  let Y := Finset.univ \ X
  let k := bipartiteCutDefect Hᶜ X
  have hsum_XY : X.card + Y.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X)
    rw [Finset.card_univ] at h
    change Y.card + X.card = n at h
    omega
  have hk_sum : (graphEdgesIn Hᶜ X).card + (graphEdgesIn Hᶜ Y).card = k :=
    (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X).symm
  have hge3 : ∀ S : Finset V, (bipartiteCutDefect Hᶜ S : ℝ) ≤ (n : ℝ) / 8 → 3 ≤ S.card := by
    intro S hkS
    by_contra! hlt3
    let S' := Finset.univ \ S
    have hsumS : S.card + S'.card = n := by
      have h := Finset.card_sdiff_add_card_eq_card (subset_univ S)
      rw [Finset.card_univ] at h
      change S'.card + S.card = n at h
      omega
    have hS'_ge : n - 2 ≤ S'.card := by omega
    have hS'7 : 7 ≤ S'.card := by omega
    have hblue_S' : ((graphEdgesIn Hᶜ S').card : ℝ) ≤ (n : ℝ) / 8 := by
      have h1 : (graphEdgesIn Hᶜ S').card ≤ bipartiteCutDefect Hᶜ S := by
        rw [bipartiteCutDefect_eq_add_graphEdgesIn]
        change (graphEdgesIn Hᶜ S').card ≤ (graphEdgesIn Hᶜ S).card + (graphEdgesIn Hᶜ S').card
        omega
      exact (Nat.cast_le.mpr h1).trans hkS
    have hblue_le : (graphEdgesIn Hᶜ S').card ≤ S'.card - 4 := by
      have hreal : ((graphEdgesIn Hᶜ S').card : ℝ) ≤ ((S'.card - 4 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have h1 : ((n - 2 : ℕ) : ℝ) ≤ (S'.card : ℝ) := Nat.cast_le.mpr hS'_ge
        rw [Nat.cast_sub (by omega)] at h1
        have hnR : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast at h1 ⊢
        linarith only [hblue_S', h1, hnR]
      exact Nat.cast_le.mp hreal
    have hred_card : S'.card.choose 2 - (S'.card - 4) ≤ (graphEdgesIn H S').card := by
      have htot := card_graphEdgesIn_add_compl H S'; omega
    obtain ⟨w, hw_supp, _, hw_load, hw_wt⟩ :=
      exists_blob_decomposition h_n_four H S' hS'7 (graphEdgesIn H S') (Subset.refl _)
        hred_card (show (0 : ℝ) < 1 / 4 by norm_num)
    have hw_pack : IsFractionalTrianglePacking H w := ⟨fun T h ↦ (hw_supp T h).2, hw_load⟩
    have hnu_le : 3 * fractionalWeight w ≤ fpack H := by
      unfold fpack
      have h1 := hw_pack.fractionalWeight_le_nuStar
      have h2 := nuStar_nonneg Hᶜ
      linarith only [h1, h2]
    have hchoose_ge : ((n - 2).choose 2 : ℝ) ≤ (S'.card.choose 2 : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose 2 hS'_ge)
    have hchoose_val : 2 * ((n - 2).choose 2 : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have h2 := two_mul_choose_two_real (n - 2)
      rw [Nat.cast_sub (by omega)] at h2
      push_cast at h2
      linarith only [h2]
    have htot : ((graphEdgesIn H S').card : ℝ) + ((graphEdgesIn Hᶜ S').card : ℝ) =
        (S'.card.choose 2 : ℝ) := by exact_mod_cast card_graphEdgesIn_add_compl H S'
    have hnR : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    change fpack H ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 at hfpack
    nlinarith only [hnR, hblue_S', hw_wt, hnu_le, hchoose_ge, hchoose_val, htot, hfpack]
  have hX3 : 3 ≤ X.card := hge3 X hk
  have hY3 : 3 ≤ Y.card := hge3 Y (by rwa [bipartiteCutDefect_compl_set])
  obtain ⟨wX, hwX_supp, hwX_zero, hwX_load, hwX_wt⟩ := exists_complete_blob_red_packing H X hX3
  obtain ⟨wY, hwY_supp, hwY_zero, hwY_load, hwY_wt⟩ := exists_complete_blob_red_packing H Y hY3
  have hwXY : IsFractionalTrianglePacking H (fun T ↦ wX T + wY T) := by
    refine isFractionalTrianglePacking_add
      (fun T h ↦ (hwX_supp T h).2) (fun T h ↦ (hwY_supp T h).2) (fun e ↦ ?_)
    by_cases heX : e ∈ intraEdges X
    · have heY : e ∉ intraEdges Y :=
        Finset.disjoint_left.mp (disjoint_intraEdges disjoint_sdiff_self_right) heX
      rw [hwY_zero e heY, add_zero]; exact hwX_load e
    · rw [hwX_zero e heX, zero_add]; exact hwY_load e
  have hpack_lower :
      (X.card.choose 2 : ℝ) + (Y.card.choose 2 : ℝ) - 3 * (k : ℝ) ≤ fpack H := by
    have h1 : 3 * fractionalWeight (fun T ↦ wX T + wY T) ≤ fpack H := by
      unfold fpack
      have ha := hwXY.fractionalWeight_le_nuStar
      have hb := nuStar_nonneg Hᶜ
      linarith only [ha, hb]
    rw [fractionalWeight_add] at h1
    have hk_cast : ((graphEdgesIn Hᶜ X).card : ℝ) + ((graphEdgesIn Hᶜ Y).card : ℝ) = (k : ℝ) := by
      exact_mod_cast hk_sum
    linarith only [h1, hwX_wt, hwY_wt, hk_cast]
  have hchoose_XY := add_choose_two_eq_sq_diff hsum_XY
  change fpack H ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 at hfpack
  change (k : ℝ) ≤ (n : ℝ) / 8 at hk
  have hdiff_sq : ((X.card : ℝ) - (Y.card : ℝ)) ^ 2 ≤ 5 * (n : ℝ) / 2 := by
    linarith only [hpack_lower, hchoose_XY, hfpack, hk]
  have hX_out := min_four_part_arith hn hsum_XY hk hdiff_sq (hpack_lower.trans hfpack)
  have hY_out := min_four_part_arith hn (add_comm X.card Y.card ▸ hsum_XY) hk
    (by linarith only [hdiff_sq, show ((Y.card : ℝ) - (X.card : ℝ)) ^ 2 =
      ((X.card : ℝ) - (Y.card : ℝ)) ^ 2 by ring])
    (by rw [add_comm (Y.card.choose 2 : ℝ)]; exact hpack_lower.trans hfpack)
  exact ⟨hdiff_sq, hX_out.1, hY_out.1, hX_out.2, hY_out.2⟩

end PropMinFourApplicable

/-! ### 5. Proposition 4.2 (`prop:cover-k-triangles`, `arXiv:2008.05311` L482–L616) -/

section PropCoverKTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M : Finset (Sym2 V)` is a matching between `X₁` and `X₂`: every edge in `M` has one endpoint
in `X₁` and one in `X₂`, and distinct edges in `M` share no vertices. -/
def IsCrossMatching (X₁ X₂ : Finset V) (M : Finset (Sym2 V)) : Prop :=
  M ⊆ crossEdges X₁ X₂ ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- A triangle `T : Finset V` is a cross triangle wrt `(X₁, X₂)` if it meets both `X₁` and `X₂`. -/
def IsCrossTriangle (X₁ X₂ : Finset V) (T : Finset V) : Prop :=
  (T ∩ X₁).Nonempty ∧ (T ∩ X₂).Nonempty

lemma crossEdges_comm (X Y : Finset V) : crossEdges X Y = crossEdges Y X := by
  ext e
  simp only [crossEdges, mem_filter]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, Sym2.eq_swap⟩
  · rintro ⟨y, hy, x, hx, rfl⟩; exact ⟨x, hx, y, hy, Sym2.eq_swap⟩

omit [Fintype V] in
lemma triangleEdges_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_triangleEdges_iff]
    simp only [mem_insert, mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨hxy, hx, hy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact False.elim (hxy rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact False.elim (hxy rfl)
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨hac, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨hac.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩

lemma isCrossMatching_partner_card_le_one {X₁ X₂ : Finset V} {M : Finset (Sym2 V)}
    (hM : IsCrossMatching X₁ X₂ M) (u : V) (U : Finset V) :
    (U.filter (fun v ↦ s(u, v) ∈ M)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  have hm₁ := (mem_filter.mp hv₁).2
  have hm₂ := (mem_filter.mp hv₂).2
  by_contra hne
  have hne_e : s(u, v₁) ≠ s(u, v₂) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne rfl
  exact hM.2 s(u, v₁) hm₁ s(u, v₂) hm₂ hne_e u ⟨by simp, by simp⟩

lemma crossTriangle_unique_intra_edge {X₁ X₂ : Finset V}
    (hdisj : Disjoint X₁ X₂) (huniv : X₁ ∪ X₂ = Finset.univ)
    {T : Finset V} (hcard : T.card = 3) (hcross : IsCrossTriangle X₁ X₂ T) :
    ((T ∩ X₁).card = 2 ∧ (T ∩ X₂).card = 1 ∧
      (∃! e : Sym2 V, e ∈ triangleEdges T ∧ (e ∈ intraEdges X₁ ∨ e ∈ intraEdges X₂)) ∧
      (∀ e ∈ triangleEdges T, e ∉ intraEdges X₂)) ∨
    ((T ∩ X₁).card = 1 ∧ (T ∩ X₂).card = 2 ∧
      (∃! e : Sym2 V, e ∈ triangleEdges T ∧ (e ∈ intraEdges X₁ ∨ e ∈ intraEdges X₂)) ∧
      (∀ e ∈ triangleEdges T, e ∉ intraEdges X₁)) := by
  have hpart : (T ∩ X₁).card + (T ∩ X₂).card = 3 := by
    rw [← card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right hdisj),
      ← inter_union_distrib_left, huniv, inter_univ, hcard]
  have h1 : 1 ≤ (T ∩ X₁).card := Finset.card_pos.mpr hcross.1
  have h2 : 1 ≤ (T ∩ X₂).card := Finset.card_pos.mpr hcross.2
  have hcases : ((T ∩ X₁).card = 2 ∧ (T ∩ X₂).card = 1) ∨
      ((T ∩ X₁).card = 1 ∧ (T ∩ X₂).card = 2) := by omega
  have hno_two_in_card_one : ∀ {S : Finset V}, (T ∩ S).card = 1 →
      ∀ e ∈ triangleEdges T, e ∉ intraEdges S := by
    intro S hc1 e heT heS
    induction e using Sym2.ind with
    | _ a b =>
      have hte := mem_triangleEdges_iff.mp heT
      have hin := mem_intraEdges_iff.mp heS
      have hsub : {a, b} ⊆ T ∩ S := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hte.2.1, hin.2.1⟩
        · exact mem_inter.mpr ⟨hte.2.2, hin.2.2⟩
      have hle := Finset.card_le_card hsub
      rw [card_pair hte.1, hc1] at hle
      omega
  rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · left
    obtain ⟨u, v, huv, hTX1⟩ := Finset.card_eq_two.mp hc1
    have hu := mem_inter.mp (show u ∈ T ∩ X₁ by rw [hTX1]; simp)
    have hv := mem_inter.mp (show v ∈ T ∩ X₁ by rw [hTX1]; simp)
    have hnot2 := hno_two_in_card_one hc2
    refine ⟨hc1, hc2, ⟨s(u, v), ⟨mem_triangleEdges_iff.mpr ⟨huv, hu.1, hv.1⟩,
      Or.inl (mem_intraEdges_iff.mpr ⟨huv, hu.2, hv.2⟩)⟩, ?_⟩, hnot2⟩
    intro e ⟨heT, heIntra⟩
    rcases heIntra with he1 | he2
    · induction e using Sym2.ind with
      | _ a b =>
        have hte := mem_triangleEdges_iff.mp heT
        have hin := mem_intraEdges_iff.mp he1
        have ha : a ∈ ({u, v} : Finset V) := hTX1 ▸ mem_inter.mpr ⟨hte.2.1, hin.2.1⟩
        have hb : b ∈ ({u, v} : Finset V) := hTX1 ▸ mem_inter.mpr ⟨hte.2.2, hin.2.2⟩
        simp only [mem_insert, mem_singleton] at ha hb
        rw [Sym2.eq_iff]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact False.elim (hte.1 rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hte.1 rfl)
    · exact False.elim (hnot2 e heT he2)
  · right
    obtain ⟨u, v, huv, hTX2⟩ := Finset.card_eq_two.mp hc2
    have hu := mem_inter.mp (show u ∈ T ∩ X₂ by rw [hTX2]; simp)
    have hv := mem_inter.mp (show v ∈ T ∩ X₂ by rw [hTX2]; simp)
    have hnot1 := hno_two_in_card_one hc1
    refine ⟨hc1, hc2, ⟨s(u, v), ⟨mem_triangleEdges_iff.mpr ⟨huv, hu.1, hv.1⟩,
      Or.inr (mem_intraEdges_iff.mpr ⟨huv, hu.2, hv.2⟩)⟩, ?_⟩, hnot1⟩
    intro e ⟨heT, heIntra⟩
    rcases heIntra with he1 | he2
    · exact False.elim (hnot1 e heT he1)
    · induction e using Sym2.ind with
      | _ a b =>
        have hte := mem_triangleEdges_iff.mp heT
        have hin := mem_intraEdges_iff.mp he2
        have ha : a ∈ ({u, v} : Finset V) := hTX2 ▸ mem_inter.mpr ⟨hte.2.1, hin.2.1⟩
        have hb : b ∈ ({u, v} : Finset V) := hTX2 ▸ mem_inter.mpr ⟨hte.2.2, hin.2.2⟩
        simp only [mem_insert, mem_singleton] at ha hb
        rw [Sym2.eq_iff]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact False.elim (hte.1 rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hte.1 rfl)

/-- Every finite set `S : Finset V` admits `S.card / 2` pairwise vertex-disjoint pairs in `S`. -/
lemma exists_disjoint_pairs (S : Finset V) :
    ∃ E : Finset (Sym2 V),
      E ⊆ intraEdges S ∧
      E.card = S.card / 2 ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) := by
  classical
  let m := S.card
  let eS : Fin m ≃ {v : V // v ∈ S} := S.equivFin.symm
  let emb : Fin m ↪ V := ⟨fun i ↦ (eS i : V), fun i j h ↦ eS.injective (Subtype.ext h)⟩
  let pairFn : Fin (m / 2) ↪ Sym2 V :=
    { toFun := fun q ↦ s(emb ⟨2 * q.val, by omega⟩, emb ⟨2 * q.val + 1, by omega⟩)
      inj' := by
        intro q₁ q₂ hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hi := congrArg Fin.val (emb.injective h1); ext; dsimp only at hi; omega
        · have hi := congrArg Fin.val (emb.injective h1); dsimp only at hi; omega }
  refine ⟨Finset.univ.map pairFn, ?_, by simp [m], ?_⟩
  · intro e he
    obtain ⟨q, _, rfl⟩ := mem_map.mp he
    refine mem_intraEdges_iff.mpr ⟨?_, (eS _).2, (eS _).2⟩
    intro hEq
    have hi := congrArg Fin.val (emb.injective hEq)
    dsimp only at hi; omega
  · intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    obtain ⟨q₁, _, rfl⟩ := mem_map.mp he₁
    obtain ⟨q₂, _, rfl⟩ := mem_map.mp he₂
    have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (congrArg pairFn h)
    have hv₁' : v ∈ s(emb ⟨2 * q₁.val, by omega⟩, emb ⟨2 * q₁.val + 1, by omega⟩) := hv₁
    have hv₂' : v ∈ s(emb ⟨2 * q₂.val, by omega⟩, emb ⟨2 * q₂.val + 1, by omega⟩) := hv₂
    rw [Sym2.mem_iff] at hv₁' hv₂'
    rcases hv₁' with rfl | rfl <;> rcases hv₂' with h | h
    · have hi := congrArg Fin.val (emb.injective h); exact hq_ne (Fin.ext (by dsimp only at hi; omega))
    · have hi := congrArg Fin.val (emb.injective h); dsimp only at hi; omega
    · have hi := congrArg Fin.val (emb.injective h); dsimp only at hi; omega
    · have hi := congrArg Fin.val (emb.injective h); exact hq_ne (Fin.ext (by dsimp only at hi; omega))

/-- Every edge set `B ⊆ intraEdges S` admits a vertex cover `C ⊆ S` with `C.card ≤ B.card`. -/
lemma exists_vertex_cover_le_card (S : Finset V) (B : Finset (Sym2 V)) (hB : B ⊆ intraEdges S) :
    ∃ C : Finset V, C ⊆ S ∧ C.card ≤ B.card ∧
      ∀ u ∈ S \ C, ∀ v ∈ S \ C, s(u, v) ∉ B := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp, fun _ _ _ _ h ↦ notMem_empty _ h⟩
  | @insert e B' he_not ih =>
    obtain ⟨C', hC'S, hC'card, hC'cov⟩ := ih (Subset.trans (subset_insert _ _) hB)
    have heS : e ∈ intraEdges S := hB (mem_insert_self _ _)
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      have hin := mem_intraEdges_iff.mp heS
      refine ⟨insert u₀ C', insert_subset_iff.mpr ⟨hin.2.1, hC'S⟩, ?_, ?_⟩
      · calc
          (insert u₀ C').card ≤ C'.card + 1 := Finset.card_insert_le _ _
          _ ≤ B'.card + 1 := Nat.add_le_add_right hC'card 1
          _ = (insert s(u₀, v₀) B').card := (card_insert_of_notMem he_not).symm
      · intro u hu v hv hmem
        have hu' := mem_sdiff.mp hu
        have hv' := mem_sdiff.mp hv
        rcases mem_insert.mp hmem with hEq | hB'
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu'.2 (mem_insert_self _ _)
          · exact hv'.2 (mem_insert_self _ _)
        · exact hC'cov u (mem_sdiff.mpr ⟨hu'.1, fun h ↦ hu'.2 (mem_insert_of_mem h)⟩)
            v (mem_sdiff.mpr ⟨hv'.1, fun h ↦ hv'.2 (mem_insert_of_mem h)⟩) hB'

/-- Attaching an apex vertex `apex ∉ U_sub` to pairwise vertex-disjoint pairs `E ⊆ intraEdges U_sub`. -/
lemma attach_pairs_trianglePacking (G : SimpleGraph V) [DecidableRel G.Adj]
    {apex : V} {U_sub : Finset V} {E : Finset (Sym2 V)}
    (hapex_not : apex ∉ U_sub) (hE_sub : E ⊆ intraEdges U_sub)
    (hE_disj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂))
    (hE_red : ∀ e ∈ E, e ∈ G.edgeFinset)
    (hapex_adj : ∀ u ∈ U_sub, G.Adj apex u) :
    let P := E.image (fun e ↦ Finset.univ.filter (fun z ↦ z = apex ∨ z ∈ e))
    P.card = E.card ∧
    IsTrianglePacking G P ∧
    (∀ T ∈ P, apex ∈ T ∧ T ⊆ insert apex U_sub ∧ (T ∩ U_sub).card = 2) := by
  classical
  let mkT (e : Sym2 V) : Finset V := Finset.univ.filter (fun z ↦ z = apex ∨ z ∈ e)
  have hmkT_eq : ∀ u v : V, mkT s(u, v) = {apex, u, v} := by
    intro u v; ext z
    simp [mkT, Sym2.mem_iff]
  have hmkT_inter : ∀ {u v : V}, s(u, v) ∈ E → mkT s(u, v) ∩ U_sub = {u, v} ∧ u ≠ v := by
    intro u v he
    have hin := mem_intraEdges_iff.mp (hE_sub he)
    rw [hmkT_eq]
    refine ⟨?_, hin.1⟩
    ext z; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hz⟩
      · exact False.elim (hapex_not hz)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hin.2.1⟩
      · exact ⟨Or.inr (Or.inr rfl), hin.2.2⟩
  have hinj : Set.InjOn mkT (E : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hp₁ := hmkT_inter he₁
        have hp₂ := hmkT_inter he₂
        have hint : ({u₁, v₁} : Finset V) = {u₂, v₂} := by rw [← hp₁.1, ← hp₂.1, hEq]
        have hm1 : u₁ ∈ ({u₂, v₂} : Finset V) := hint ▸ by simp
        have hm2 : v₁ ∈ ({u₂, v₂} : Finset V) := hint ▸ by simp
        simp only [mem_insert, mem_singleton] at hm1 hm2
        rw [Sym2.eq_iff]
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact False.elim (hp₁.2 rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hp₁.2 rfl)
  refine ⟨Finset.card_image_of_injOn hinj, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨e, heE, rfl⟩ := mem_image.mp hT
    induction e using Sym2.ind with
    | _ u v =>
      have hin := mem_intraEdges_iff.mp (hE_sub heE)
      change G.IsNClique 3 (mkT s(u, v))
      rw [hmkT_eq, is3Clique_iff]
      exact ⟨apex, u, v, hapex_adj u hin.2.1, hapex_adj v hin.2.2,
        mem_edgeFinset.mp (hE_red _ heE), rfl⟩
  · intro T₁ h₁ T₂ h₂ hne
    obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp h₁
    obtain ⟨e₂, he₂, rfl⟩ := mem_image.mp h₂
    have he_ne : e₁ ≠ e₂ := fun h ↦ hne (by rw [h])
    have hsub_ap : mkT e₁ ∩ mkT e₂ ⊆ {apex} := by
      intro z hz
      simp only [mkT, mem_inter, mem_filter, mem_univ, true_and, mem_singleton] at hz ⊢
      rcases hz with ⟨hz1 | hz1, hz2 | hz2⟩
      · exact hz1
      · exact hz1
      · exact hz2
      · exact False.elim (hE_disj e₁ he₁ e₂ he₂ he_ne z ⟨hz1, hz2⟩)
    exact (Finset.card_le_card hsub_ap).trans (by simp)
  · intro T hT
    obtain ⟨e, heE, rfl⟩ := mem_image.mp hT
    induction e using Sym2.ind with
    | _ u v =>
      have hp := hmkT_inter heE
      have hin := mem_intraEdges_iff.mp (hE_sub heE)
      refine ⟨?_, ?_, by change (mkT s(u, v) ∩ U_sub).card = 2; rw [hp.1, card_pair hp.2]⟩
      · change apex ∈ mkT s(u, v); rw [hmkT_eq]; simp
      · change mkT s(u, v) ⊆ insert apex U_sub
        rw [hmkT_eq]
        intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hin.2.1
        · exact Or.inr hin.2.2

/-- Uniform-clique star fractional packing (`arXiv:2008.05311` L585, avoiding Hamilton cycles!). -/
lemma exists_clique_star_rational_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {A : Finset V} (ha_not : a ∉ A)
    (hA_clique : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (ha_adj : ∀ u ∈ A, G.Adj a u) :
    ∃ (r : ℕ) (num : Finset V → ℕ),
      1 ≤ r ∧
      (∀ T, num T ≠ 0 → ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ T = {a, u, v} ∧ G.IsNClique 3 T) ∧
      (∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ r) ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        (∑ T : Finset V with s(u, v) ∈ triangleEdges T, num T) ≤ 1) ∧
      2 * (∑ T : Finset V, (num T : ℝ)) =
        (r : ℝ) * ((A.card : ℝ) - (if A.card = 1 then (1 : ℝ) else 0)) ∧
      (2 ≤ A.card → r = A.card - 1) := by
  classical
  by_cases hA2 : 2 ≤ A.card
  · let r := A.card - 1
    have hr1 : 1 ≤ r := by omega
    let starTris : Finset (Finset V) := (A.powersetCard 2).image (insert a)
    let num (T : Finset V) : ℕ := if T ∈ starTris then 1 else 0
    have hinj_insert : Set.InjOn (insert a) (A.powersetCard 2 : Set (Finset V)) := by
      intro P₁ hP₁ P₂ hP₂ hEq
      rw [Finset.mem_coe, mem_powersetCard] at hP₁ hP₂
      have ha₁ : a ∉ P₁ := fun h ↦ ha_not (hP₁.1 h)
      have ha₂ : a ∉ P₂ := fun h ↦ ha_not (hP₂.1 h)
      have her := congrArg (fun S : Finset V ↦ S.erase a) hEq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using her
    have hmem_star_iff : ∀ {T : Finset V}, T ∈ starTris ↔
        ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ T = {a, u, v} := by
      intro T
      simp only [starTris, mem_image, mem_powersetCard]
      constructor
      · rintro ⟨P, ⟨hPA, hc2⟩, rfl⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
        exact ⟨u, hPA (by simp), v, hPA (by simp), huv, rfl⟩
      · rintro ⟨u, huA, v, hvA, huv, rfl⟩
        refine ⟨{u, v}, ⟨?_, card_pair huv⟩, rfl⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
    have hsum_filter : ∀ e : Sym2 V,
        (∑ T : Finset V with e ∈ triangleEdges T, num T) =
          (starTris.filter (fun T ↦ e ∈ triangleEdges T)).card := by
      intro e
      simp only [num, ← Finset.sum_filter]
      have hEq : ((Finset.univ : Finset (Finset V)).filter (fun T ↦ e ∈ triangleEdges T)).filter
          (fun T ↦ T ∈ starTris) = starTris.filter (fun T ↦ e ∈ triangleEdges T) := by
        ext T; simp [and_comm]
      rw [hEq, Finset.sum_const, smul_eq_mul, mul_one]
    have hintra_le : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        (starTris.filter (fun T ↦ s(u, v) ∈ triangleEdges T)).card ≤ 1 := by
      intro u huA v hvA huv
      refine Finset.card_le_one.mpr fun T₁ h₁ T₂ h₂ ↦ ?_
      have hf₁ := mem_filter.mp h₁
      have hf₂ := mem_filter.mp h₂
      obtain ⟨u₁, hu₁, v₁, hv₁, huv₁, rfl⟩ := hmem_star_iff.mp hf₁.1
      obtain ⟨u₂, hu₂, v₂, hv₂, huv₂, rfl⟩ := hmem_star_iff.mp hf₂.1
      have hte₁ := mem_triangleEdges_iff.mp hf₁.2
      have hte₂ := mem_triangleEdges_iff.mp hf₂.2
      have hau_not : a ∉ ({u, v} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ ha_not (h ▸ huA), fun h ↦ ha_not (h ▸ hvA)⟩
      have hc_auv : ({a, u, v} : Finset V).card = 3 := by
        rw [card_insert_of_notMem hau_not, card_pair huv]
      have hEq1 : ({a, u, v} : Finset V) = {a, u₁, v₁} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
        · simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · simp
          · exact hte₁.2.1
          · exact hte₁.2.2
        · have ha₁ : a ∉ ({u₁, v₁} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h ↦ ha_not (h ▸ hu₁), fun h ↦ ha_not (h ▸ hv₁)⟩
          rw [card_insert_of_notMem ha₁, card_pair huv₁, hc_auv]
      have hEq2 : ({a, u, v} : Finset V) = {a, u₂, v₂} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
        · simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · simp
          · exact hte₂.2.1
          · exact hte₂.2.2
        · have ha₂ : a ∉ ({u₂, v₂} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h ↦ ha_not (h ▸ hu₂), fun h ↦ ha_not (h ▸ hv₂)⟩
          rw [card_insert_of_notMem ha₂, card_pair huv₂, hc_auv]
      exact hEq1.symm.trans hEq2
    refine ⟨r, num, hr1, ?_, ?_, ?_, ?_, fun _ ↦ rfl⟩
    · intro T hne
      have hmem : T ∈ starTris := by by_contra hnot; simp [num, hnot] at hne
      obtain ⟨u, huA, v, hvA, huv, rfl⟩ := hmem_star_iff.mp hmem
      refine ⟨u, huA, v, hvA, huv, rfl, ?_⟩
      rw [is3Clique_iff]
      exact ⟨a, u, v, ha_adj u huA, ha_adj v hvA, hA_clique u huA v hvA huv, rfl⟩
    · intro e
      rw [hsum_filter]
      induction e using Sym2.ind with
      | _ x y =>
        have hapex_le : ∀ w ∈ A,
            (starTris.filter (fun T ↦ s(a, w) ∈ triangleEdges T)).card ≤ r := by
          intro w hwA
          have hsub_img : starTris.filter (fun T ↦ s(a, w) ∈ triangleEdges T) ⊆
              (A.erase w).image (fun z ↦ ({a, w, z} : Finset V)) := by
            intro T hT
            have hf := mem_filter.mp hT
            obtain ⟨u, huA, v, hvA, huv, rfl⟩ := hmem_star_iff.mp hf.1
            have hte := mem_triangleEdges_iff.mp hf.2
            have hwa : w ≠ a := fun h ↦ ha_not (h ▸ hwA)
            have hw_uv : w = u ∨ w = v := by
              have hmem := hte.2.2
              simp only [mem_insert, mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl
              · exact False.elim (hwa rfl)
              · exact Or.inl rfl
              · exact Or.inr rfl
            rw [mem_image]
            rcases hw_uv with rfl | rfl
            · exact ⟨v, mem_erase.mpr ⟨huv.symm, hvA⟩, rfl⟩
            · refine ⟨u, mem_erase.mpr ⟨huv, huA⟩, ?_⟩
              ext q; simp only [mem_insert, mem_singleton]; tauto
          calc
            (starTris.filter (fun T ↦ s(a, w) ∈ triangleEdges T)).card
              ≤ ((A.erase w).image (fun z ↦ ({a, w, z} : Finset V))).card :=
                Finset.card_le_card hsub_img
            _ ≤ (A.erase w).card := Finset.card_image_le
            _ = r := card_erase_of_mem hwA
        have hempty_of_outside : ∀ {p q : V}, (p = q ∨ p ∉ insert a A ∨ q ∉ insert a A) →
            (starTris.filter (fun T ↦ s(p, q) ∈ triangleEdges T)).card = 0 := by
          intro p q hout
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T hT hmem
          obtain ⟨u, huA, v, hvA, _, rfl⟩ := hmem_star_iff.mp hT
          have hte := mem_triangleEdges_iff.mp hmem
          have hsub_ins : ({a, u, v} : Finset V) ⊆ insert a A := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr huA
            · exact Or.inr hvA
          rcases hout with rfl | hp | hq
          · exact hte.1 rfl
          · exact hp (hsub_ins hte.2.1)
          · exact hq (hsub_ins hte.2.2)
        by_cases hxy : x = y
        · rw [hempty_of_outside (Or.inl hxy)]; exact Nat.zero_le _
        · by_cases hx_in : x ∈ insert a A
          · by_cases hy_in : y ∈ insert a A
            · rcases mem_insert.mp hx_in with rfl | hxA
              · rcases mem_insert.mp hy_in with rfl | hyA
                · exact False.elim (hxy rfl)
                · exact hapex_le y hyA
              · rcases mem_insert.mp hy_in with rfl | hyA
                · rw [Sym2.eq_swap]; exact hapex_le x hxA
                · exact (hintra_le x hxA y hyA hxy).trans hr1
            · rw [hempty_of_outside (Or.inr (Or.inr hy_in))]; exact Nat.zero_le _
          · rw [hempty_of_outside (Or.inr (Or.inl hx_in))]; exact Nat.zero_le _
    · intro u huA v hvA huv
      rw [hsum_filter]
      exact hintra_le u huA v hvA huv
    · have hne1 : A.card ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, sub_zero]
      have hcard_star : starTris.card = A.card.choose 2 := by
        dsimp only [starTris]
        rw [Finset.card_image_of_injOn hinj_insert, Finset.card_powersetCard]
      have hsum_R : (∑ T : Finset V, (num T : ℝ)) = (starTris.card : ℝ) := by
        have hite : ∀ T : Finset V, ((num T : ℕ) : ℝ) = if T ∈ starTris then (1 : ℝ) else 0 := by
          intro T; dsimp only [num]; split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_R, hcard_star]
      have hmul : 2 * A.card.choose 2 = r * A.card := by
        dsimp only [r]
        rw [mul_comm (A.card - 1) A.card]
        exact two_mul_choose_two A.card
      have hcast : ((2 * A.card.choose 2 : ℕ) : ℝ) = ((r * A.card : ℕ) : ℝ) :=
        congrArg Nat.cast hmul
      push_cast at hcast
      exact hcast
  · refine ⟨1, fun _ ↦ 0, le_rfl, by simp, by simp, by simp, ?_, fun h ↦ absurd h hA2⟩
    have hc : A.card = 0 ∨ A.card = 1 := by omega
    rcases hc with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Master rational cross-red packing inequality (`eq:packing` + per-side caps `L₁, L₂`, `L532–L549`). -/
private lemma rational_cross_packing_bound
    (h_n_four : NFourHyp) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 22 ≤ Fintype.card V)
    (hfpack : fpack H ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 4)
    (X₁ : Finset V) (hX₂_le_X₁ : (Finset.univ \ X₁).card ≤ X₁.card)
    (hk : (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ (Fintype.card V : ℝ) / 8)
    {m : ℕ} (hm_nu : (m : ℝ) ≤ nuStar Hᶜ)
    {r : ℕ} (hr : 1 ≤ r) (num : Finset V → ℕ)
    (hsupp : ∀ T, num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ (Finset.univ \ X₁) T)
    (hload : ∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ r) :
    (2 * (∑ T : Finset V, (num T : ℝ)) ≤
      (r : ℝ) * ((Fintype.card V : ℝ) / 4 - 3 * (m : ℝ) + (bipartiteCutDefect Hᶜ X₁ : ℝ) -
        (((X₁.card : ℝ) - ((Finset.univ \ X₁).card : ℝ)) ^ 2) / 4)) ∨
    (r * ((Finset.univ \ X₁).card - 4 - (graphEdgesIn Hᶜ (Finset.univ \ X₁)).card) <
        (∑ T : Finset V with (T ∩ X₁).card ≠ 2, num T) ∧
      Fintype.card V = 24 ∧ (graphEdgesIn Hᶜ X₁).card = 0 ∧
      (graphEdgesIn Hᶜ (Finset.univ \ X₁)).card = 3 ∧ m = 0 ∧
      X₁.card = 13 ∧ (Finset.univ \ X₁).card = 11) := by
  classical
  let X₂ := Finset.univ \ X₁
  let n := Fintype.card V
  let k := bipartiteCutDefect Hᶜ X₁
  let k₁ := (graphEdgesIn Hᶜ X₁).card
  let k₂ := (graphEdgesIn Hᶜ X₂).card
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have huniv_X : X₁ ∪ X₂ = Finset.univ := by ext v; simp [X₂]
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ] at h; change X₂.card + X₁.card = n at h; omega
  have hk_eq : k₁ + k₂ = k := (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  obtain ⟨_, hk4_X₁, hk4_X₂, h7_X₁, h7_X₂⟩ :=
    prop_min_four_applicable h_n_four H (by omega) hfpack X₁ hk
  change 22 ≤ n at hn
  change X₂.card ≤ X₁.card at hX₂_le_X₁
  change k + 4 ≤ X₁.card at hk4_X₁
  change k + 4 ≤ X₂.card at hk4_X₂
  change 7 ≤ X₂.card at h7_X₂
  let num₁ : Finset V → ℕ := fun T ↦ if (T ∩ X₁).card = 2 then num T else 0
  let num₂ : Finset V → ℕ := fun T ↦ if (T ∩ X₁).card ≠ 2 then num T else 0
  let S₁ : ℕ := ∑ T : Finset V, num₁ T
  let S₂ : ℕ := ∑ T : Finset V, num₂ T
  let L₁ : ℕ := X₁.card - 4 - k₁
  let L₂ : ℕ := X₂.card - 4 - k₂
  have hL₁_cast : (L₁ : ℝ) = (X₁.card : ℝ) - 4 - (k₁ : ℝ) := by
    dsimp only [L₁]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  have hL₂_cast : (L₂ : ℝ) = (X₂.card : ℝ) - 4 - (k₂ : ℝ) := by
    dsimp only [L₂]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  let p₁ : ℕ := if r * L₁ < S₁ then r * L₁ else 1
  let q₁ : ℕ := if r * L₁ < S₁ then S₁ else 1
  let p₂ : ℕ := if r * L₂ < S₂ then r * L₂ else 1
  let q₂ : ℕ := if r * L₂ < S₂ then S₂ else 1
  have hpq₁ : p₁ ≤ q₁ ∧ 1 ≤ q₁ ∧ p₁ * S₁ ≤ r * q₁ * L₁ := by
    dsimp only [p₁, q₁]; split_ifs with h1
    · exact ⟨le_of_lt h1, by omega, by linarith⟩
    · have hle : S₁ ≤ r * L₁ := le_of_not_gt h1
      exact ⟨le_rfl, le_rfl, by linarith⟩
  have hpq₂ : p₂ ≤ q₂ ∧ 1 ≤ q₂ ∧ p₂ * S₂ ≤ r * q₂ * L₂ := by
    dsimp only [p₂, q₂]; split_ifs with h2
    · exact ⟨le_of_lt h2, by omega, by linarith⟩
    · have hle : S₂ ≤ r * L₂ := le_of_not_gt h2
      exact ⟨le_rfl, le_rfl, by linarith⟩
  let R : ℕ := r * q₁ * q₂
  have hR1 : 1 ≤ R := by
    have : 1 * 1 * 1 ≤ r * q₁ * q₂ := Nat.mul_le_mul (Nat.mul_le_mul hr hpq₁.2.1) hpq₂.2.1
    omega
  let G_num : Finset V → ℕ := fun T ↦ (p₁ * q₂) * num₁ T + (q₁ * p₂) * num₂ T
  have hG_supp : ∀ T, G_num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ X₂ T := by
    intro T hne
    exact hsupp T (fun h0 ↦ by simp [G_num, num₁, num₂, h0] at hne)
  have hG_load : ∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, G_num T) ≤ R := by
    intro e
    calc
      (∑ T : Finset V with e ∈ triangleEdges T, G_num T)
        ≤ ∑ T : Finset V with e ∈ triangleEdges T, (q₁ * q₂) * num T := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          dsimp only [G_num, num₁, num₂]
          by_cases hc : (T ∩ X₁).card = 2
          · simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false, mul_zero, add_zero]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpq₁.1)
          · simp only [hc, ↓reduceIte, ne_eq, not_false_eq_true, mul_zero, zero_add]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpq₂.1)
      _ = (q₁ * q₂) * ∑ T : Finset V with e ∈ triangleEdges T, num T := (Finset.mul_sum _ _ _).symm
      _ ≤ (q₁ * q₂) * r := Nat.mul_le_mul_left _ (hload e)
      _ = R := by dsimp only [R]; ring
  let used₁ : Sym2 V → ℕ := fun e ↦ ∑ T : Finset V with e ∈ triangleEdges T, G_num T
  have hsum_used₁ : ∑ e ∈ graphEdgesIn H X₁, used₁ e = (p₁ * q₂) * S₁ := by
    dsimp only [used₁, S₁]
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h0 : num T = 0
    · simp [G_num, num₁, num₂, h0]
    · obtain ⟨hcl, hcr⟩ := hsupp T h0
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq hcr with
        ⟨hc2, _, ⟨e₀, ⟨he₀T, he₀I⟩, he_uniq⟩, hn2⟩ | ⟨hc1, _, _, hn1⟩
      · have he₀_in : e₀ ∈ graphEdgesIn H X₁ := by
          rcases he₀I with h1 | h2
          · refine mem_inter.mpr ⟨?_, h1⟩
            induction e₀ using Sym2.ind with
            | _ u v =>
              have hte := mem_triangleEdges_iff.mp he₀T
              exact mem_edgeFinset.mpr (hcl.isClique hte.2.1 hte.2.2 hte.1)
          · exact False.elim (hn2 e₀ he₀T h2)
        have hsingle : ∀ e ∈ graphEdgesIn H X₁,
            (if e ∈ triangleEdges T then G_num T else 0) =
              if e = e₀ then (p₁ * q₂) * num₁ T else 0 := by
          intro e he
          by_cases heT : e ∈ triangleEdges T
          · have heq : e = e₀ := he_uniq e ⟨heT, Or.inl (mem_inter.mp he).2⟩
            subst heq; simp [G_num, num₁, num₂, hc2, he₀T]
          · have hne : e ≠ e₀ := fun h ↦ heT (h ▸ he₀T)
            simp [heT, hne]
        rw [Finset.sum_congr rfl hsingle]; simp [he₀_in]
      · have hnc2 : (T ∩ X₁).card ≠ 2 := by omega
        have hzero : ∀ e ∈ graphEdgesIn H X₁,
            (if e ∈ triangleEdges T then G_num T else 0) = 0 := by
          intro e he
          have hnot : e ∉ triangleEdges T := fun heT ↦ hn1 e heT (mem_inter.mp he).2
          simp [hnot]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; simp [num₁, hnc2]
  have hsum_used₂ : ∑ e ∈ graphEdgesIn H X₂, used₁ e = (q₁ * p₂) * S₂ := by
    dsimp only [used₁, S₂]
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h0 : num T = 0
    · simp [G_num, num₁, num₂, h0]
    · obtain ⟨hcl, hcr⟩ := hsupp T h0
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq hcr with
        ⟨hc2, _, _, hn2⟩ | ⟨hc1, _, ⟨e₀, ⟨he₀T, he₀I⟩, he_uniq⟩, hn1⟩
      · have hzero : ∀ e ∈ graphEdgesIn H X₂,
            (if e ∈ triangleEdges T then G_num T else 0) = 0 := by
          intro e he
          have hnot : e ∉ triangleEdges T := fun heT ↦ hn2 e heT (mem_inter.mp he).2
          simp [hnot]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; simp [num₂, hc2]
      · have hnc2 : (T ∩ X₁).card ≠ 2 := by omega
        have he₀_in : e₀ ∈ graphEdgesIn H X₂ := by
          rcases he₀I with h1 | h2
          · exact False.elim (hn1 e₀ he₀T h1)
          · refine mem_inter.mpr ⟨?_, h2⟩
            induction e₀ using Sym2.ind with
            | _ u v =>
              have hte := mem_triangleEdges_iff.mp he₀T
              exact mem_edgeFinset.mpr (hcl.isClique hte.2.1 hte.2.2 hte.1)
        have hsingle : ∀ e ∈ graphEdgesIn H X₂,
            (if e ∈ triangleEdges T then G_num T else 0) =
              if e = e₀ then (q₁ * p₂) * num₂ T else 0 := by
          intro e he
          by_cases heT : e ∈ triangleEdges T
          · have heq : e = e₀ := he_uniq e ⟨heT, Or.inr (mem_inter.mp he).2⟩
            subst heq; simp [G_num, num₁, num₂, hnc2, he₀T]
          · have hne : e ≠ e₀ := fun h ↦ heT (h ▸ he₀T)
            simp [heT, hne]
        rw [Finset.sum_congr rfl hsingle]; simp [he₀_in]
  have hmiss₁ : R * k₁ + ∑ e ∈ graphEdgesIn H X₁, used₁ e ≤ R * (X₁.card - 4) := by
    rw [hsum_used₁]
    have h1 : (p₁ * q₂) * S₁ ≤ R * L₁ := by
      dsimp only [R]; have := Nat.mul_le_mul_right q₂ hpq₁.2.2; linarith
    have h2 : k₁ + L₁ = X₁.card - 4 := by dsimp only [L₁]; omega
    calc
      R * k₁ + (p₁ * q₂) * S₁ ≤ R * k₁ + R * L₁ := Nat.add_le_add_left h1 _
      _ = R * (k₁ + L₁) := (Nat.mul_add R k₁ L₁).symm
      _ = R * (X₁.card - 4) := by rw [h2]
  have hmiss₂ : R * k₂ + ∑ e ∈ graphEdgesIn H X₂, used₁ e ≤ R * (X₂.card - 4) := by
    rw [hsum_used₂]
    have h1 : (q₁ * p₂) * S₂ ≤ R * L₂ := by
      dsimp only [R]; have := Nat.mul_le_mul_left q₁ hpq₂.2.2; linarith
    have h2 : k₂ + L₂ = X₂.card - 4 := by dsimp only [L₂]; omega
    calc
      R * k₂ + (q₁ * p₂) * S₂ ≤ R * k₂ + R * L₂ := Nat.add_le_add_left h1 _
      _ = R * (k₂ + L₂) := (Nat.mul_add R k₂ L₂).symm
      _ = R * (X₂.card - 4) := by rw [h2]
  let W_R : ℝ := ((p₁ * q₂) * S₁ + (q₁ * p₂) * S₂ : ℕ) / (R : ℝ)
  have heq_packing :
      2 * W_R - (n : ℝ) / 4 + 3 * (m : ℝ) - (k : ℝ) +
        (((X₁.card : ℝ) - (X₂.card : ℝ)) ^ 2) / 4 ≤ 0 := by
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) - (k : ℝ) +
          2 * W_R + 3 * (m : ℝ) - 2 * ε ≤ fpack H := by
      intro ε hε
      obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_cap, hw₁_wt⟩ :=
        exists_rational_blob_completion h_n_four H X₁ h7_X₁ hR1 used₁
          (fun e _ ↦ hG_load e) hmiss₁ hε
      obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_cap, hw₂_wt⟩ :=
        exists_rational_blob_completion h_n_four H X₂ h7_X₂ hR1 used₁
          (fun e _ ↦ hG_load e) hmiss₂ hε
      let wC : Finset V → ℝ≥0 := fun T ↦ (G_num T : ℝ≥0) / (R : ℝ≥0)
      have hwC_load : ∀ e : Sym2 V, edgeLoad wC e = (used₁ e : ℝ≥0) / (R : ℝ≥0) := by
        intro e; unfold edgeLoad wC used₁; rw [← Finset.sum_div]; push_cast; rfl
      have hw_red : IsFractionalTrianglePacking H (fun T ↦ wC T + (w₁ T + w₂ T)) := by
        refine isFractionalTrianglePacking_add
          (fun T hne ↦ (hG_supp T (fun h0 ↦ by simp [wC, h0] at hne)).1)
          (fun T hne ↦ by
            by_cases h1 : w₁ T = 0
            · simp [h1] at hne; exact (hw₂_supp T hne).2
            · exact (hw₁_supp T h1).2)
          (fun e ↦ ?_)
        rw [edgeLoad_add, hwC_load]
        have hdisj_12 : Disjoint (graphEdgesIn H X₁) (graphEdgesIn H X₂) :=
          Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges hdisj_X)
        by_cases he1 : e ∈ graphEdgesIn H X₁
        · rw [hw₂_zero e (Finset.disjoint_left.mp hdisj_12 he1), add_zero]
          exact hw₁_cap e he1
        · by_cases he2 : e ∈ graphEdgesIn H X₂
          · rw [hw₁_zero e he1, zero_add]
            exact hw₂_cap e he2
          · rw [hw₁_zero e he1, hw₂_zero e he2, add_zero, add_zero]
            have hR_pos_NN : (0 : ℝ≥0) < (R : ℝ≥0) := by exact_mod_cast (show 0 < R by omega)
            rw [div_le_iff₀ hR_pos_NN, one_mul]
            exact_mod_cast hG_load e
      have hfwC : fractionalWeight wC = W_R := by
        unfold fractionalWeight wC W_R
        simp_rw [NNReal.coe_div, NNReal.coe_natCast, ← Finset.sum_div]
        congr 1
        have hsumG : ∑ T : Finset V, G_num T = (p₁ * q₂) * S₁ + (q₁ * p₂) * S₂ := by
          dsimp only [G_num, S₁, S₂]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact_mod_cast hsumG
      have hused₁_R : ∑ e ∈ graphEdgesIn H X₁, (used₁ e : ℝ) / (R : ℝ) =
          (((p₁ * q₂) * S₁ : ℕ) : ℝ) / (R : ℝ) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum_used₁]
      have hused₂_R : ∑ e ∈ graphEdgesIn H X₂, (used₁ e : ℝ) / (R : ℝ) =
          (((q₁ * p₂) * S₂ : ℕ) : ℝ) / (R : ℝ) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum_used₂]
      have hred_nu : fractionalWeight wC + (fractionalWeight w₁ + fractionalWeight w₂) ≤
          nuStar H := by
        rw [← fractionalWeight_add, ← fractionalWeight_add]
        exact hw_red.fractionalWeight_le_nuStar
      unfold fpack
      rw [hused₁_R] at hw₁_wt
      rw [hused₂_R] at hw₂_wt
      rw [hfwC] at hred_nu
      have hWR_split : W_R =
          (((p₁ * q₂) * S₁ : ℕ) : ℝ) / (R : ℝ) + (((q₁ * p₂) * S₂ : ℕ) : ℝ) / (R : ℝ) := by
        dsimp only [W_R]; rw [← add_div]; push_cast; rfl
      have hk_cast : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      change ((X₁.card.choose 2 : ℝ) - (k₁ : ℝ) - _) - ε ≤ _ at hw₁_wt
      change ((X₂.card.choose 2 : ℝ) - (k₂ : ℝ) - _) - ε ≤ _ at hw₂_wt
      linarith only [hw₁_wt, hw₂_wt, hred_nu, hm_nu, hWR_split, hk_cast]
    have h0 : (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) - (k : ℝ) +
        2 * W_R + 3 * (m : ℝ) ≤ fpack H := by
      by_contra! hgt
      let δ := ((X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) - (k : ℝ) +
        2 * W_R + 3 * (m : ℝ) - fpack H) / 4
      have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
      dsimp only [δ] at hle; linarith only [hle, hgt]
    have hch := add_choose_two_eq_sq_diff hsum_X
    change fpack H ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 at hfpack
    linarith only [h0, hch, hfpack]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hpq₁.2.1
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hpq₂.2.1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsumR : (X₁.card : ℝ) + (X₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_X
  have hgeR : (X₂.card : ℝ) ≤ (X₁.card : ℝ) := Nat.cast_le.mpr hX₂_le_X₁
  have hk_cast : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
  have hmR0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk1R0 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
  have hk2R0 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
  change (k : ℝ) ≤ (n : ℝ) / 8 at hk
  by_cases hcap1 : r * L₁ < S₁
  · exfalso
    have hWR_ge : (L₁ : ℝ) ≤ W_R := by
      dsimp only [W_R]
      rw [le_div_iff₀ hR_pos]
      dsimp only [R, p₁, q₁]
      simp only [hcap1, ↓reduceIte]
      have hS₁_pos : (0 : ℝ) < (S₁ : ℝ) := by exact_mod_cast (show 0 < S₁ by omega)
      have hnonneg : (0 : ℝ) ≤ ((S₁ * p₂) * S₂ : ℕ) := Nat.cast_nonneg _
      push_cast at hnonneg ⊢
      nlinarith only [hnonneg, hr_pos, hS₁_pos, hq₂_pos]
    have hnR : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq0 : 0 ≤ ((X₁.card : ℝ) - (X₂.card : ℝ)) ^ 2 := sq_nonneg _
    nlinarith only [heq_packing, hWR_ge, hL₁_cast, hsumR, hgeR, hk_cast, hk, hnR, hmR0, hk2R0, hsq0]
  · by_cases hcap2 : r * L₂ < S₂
    · have hWR_ge : (L₂ : ℝ) ≤ W_R := by
        dsimp only [W_R]
        rw [le_div_iff₀ hR_pos]
        dsimp only [R, p₂, q₂]
        simp only [hcap2, ↓reduceIte]
        have hS₂_pos : (0 : ℝ) < (S₂ : ℝ) := by exact_mod_cast (show 0 < S₂ by omega)
        have hnonneg : (0 : ℝ) ≤ ((p₁ * S₂) * S₁ : ℕ) := Nat.cast_nonneg _
        push_cast at hnonneg ⊢
        nlinarith only [hnonneg, hr_pos, hq₁_pos, hS₂_pos]
      have hsq1 : 0 ≤ (((X₁.card : ℝ) - (X₂.card : ℝ)) / 2 - 1) ^ 2 := sq_nonneg _
      by_cases hn25 : 25 ≤ n
      · exfalso
        have hnR : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn25
        nlinarith only [heq_packing, hWR_ge, hL₂_cast, hsumR, hk_cast, hk, hnR, hmR0, hk1R0, hsq1]
      · by_cases hn24 : n = 24
        · have hk_le3 : k ≤ 3 := by
            have hkR3 : (k : ℝ) ≤ 3 := by
              have hnR : (n : ℝ) = 24 := by exact_mod_cast hn24
              linarith only [hk, hnR]
            exact_mod_cast hkR3
          by_cases hexcept : k₁ = 0 ∧ k₂ = 3 ∧ m = 0 ∧ X₁.card = 13 ∧ X₂.card = 11
          · right
            have hS₂_eq : S₂ = ∑ T : Finset V with (T ∩ X₁).card ≠ 2, num T := by
              dsimp only [S₂, num₂]; rw [← Finset.sum_filter]
            rw [← hS₂_eq]
            exact ⟨hcap2, hn24, hexcept.1, hexcept.2.1, hexcept.2.2.1,
              hexcept.2.2.2.1, hexcept.2.2.2.2⟩
          · exfalso
            have hnR : (n : ℝ) = 24 := by exact_mod_cast hn24
            have hkR3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk_le3
            by_cases hk2_le2 : k₂ ≤ 2
            · have hk2R : (k₂ : ℝ) ≤ 2 := by exact_mod_cast hk2_le2
              nlinarith only [heq_packing, hWR_ge, hL₂_cast, hsumR, hk_cast, hkR3, hnR,
                hmR0, hk2R, hsq1]
            · have hk2_3 : k₂ = 3 := by omega
              have hk1_0 : k₁ = 0 := by omega
              have hk2R : (k₂ : ℝ) = 3 := by exact_mod_cast hk2_3
              have hk1R : (k₁ : ℝ) = 0 := by exact_mod_cast hk1_0
              by_cases hm1 : 1 ≤ m
              · have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
                nlinarith only [heq_packing, hWR_ge, hL₂_cast, hsumR, hk_cast, hnR,
                  hmR1, hk1R, hk2R, hsq1]
              · have hm0 : m = 0 := by omega
                have hne13 : X₁.card ≠ 13 := fun h13 ↦
                  hexcept ⟨hk1_0, hk2_3, hm0, h13, by omega⟩
                have hdiff_or : X₁.card = 12 ∨ 14 ≤ X₁.card := by omega
                have hsq_ge1 : (1 : ℝ) ≤ (((X₁.card : ℝ) - (X₂.card : ℝ)) / 2 - 1) ^ 2 := by
                  rcases hdiff_or with h12 | h14
                  · have hX1R : (X₁.card : ℝ) = 12 := by exact_mod_cast h12
                    nlinarith only [hX1R, hsumR, hnR]
                  · have hX1R : (14 : ℝ) ≤ (X₁.card : ℝ) := by exact_mod_cast h14
                    nlinarith only [hX1R, hsumR, hnR]
                nlinarith only [heq_packing, hWR_ge, hL₂_cast, hsumR, hk_cast, hnR,
                  hmR0, hk1R, hk2R, hsq_ge1]
        · exfalso
          have hn_le23 : n ≤ 23 := by omega
          have hk_le2 : k ≤ 2 := by
            have hnR23 : (n : ℝ) ≤ 23 := by exact_mod_cast hn_le23
            have hkRlt : (k : ℝ) < 3 := by linarith only [hk, hnR23]
            have hlt : k < 3 := by exact_mod_cast hkRlt
            omega
          have hkR2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk_le2
          have hnR : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [heq_packing, hWR_ge, hL₂_cast, hsumR, hk_cast, hkR2, hnR,
            hmR0, hk1R0, hsq1]
    · left
      have hWR_eq : W_R = (∑ T : Finset V, (num T : ℝ)) / (r : ℝ) := by
        dsimp only [W_R, R, p₁, q₁, p₂, q₂]
        simp only [hcap1, hcap2, ↓reduceIte, mul_one, one_mul]
        congr 1
        have hsplit : S₁ + S₂ = ∑ T : Finset V, num T := by
          dsimp only [S₁, S₂, num₁, num₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases hc : (T ∩ X₁).card = 2 <;> simp [hc]
        rw [hsplit, Nat.cast_sum]
      rw [hWR_eq] at heq_packing
      have hmul := mul_le_mul_of_nonneg_left heq_packing (le_of_lt hr_pos)
      have hcancel : (r : ℝ) * (2 * ((∑ T : Finset V, (num T : ℝ)) / (r : ℝ))) =
          2 * ∑ T : Finset V, (num T : ℝ) := by
        rw [← mul_assoc, mul_comm (r : ℝ) 2, mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
      linarith only [hmul, hcancel]

/-- **Claim 4.2.1 (`claim:both-sides-unsaturated`, `L551–L570`)**. -/
private lemma claim_both_sides_unsaturated
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (X₁ : Finset V) (M : Finset (Sym2 V)) (hM : IsCrossMatching X₁ (Finset.univ \ X₁) M)
    (P_B : Finset (Finset V))
    (hPB_cl : ∀ T ∈ P_B, (T : Finset V).card = 3)
    (hno_common_1 : ∀ {a b : V}, s(a, b) ∈ graphEdgesIn Hᶜ X₁ →
      (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      ∀ v ∈ (Finset.univ \ X₁) \ (Finset.univ \ X₁).filter (fun z ↦ ∃ T ∈ P_B, z ∈ T),
        s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v)
    (hno_common_2 : ∀ {a b : V}, s(a, b) ∈ graphEdgesIn Hᶜ (Finset.univ \ X₁) →
      (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      ∀ v ∈ X₁ \ X₁.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T),
        s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v)
    {m₁ m₂ : ℕ} (hm_eq : m₁ + m₂ = P_B.card)
    (hcov₁ : ((graphEdgesIn Hᶜ X₁).filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)).card = m₁)
    (hcov₂ : ((graphEdgesIn Hᶜ (Finset.univ \ X₁)).filter
      (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)).card = m₂)
    (hboth : m₁ < (graphEdgesIn Hᶜ X₁).card ∧ m₂ < (graphEdgesIn Hᶜ (Finset.univ \ X₁)).card) :
    ∃ num : Finset V → ℕ,
      (∀ T, num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ (Finset.univ \ X₁) T) ∧
      (∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ 1) ∧
      (Fintype.card V : ℝ) - 2 * (P_B.card : ℝ) - (bipartiteCutDefect Hᶜ X₁ : ℝ) - 10 ≤
        2 * (∑ T : Finset V, (num T : ℝ)) := by
  classical
  let X₂ := Finset.univ \ X₁
  let B₁_edges := graphEdgesIn Hᶜ X₁
  let B₂_edges := graphEdgesIn Hᶜ X₂
  let covB₁ := B₁_edges.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  let covB₂ := B₂_edges.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  let used₁ := X₁.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T)
  let used₂ := X₂.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T)
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hsum_X : X₁.card + X₂.card = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ] at h; change X₂.card + X₁.card = _ at h; omega
  have hused_sum : used₁.card + used₂.card ≤ 3 * P_B.card := by
    have hdisj_u : Disjoint used₁ used₂ :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_X
    rw [← card_union_of_disjoint hdisj_u]
    have hsub : used₁ ∪ used₂ ⊆ P_B.biUnion id := by
      intro v hv
      rcases mem_union.mp hv with hv1 | hv2
      · obtain ⟨T, hTP, hvT⟩ := (mem_filter.mp hv1).2; exact mem_biUnion.mpr ⟨T, hTP, hvT⟩
      · obtain ⟨T, hTP, hvT⟩ := (mem_filter.mp hv2).2; exact mem_biUnion.mpr ⟨T, hTP, hvT⟩
    calc
      (used₁ ∪ used₂).card ≤ (P_B.biUnion id).card := Finset.card_le_card hsub
      _ ≤ ∑ T ∈ P_B, T.card := Finset.card_biUnion_le
      _ = ∑ _T ∈ P_B, 3 := Finset.sum_congr rfl hPB_cl
      _ = 3 * P_B.card := by simp [mul_comm]
  change covB₁.card = m₁ at hcov₁
  change covB₂.card = m₂ at hcov₂
  change m₁ < B₁_edges.card ∧ m₂ < B₂_edges.card at hboth
  have hcovB₁_sub : covB₁ ⊆ B₁_edges := filter_subset _ _
  have hcovB₂_sub : covB₂ ⊆ B₂_edges := filter_subset _ _
  have hused₁_sub : used₁ ⊆ X₁ := filter_subset _ _
  have hused₂_sub : used₂ ⊆ X₂ := filter_subset _ _
  have hex1 : (B₁_edges \ covB₁).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_eq_card hcovB₁_sub
    omega)
  have hex2 : (B₂_edges \ covB₂).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_sdiff_add_card_eq_card hcovB₂_sub
    omega)
  obtain ⟨e₁, he₁_mem⟩ := hex1
  obtain ⟨e₂, he₂_mem⟩ := hex2
  have he₁ := mem_sdiff.mp he₁_mem
  have he₂ := mem_sdiff.mp he₂_mem
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have hnot1 : ¬ ∃ T ∈ P_B, s(a₁, b₁) ∈ triangleEdges T := fun h ↦
        he₁.2 (mem_filter.mpr ⟨he₁.1, h⟩)
      have hnot2 : ¬ ∃ T ∈ P_B, s(a₂, b₂) ∈ triangleEdges T := fun h ↦
        he₂.2 (mem_filter.mpr ⟨he₂.1, h⟩)
      let remB₁ := (B₁_edges.erase s(a₁, b₁)).filter (fun e ↦ ∀ v ∈ e, v ∈ X₁ \ used₁)
      let remB₂ := (B₂_edges.erase s(a₂, b₂)).filter (fun e ↦ ∀ v ∈ e, v ∈ X₂ \ used₂)
      have hremB₁_card : remB₁.card + m₁ + 1 ≤ B₁_edges.card := by
        have hsub : remB₁ ⊆ (B₁_edges \ covB₁).erase s(a₁, b₁) := by
          intro e he
          have hf := mem_filter.mp he
          have her := mem_erase.mp hf.1
          refine mem_erase.mpr ⟨her.1, mem_sdiff.mpr ⟨her.2, fun hcov ↦ ?_⟩⟩
          obtain ⟨T, hTP, heT⟩ := (mem_filter.mp hcov).2
          induction e using Sym2.ind with
          | _ u v =>
            have hte := mem_triangleEdges_iff.mp heT
            have hu_out := mem_sdiff.mp (hf.2 u (by simp))
            exact hu_out.2 (mem_filter.mpr ⟨hu_out.1, T, hTP, hte.2.1⟩)
        have hc1 := Finset.card_le_card hsub
        have hc2 := card_erase_of_mem he₁_mem
        have hc3 := Finset.card_sdiff_add_card_eq_card hcovB₁_sub
        omega
      have hremB₂_card : remB₂.card + m₂ + 1 ≤ B₂_edges.card := by
        have hsub : remB₂ ⊆ (B₂_edges \ covB₂).erase s(a₂, b₂) := by
          intro e he
          have hf := mem_filter.mp he
          have her := mem_erase.mp hf.1
          refine mem_erase.mpr ⟨her.1, mem_sdiff.mpr ⟨her.2, fun hcov ↦ ?_⟩⟩
          obtain ⟨T, hTP, heT⟩ := (mem_filter.mp hcov).2
          induction e using Sym2.ind with
          | _ u v =>
            have hte := mem_triangleEdges_iff.mp heT
            have hu_out := mem_sdiff.mp (hf.2 u (by simp))
            exact hu_out.2 (mem_filter.mpr ⟨hu_out.1, T, hTP, hte.2.1⟩)
        have hc1 := Finset.card_le_card hsub
        have hc2 := card_erase_of_mem he₂_mem
        have hc3 := Finset.card_sdiff_add_card_eq_card hcovB₂_sub
        omega
      have hremB₁_intra : remB₁ ⊆ intraEdges (X₁ \ used₁) := by
        intro e he
        have hf := mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
          have hin := mem_intraEdges_iff.mp (mem_inter.mp (mem_erase.mp hf.1).2).2
          exact mem_intraEdges_iff.mpr ⟨hin.1, hf.2 u (by simp), hf.2 v (by simp)⟩
      have hremB₂_intra : remB₂ ⊆ intraEdges (X₂ \ used₂) := by
        intro e he
        have hf := mem_filter.mp he
        induction e using Sym2.ind with
        | _ u v =>
          have hin := mem_intraEdges_iff.mp (mem_inter.mp (mem_erase.mp hf.1).2).2
          exact mem_intraEdges_iff.mpr ⟨hin.1, hf.2 u (by simp), hf.2 v (by simp)⟩
      obtain ⟨S₁, hS₁_sub, hS₁_card, hS₁_cov⟩ :=
        exists_vertex_cover_le_card (X₁ \ used₁) remB₁ hremB₁_intra
      obtain ⟨S₂, hS₂_sub, hS₂_card, hS₂_cov⟩ :=
        exists_vertex_cover_le_card (X₂ \ used₂) remB₂ hremB₂_intra
      let U₁ := ((X₁ \ used₁) \ S₁) \ {a₁, b₁}
      let U₂ := ((X₂ \ used₂) \ S₂) \ {a₂, b₂}
      have hU₁_clique : ∀ u ∈ U₁, ∀ v ∈ U₁, u ≠ v → H.Adj u v := by
        intro u hu v hv huv
        by_contra hnot_red
        have hu_in := (mem_sdiff.mp hu).1
        have hv_in := (mem_sdiff.mp hv).1
        have huX : u ∈ X₁ := (mem_sdiff.mp (mem_sdiff.mp hu_in).1).1
        have hvX : v ∈ X₁ := (mem_sdiff.mp (mem_sdiff.mp hv_in).1).1
        have hblue : s(u, v) ∈ B₁_edges :=
          mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨huv, hnot_red⟩),
            mem_intraEdges_iff.mpr ⟨huv, huX, hvX⟩⟩
        have hne_ab : s(u, v) ≠ s(a₁, b₁) := by
          have hu_not := (mem_sdiff.mp hu).2
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hu_not
        have hrem : s(u, v) ∈ remB₁ := by
          refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne_ab, hblue⟩, fun z hz ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact (mem_sdiff.mp hu_in).1
          · exact (mem_sdiff.mp hv_in).1
        exact hS₁_cov u hu_in v hv_in hrem
      have hU₂_clique : ∀ u ∈ U₂, ∀ v ∈ U₂, u ≠ v → H.Adj u v := by
        intro u hu v hv huv
        by_contra hnot_red
        have hu_in := (mem_sdiff.mp hu).1
        have hv_in := (mem_sdiff.mp hv).1
        have huX : u ∈ X₂ := (mem_sdiff.mp (mem_sdiff.mp hu_in).1).1
        have hvX : v ∈ X₂ := (mem_sdiff.mp (mem_sdiff.mp hv_in).1).1
        have hblue : s(u, v) ∈ B₂_edges :=
          mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨huv, hnot_red⟩),
            mem_intraEdges_iff.mpr ⟨huv, huX, hvX⟩⟩
        have hne_ab : s(u, v) ≠ s(a₂, b₂) := by
          have hu_not := (mem_sdiff.mp hu).2
          rw [ne_eq, Sym2.eq_iff]
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hu_not
        have hrem : s(u, v) ∈ remB₂ := by
          refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne_ab, hblue⟩, fun z hz ↦ ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact (mem_sdiff.mp hu_in).1
          · exact (mem_sdiff.mp hv_in).1
        exact hS₂_cov u hu_in v hv_in hrem
      let A₁ := U₁.filter (fun v ↦ H.Adj a₂ v ∧ s(a₂, v) ∉ M)
      let B₁ := (U₁ \ A₁).filter (fun v ↦ H.Adj b₂ v ∧ s(b₂, v) ∉ M)
      let A₂ := U₂.filter (fun v ↦ H.Adj a₁ v ∧ s(a₁, v) ∉ M)
      let B₂ := (U₂ \ A₂).filter (fun v ↦ H.Adj b₁ v ∧ s(b₁, v) ∉ M)
      have hAB₁_nat : X₁.card ≤ A₁.card + B₁.card + used₁.card + S₁.card + 4 := by
        have hrem_U₁ : U₁ \ (A₁ ∪ B₁) ⊆
            U₁.filter (fun v ↦ s(a₂, v) ∈ M) ∪ U₁.filter (fun v ↦ s(b₂, v) ∈ M) := by
          intro v hv
          have hvs := mem_sdiff.mp hv
          by_cases hMa : s(a₂, v) ∈ M
          · exact mem_union_left _ (mem_filter.mpr ⟨hvs.1, hMa⟩)
          · by_cases hMb : s(b₂, v) ∈ M
            · exact mem_union_right _ (mem_filter.mpr ⟨hvs.1, hMb⟩)
            · exfalso
              have hv_ut : v ∈ X₁ \ used₁ := (mem_sdiff.mp (mem_sdiff.mp hvs.1).1).1
              rcases hno_common_2 he₂.1 hnot2 v hv_ut hMa hMb with ha | hb
              · exact hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, ha, hMa⟩))
              · have hnotA : v ∉ A₁ := fun hA ↦ hvs.2 (mem_union_left _ hA)
                exact hvs.2 (mem_union_right _
                  (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvs.1, hnotA⟩, hb, hMb⟩))
        have hrem_le2 : (U₁ \ (A₁ ∪ B₁)).card ≤ 2 :=
          (Finset.card_le_card hrem_U₁).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add (isCrossMatching_partner_card_le_one hM a₂ U₁)
              (isCrossMatching_partner_card_le_one hM b₂ U₁)))
        have hdisj_AB : Disjoint A₁ B₁ :=
          Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
        have hsplit1 := Finset.card_sdiff_add_card_eq_card
          (union_subset (filter_subset _ _) (Subset.trans (filter_subset _ _) sdiff_subset) :
            A₁ ∪ B₁ ⊆ U₁)
        rw [card_union_of_disjoint hdisj_AB] at hsplit1
        have hc1 := Finset.card_sdiff_add_card_eq_card hused₁_sub
        have hc2 := Finset.card_sdiff_add_card_eq_card hS₁_sub
        have hc3 : ((X₁ \ used₁) \ S₁).card ≤ U₁.card + ({a₁, b₁} : Finset V).card :=
          Finset.card_le_card_sdiff_add_card
        have hc4 : ({a₁, b₁} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      have hAB₂_nat : X₂.card ≤ A₂.card + B₂.card + used₂.card + S₂.card + 4 := by
        have hM_symm : IsCrossMatching X₂ X₁ M := ⟨crossEdges_comm X₁ X₂ ▸ hM.1, hM.2⟩
        have hrem_U₂ : U₂ \ (A₂ ∪ B₂) ⊆
            U₂.filter (fun v ↦ s(a₁, v) ∈ M) ∪ U₂.filter (fun v ↦ s(b₁, v) ∈ M) := by
          intro v hv
          have hvs := mem_sdiff.mp hv
          by_cases hMa : s(a₁, v) ∈ M
          · exact mem_union_left _ (mem_filter.mpr ⟨hvs.1, hMa⟩)
          · by_cases hMb : s(b₁, v) ∈ M
            · exact mem_union_right _ (mem_filter.mpr ⟨hvs.1, hMb⟩)
            · exfalso
              have hv_ut : v ∈ X₂ \ used₂ := (mem_sdiff.mp (mem_sdiff.mp hvs.1).1).1
              rcases hno_common_1 he₁.1 hnot1 v hv_ut hMa hMb with ha | hb
              · exact hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, ha, hMa⟩))
              · have hnotA : v ∉ A₂ := fun hA ↦ hvs.2 (mem_union_left _ hA)
                exact hvs.2 (mem_union_right _
                  (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvs.1, hnotA⟩, hb, hMb⟩))
        have hrem_le2 : (U₂ \ (A₂ ∪ B₂)).card ≤ 2 :=
          (Finset.card_le_card hrem_U₂).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add (isCrossMatching_partner_card_le_one hM_symm a₁ U₂)
              (isCrossMatching_partner_card_le_one hM_symm b₁ U₂)))
        have hdisj_AB : Disjoint A₂ B₂ :=
          Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
        have hsplit2 := Finset.card_sdiff_add_card_eq_card
          (union_subset (filter_subset _ _) (Subset.trans (filter_subset _ _) sdiff_subset) :
            A₂ ∪ B₂ ⊆ U₂)
        rw [card_union_of_disjoint hdisj_AB] at hsplit2
        have hc1 := Finset.card_sdiff_add_card_eq_card hused₂_sub
        have hc2 := Finset.card_sdiff_add_card_eq_card hS₂_sub
        have hc3 : ((X₂ \ used₂) \ S₂).card ≤ U₂.card + ({a₂, b₂} : Finset V).card :=
          Finset.card_le_card_sdiff_add_card
        have hc4 : ({a₂, b₂} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨EA₁, hEA₁_sub, hEA₁_card, hEA₁_disj⟩ := exists_disjoint_pairs A₁
      obtain ⟨EB₁, hEB₁_sub, hEB₁_card, hEB₁_disj⟩ := exists_disjoint_pairs B₁
      obtain ⟨EA₂, hEA₂_sub, hEA₂_card, hEA₂_disj⟩ := exists_disjoint_pairs A₂
      obtain ⟨EB₂, hEB₂_sub, hEB₂_card, hEB₂_disj⟩ := exists_disjoint_pairs B₂
      have hab₁_mem := mem_intraEdges_iff.mp (mem_inter.mp he₁.1).2
      have hab₂_mem := mem_intraEdges_iff.mp (mem_inter.mp he₂.1).2
      have hU₁_X₁ : U₁ ⊆ X₁ := Subset.trans sdiff_subset (Subset.trans sdiff_subset sdiff_subset)
      have hU₂_X₂ : U₂ ⊆ X₂ := Subset.trans sdiff_subset (Subset.trans sdiff_subset sdiff_subset)
      have hA₁_U₁ : A₁ ⊆ U₁ := filter_subset _ _
      have hB₁_U₁ : B₁ ⊆ U₁ := Subset.trans (filter_subset _ _) sdiff_subset
      have hA₂_U₂ : A₂ ⊆ U₂ := filter_subset _ _
      have hB₂_U₂ : B₂ ⊆ U₂ := Subset.trans (filter_subset _ _) sdiff_subset
      have hred_of_sub : ∀ {W : Finset V}, (∀ u ∈ W, ∀ v ∈ W, u ≠ v → H.Adj u v) →
          ∀ {E : Finset (Sym2 V)}, E ⊆ intraEdges W → ∀ e ∈ E, e ∈ H.edgeFinset := by
        intro W hcl E hsub e he
        induction e using Sym2.ind with
        | _ u v =>
          have hin := mem_intraEdges_iff.mp (hsub he)
          exact mem_edgeFinset.mpr (hcl u hin.2.1 v hin.2.2 hin.1)
      have hsp₁ := attach_pairs_trianglePacking H
        (fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂_mem.2.1 (hU₁_X₁ (hA₁_U₁ h)))
        hEA₁_sub hEA₁_disj
        (hred_of_sub (fun u hu v hv ↦ hU₁_clique u (hA₁_U₁ hu) v (hA₁_U₁ hv)) hEA₁_sub)
        (fun u hu ↦ (mem_filter.mp hu).2.1)
      have hsp₂ := attach_pairs_trianglePacking H
        (fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂_mem.2.2 (hU₁_X₁ (hB₁_U₁ h)))
        hEB₁_sub hEB₁_disj
        (hred_of_sub (fun u hu v hv ↦ hU₁_clique u (hB₁_U₁ hu) v (hB₁_U₁ hv)) hEB₁_sub)
        (fun u hu ↦ (mem_filter.mp hu).2.1)
      have hsp₃ := attach_pairs_trianglePacking H
        (fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁_mem.2.1 (hU₂_X₂ (hA₂_U₂ h)))
        hEA₂_sub hEA₂_disj
        (hred_of_sub (fun u hu v hv ↦ hU₂_clique u (hA₂_U₂ hu) v (hA₂_U₂ hv)) hEA₂_sub)
        (fun u hu ↦ (mem_filter.mp hu).2.1)
      have hsp₄ := attach_pairs_trianglePacking H
        (fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁_mem.2.2 (hU₂_X₂ (hB₂_U₂ h)))
        hEB₂_sub hEB₂_disj
        (hred_of_sub (fun u hu v hv ↦ hU₂_clique u (hB₂_U₂ hu) v (hB₂_U₂ hv)) hEB₂_sub)
        (fun u hu ↦ (mem_filter.mp hu).2.1)
      let P₁ := EA₁.image (fun e ↦ Finset.univ.filter (fun z ↦ z = a₂ ∨ z ∈ e))
      let P₂ := EB₁.image (fun e ↦ Finset.univ.filter (fun z ↦ z = b₂ ∨ z ∈ e))
      let P₃ := EA₂.image (fun e ↦ Finset.univ.filter (fun z ↦ z = a₁ ∨ z ∈ e))
      let P₄ := EB₂.image (fun e ↦ Finset.univ.filter (fun z ↦ z = b₁ ∨ z ∈ e))
      let W₁ := insert a₂ A₁
      let W₂ := insert b₂ B₁
      let W₃ := insert a₁ A₂
      let W₄ := insert b₁ B₂
      have hdisj_W12 : Disjoint W₁ W₂ := by
        rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or, Finset.disjoint_insert_right]
        exact ⟨⟨hab₂_mem.1, fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂_mem.2.1 (hU₁_X₁ (hB₁_U₁ h))⟩,
          fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂_mem.2.2 (hU₁_X₁ (hA₁_U₁ h)),
          Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right⟩
      have hdisj_W34 : Disjoint W₃ W₄ := by
        rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or, Finset.disjoint_insert_right]
        exact ⟨⟨hab₁_mem.1, fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁_mem.2.1 (hU₂_X₂ (hB₂_U₂ h))⟩,
          fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁_mem.2.2 (hU₂_X₂ (hA₂_U₂ h)),
          Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right⟩
      have hdisj_W12_34 : Disjoint (W₁ ∪ W₂) (W₃ ∪ W₄) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have ha₁_not : a₁ ∉ U₁ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
        have hb₁_not : b₁ ∉ U₁ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
        have ha₂_not : a₂ ∉ U₂ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
        have hb₂_not : b₂ ∉ U₂ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
        simp only [W₁, W₂, W₃, W₄, mem_union, mem_insert] at hz1 hz2
        rcases hz1 with (rfl | hzA1) | (rfl | hzB1) <;>
          rcases hz2 with (h | hzA2) | (h | hzB2)
        · exact Finset.disjoint_right.mp hdisj_X hab₂_mem.2.1 (h ▸ hab₁_mem.2.1)
        · exact ha₂_not (hA₂_U₂ hzA2)
        · exact Finset.disjoint_right.mp hdisj_X hab₂_mem.2.1 (h ▸ hab₁_mem.2.2)
        · exact ha₂_not (hB₂_U₂ hzB2)
        · exact ha₁_not (h ▸ hA₁_U₁ hzA1)
        · exact Finset.disjoint_left.mp hdisj_X (hU₁_X₁ (hA₁_U₁ hzA1)) (hU₂_X₂ (hA₂_U₂ hzA2))
        · exact hb₁_not (h ▸ hA₁_U₁ hzA1)
        · exact Finset.disjoint_left.mp hdisj_X (hU₁_X₁ (hA₁_U₁ hzA1)) (hU₂_X₂ (hB₂_U₂ hzB2))
        · exact Finset.disjoint_right.mp hdisj_X hab₂_mem.2.2 (h ▸ hab₁_mem.2.1)
        · exact hb₂_not (hA₂_U₂ hzA2)
        · exact Finset.disjoint_right.mp hdisj_X hab₂_mem.2.2 (h ▸ hab₁_mem.2.2)
        · exact hb₂_not (hB₂_U₂ hzB2)
        · exact ha₁_not (h ▸ hB₁_U₁ hzB1)
        · exact Finset.disjoint_left.mp hdisj_X (hU₁_X₁ (hB₁_U₁ hzB1)) (hU₂_X₂ (hA₂_U₂ hzA2))
        · exact hb₁_not (h ▸ hB₁_U₁ hzB1)
        · exact Finset.disjoint_left.mp hdisj_X (hU₁_X₁ (hB₁_U₁ hzB1)) (hU₂_X₂ (hB₂_U₂ hzB2))
      have hunion_vdisj : ∀ {Q₁ Q₂ : Finset (Finset V)} {Z₁ Z₂ : Finset V},
          IsTrianglePacking H Q₁ → IsTrianglePacking H Q₂ →
          (∀ T ∈ Q₁, T ⊆ Z₁ ∧ T.Nonempty) → (∀ T ∈ Q₂, T ⊆ Z₂ ∧ T.Nonempty) →
          Disjoint Z₁ Z₂ → IsTrianglePacking H (Q₁ ∪ Q₂) ∧ (Q₁ ∪ Q₂).card = Q₁.card + Q₂.card := by
        intro Q₁ Q₂ Z₁ Z₂ hq₁ hq₂ hz₁ hz₂ hdZ
        have hdQ : Disjoint Q₁ Q₂ := by
          rw [Finset.disjoint_left]; intro T h1 h2
          obtain ⟨v, hv⟩ := (hz₁ T h1).2
          exact Finset.disjoint_left.mp hdZ ((hz₁ T h1).1 hv) ((hz₂ T h2).1 hv)
        refine ⟨⟨fun T hT ↦ (mem_union.mp hT).elim (hq₁.1 T) (hq₂.1 T), ?_⟩,
          card_union_of_disjoint hdQ⟩
        intro T₁ h₁ T₂ h₂ hne
        rcases mem_union.mp h₁ with h1a | h1b <;> rcases mem_union.mp h₂ with h2a | h2b
        · exact hq₁.2 h1a h2a hne
        · rw [Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono (hz₁ T₁ h1a).1 (hz₂ T₂ h2b).1 hdZ)]
          simp
        · rw [Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono (hz₂ T₁ h1b).1 (hz₁ T₂ h2a).1 hdZ.symm)]
          simp
        · exact hq₂.2 h1b h2b hne
      have hp12 := hunion_vdisj hsp₁.2.1 hsp₂.2.1
        (fun T hT ↦ ⟨(hsp₁.2.2 T hT).2.1, ⟨a₂, (hsp₁.2.2 T hT).1⟩⟩)
        (fun T hT ↦ ⟨(hsp₂.2.2 T hT).2.1, ⟨b₂, (hsp₂.2.2 T hT).1⟩⟩) hdisj_W12
      have hp34 := hunion_vdisj hsp₃.2.1 hsp₄.2.1
        (fun T hT ↦ ⟨(hsp₃.2.2 T hT).2.1, ⟨a₁, (hsp₃.2.2 T hT).1⟩⟩)
        (fun T hT ↦ ⟨(hsp₄.2.2 T hT).2.1, ⟨b₁, (hsp₄.2.2 T hT).1⟩⟩) hdisj_W34
      have hp_all := hunion_vdisj hp12.1 hp34.1
        (fun T hT ↦ (mem_union.mp hT).elim
          (fun h ↦ ⟨Subset.trans (hsp₁.2.2 T h).2.1 subset_union_left, ⟨a₂, (hsp₁.2.2 T h).1⟩⟩)
          (fun h ↦ ⟨Subset.trans (hsp₂.2.2 T h).2.1 subset_union_right, ⟨b₂, (hsp₂.2.2 T h).1⟩⟩))
        (fun T hT ↦ (mem_union.mp hT).elim
          (fun h ↦ ⟨Subset.trans (hsp₃.2.2 T h).2.1 subset_union_left, ⟨a₁, (hsp₃.2.2 T h).1⟩⟩)
          (fun h ↦ ⟨Subset.trans (hsp₄.2.2 T h).2.1 subset_union_right, ⟨b₁, (hsp₄.2.2 T h).1⟩⟩))
        hdisj_W12_34
      let T_all := (P₁ ∪ P₂) ∪ (P₃ ∪ P₄)
      let num : Finset V → ℕ := fun T ↦ if T ∈ T_all then 1 else 0
      refine ⟨num, ?_, ?_, ?_⟩
      · intro T hne
        have hmem : T ∈ T_all := by by_contra hnot; simp [num, hnot] at hne
        refine ⟨hp_all.1.1 T hmem, ?_⟩
        rcases mem_union.mp hmem with h12 | h34
        · rcases mem_union.mp h12 with h1 | h2
          · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₁.2.2 T h1).2.2]; decide)
            have hvi := mem_inter.mp hv
            exact ⟨⟨v, mem_inter.mpr ⟨hvi.1, hU₁_X₁ (hA₁_U₁ hvi.2)⟩⟩,
              ⟨a₂, mem_inter.mpr ⟨(hsp₁.2.2 T h1).1, hab₂_mem.2.1⟩⟩⟩
          · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₂.2.2 T h2).2.2]; decide)
            have hvi := mem_inter.mp hv
            exact ⟨⟨v, mem_inter.mpr ⟨hvi.1, hU₁_X₁ (hB₁_U₁ hvi.2)⟩⟩,
              ⟨b₂, mem_inter.mpr ⟨(hsp₂.2.2 T h2).1, hab₂_mem.2.2⟩⟩⟩
        · rcases mem_union.mp h34 with h3 | h4
          · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₃.2.2 T h3).2.2]; decide)
            have hvi := mem_inter.mp hv
            exact ⟨⟨a₁, mem_inter.mpr ⟨(hsp₃.2.2 T h3).1, hab₁_mem.2.1⟩⟩,
              ⟨v, mem_inter.mpr ⟨hvi.1, hU₂_X₂ (hA₂_U₂ hvi.2)⟩⟩⟩
          · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₄.2.2 T h4).2.2]; decide)
            have hvi := mem_inter.mp hv
            exact ⟨⟨b₁, mem_inter.mpr ⟨(hsp₄.2.2 T h4).1, hab₁_mem.2.2⟩⟩,
              ⟨v, mem_inter.mpr ⟨hvi.1, hU₂_X₂ (hB₂_U₂ hvi.2)⟩⟩⟩
      · intro e
        simp only [num, ← Finset.sum_filter]
        have hEq : ((Finset.univ : Finset (Finset V)).filter (fun T ↦ e ∈ triangleEdges T)).filter
            (fun T ↦ T ∈ T_all) = T_all.filter (fun T ↦ e ∈ triangleEdges T) := by
          ext T; simp [and_comm]
        rw [hEq, Finset.sum_const, smul_eq_mul, mul_one]
        refine Finset.card_le_one.mpr fun T₁ h₁ T₂ h₂ ↦ ?_
        by_contra hne
        have hdisj_e := card_inter_le_one_iff_disjoint_triangleEdges.mp
          (hp_all.1.2 (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hne)
        exact Finset.disjoint_left.mp hdisj_e (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
      · have hsum_num : (∑ T : Finset V, (num T : ℝ)) = (T_all.card : ℝ) := by
          have hite : ∀ T : Finset V, ((num T : ℕ) : ℝ) =
              if T ∈ T_all then (1 : ℝ) else 0 := by intro T; dsimp only [num]; split_ifs <;> simp
          simp_rw [hite, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_num]
        have hTcard : T_all.card = A₁.card / 2 + B₁.card / 2 + A₂.card / 2 + B₂.card / 2 := by
          change ((P₁ ∪ P₂) ∪ (P₃ ∪ P₄)).card = _
          rw [hp_all.2, hp12.2, hp34.2, hsp₁.1, hsp₂.1, hsp₃.1, hsp₄.1,
            hEA₁_card, hEB₁_card, hEA₂_card, hEB₂_card]
          omega
        have hk_def := bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁
        change bipartiteCutDefect Hᶜ X₁ = B₁_edges.card + B₂_edges.card at hk_def
        have hnat : Fintype.card V + P_B.card ≤
            2 * T_all.card + 3 * P_B.card + bipartiteCutDefect Hᶜ X₁ + 10 := by
          have hS₁_le : S₁.card + m₁ + 1 ≤ B₁_edges.card :=
            (Nat.add_le_add_right (Nat.add_le_add_right hS₁_card m₁) 1).trans hremB₁_card
          have hS₂_le : S₂.card + m₂ + 1 ≤ B₂_edges.card :=
            (Nat.add_le_add_right (Nat.add_le_add_right hS₂_card m₂) 1).trans hremB₂_card
          omega
        have hcast := Nat.cast_le (α := ℝ).mpr hnat
        push_cast at hcast
        linarith only [hcast]

/-- **Claim 4.2.2 (`claim:one-side-unsaturated`, `L572–L599`, `0` Hamilton cycles!)**. -/
private lemma claim_one_side_unsaturated
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (X₁ : Finset V) (hX₂_le_X₁ : (Finset.univ \ X₁).card ≤ X₁.card)
    (h7_X₂ : 7 ≤ (Finset.univ \ X₁).card)
    (M : Finset (Sym2 V)) (hM : IsCrossMatching X₁ (Finset.univ \ X₁) M)
    (P_B : Finset (Finset V))
    (hPB_valid : IsTrianglePacking Hᶜ P_B ∧
      (∀ T ∈ P_B, IsCrossTriangle X₁ (Finset.univ \ X₁) T))
    (hno_common_1 : ∀ {a b : V}, s(a, b) ∈ graphEdgesIn Hᶜ X₁ →
      (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      ∀ v ∈ (Finset.univ \ X₁) \ (Finset.univ \ X₁).filter (fun z ↦ ∃ T ∈ P_B, z ∈ T),
        s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v)
    (hno_common_2 : ∀ {a b : V}, s(a, b) ∈ graphEdgesIn Hᶜ (Finset.univ \ X₁) →
      (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      ∀ v ∈ X₁ \ X₁.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T),
        s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v)
    {m₁ m₂ : ℕ} (hm_eq : m₁ + m₂ = P_B.card)
    (hcov₁ : ((graphEdgesIn Hᶜ X₁).filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)).card = m₁)
    (hcov₂ : ((graphEdgesIn Hᶜ (Finset.univ \ X₁)).filter
      (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)).card = m₂)
    (hone : (m₁ = (graphEdgesIn Hᶜ X₁).card ∧ m₂ < (graphEdgesIn Hᶜ (Finset.univ \ X₁)).card) ∨
      (m₂ = (graphEdgesIn Hᶜ (Finset.univ \ X₁)).card ∧ m₁ < (graphEdgesIn Hᶜ X₁).card)) :
    ∃ (r : ℕ) (num : Finset V → ℕ),
      1 ≤ r ∧
      (∀ T, num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ (Finset.univ \ X₁) T) ∧
      (∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ r) ∧
      ((∑ T : Finset V with (T ∩ X₁).card ≠ 2, num T) ≤ r ∨
        m₁ ≠ (graphEdgesIn Hᶜ X₁).card) ∧
      (r : ℝ) * (((Finset.univ \ X₁).card : ℝ) - 3 * (P_B.card : ℝ) - 2 -
          (if bipartiteCutDefect Hᶜ X₁ ≤ 2 then (1 : ℝ) else 0)) ≤
        2 * (∑ T : Finset V, (num T : ℝ)) := by
  classical
  let X₂ := Finset.univ \ X₁
  let m := P_B.card
  let k := bipartiteCutDefect Hᶜ X₁
  change X₂.card ≤ X₁.card at hX₂_le_X₁
  change 7 ≤ X₂.card at h7_X₂
  change m₁ + m₂ = m at hm_eq
  change ((graphEdgesIn Hᶜ X₂).filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)).card = m₂ at hcov₂
  change (m₁ = (graphEdgesIn Hᶜ X₁).card ∧ m₂ < (graphEdgesIn Hᶜ X₂).card) ∨
    (m₂ = (graphEdgesIn Hᶜ X₂).card ∧ m₁ < (graphEdgesIn Hᶜ X₁).card) at hone
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have huniv_X : X₁ ∪ X₂ = Finset.univ := by ext v; simp [X₂]
  have hk_eq : (graphEdgesIn Hᶜ X₁).card + (graphEdgesIn Hᶜ X₂).card = k :=
    (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  let X_σ : Finset V := if m₁ = (graphEdgesIn Hᶜ X₁).card then X₁ else X₂
  let X_τ : Finset V := if m₁ = (graphEdgesIn Hᶜ X₁).card then X₂ else X₁
  let B_σ := graphEdgesIn Hᶜ X_σ
  let B_τ := graphEdgesIn Hᶜ X_τ
  let cov_σ := B_σ.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  let cov_τ := B_τ.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  let used_σ := X_σ.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T)
  have hused_σ_sub : used_σ ⊆ X_σ := filter_subset _ _
  have hpair_στ : (X_τ = X₁ ∧ X_σ = X₂) ∨ (X_τ = X₂ ∧ X_σ = X₁) := by
    dsimp only [X_σ, X_τ]; by_cases h1 : m₁ = (graphEdgesIn Hᶜ X₁).card <;> simp [h1]
  have hdisj_στ : Disjoint X_τ X_σ := by
    rcases hpair_στ with ⟨hτ, hσ⟩ | ⟨hτ, hσ⟩
    · rw [hτ, hσ]; exact hdisj_X
    · rw [hτ, hσ]; exact hdisj_X.symm
  have hX_σ_ge_X₂ : X₂.card ≤ X_σ.card := by
    dsimp only [X_σ]; split_ifs; exact hX₂_le_X₁; exact le_rfl
  have hX_σ_ge7 : 7 ≤ X_σ.card := le_trans h7_X₂ hX_σ_ge_X₂
  have hcov_σ_eq : cov_σ = B_σ := by
    dsimp only [cov_σ, B_σ, X_σ]
    split_ifs with h1
    · exact Finset.eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcov₁]; omega)
    · have h2 : m₂ = (graphEdgesIn Hᶜ X₂).card := (hone.resolve_left fun h ↦ h1 h.1).1
      exact Finset.eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcov₂]; omega)
  have huncov_τ_card : (B_τ \ cov_τ).card = k - m := by
    have hcov_τ_sub : cov_τ ⊆ B_τ := filter_subset _ _
    have hadd := Finset.card_sdiff_add_card_eq_card hcov_τ_sub
    dsimp only [cov_τ, B_τ, X_τ] at hadd ⊢
    split_ifs at hadd ⊢ with h1
    · rw [hcov₂] at hadd; omega
    · have h2 : m₂ = (graphEdgesIn Hᶜ X₂).card := (hone.resolve_left fun h ↦ h1 h.1).1
      rw [hcov₁] at hadd; omega
  have hm_lt_k : m < k := by
    rcases hone with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega
  have hX_σ_clean_clique : ∀ u ∈ X_σ \ used_σ, ∀ v ∈ X_σ \ used_σ, u ≠ v → H.Adj u v := by
    intro u hu v hv huv
    by_contra hnot_red
    have hblue : s(u, v) ∈ B_σ :=
      mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨huv, hnot_red⟩),
        mem_intraEdges_iff.mpr ⟨huv, (mem_sdiff.mp hu).1, (mem_sdiff.mp hv).1⟩⟩
    rw [← hcov_σ_eq, mem_filter] at hblue
    obtain ⟨T, hTP, heT⟩ := hblue.2
    have hte := mem_triangleEdges_iff.mp heT
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, T, hTP, hte.2.1⟩)
  have hused_σ_le : used_σ.card ≤ 2 * m := by
    have hsub : used_σ ⊆ P_B.biUnion (fun T ↦ T ∩ X_σ) := by
      intro v hv
      have hf := mem_filter.mp hv
      obtain ⟨T, hTP, hvT⟩ := hf.2
      exact mem_biUnion.mpr ⟨T, hTP, mem_inter.mpr ⟨hvT, hf.1⟩⟩
    calc
      used_σ.card ≤ (P_B.biUnion (fun T ↦ T ∩ X_σ)).card := Finset.card_le_card hsub
      _ ≤ ∑ T ∈ P_B, (T ∩ X_σ).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ P_B, 2 := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hcl := hPB_valid.1.1 T hT
          have hcr := crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2 T hT)
          rcases hpair_στ with ⟨_, hσ⟩ | ⟨_, hσ⟩
          · rw [hσ]; rcases hcr with ⟨_, hc2, _, _⟩ | ⟨_, hc2, _, _⟩ <;> omega
          · rw [hσ]; rcases hcr with ⟨hc1, _, _, _⟩ | ⟨hc1, _, _, _⟩ <;> omega
      _ = 2 * m := by simp [m, mul_comm]
  have hno_common_στ : ∀ {a b : V}, s(a, b) ∈ B_τ →
      (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      ∀ v ∈ X_σ \ used_σ, s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v := by
    intro a b hab hnot v hv hMa hMb
    dsimp only [B_τ, X_τ, X_σ, used_σ] at hab hv
    by_cases h1 : m₁ = (graphEdgesIn Hᶜ X₁).card
    · simp only [h1, ↓reduceIte] at hab hv
      exact hno_common_2 hab hnot v hv hMa hMb
    · simp only [h1, ↓reduceIte] at hab hv
      exact hno_common_1 hab hnot v hv hMa hMb
  have hM_deg : ∀ (u : V) (U : Finset V), (U.filter (fun v ↦ s(u, v) ∈ M)).card ≤ 1 :=
    fun u U ↦ isCrossMatching_partner_card_le_one hM u U
  let NR (x : V) : Finset V := (X_σ \ used_σ).filter (fun v ↦ H.Adj x v ∧ s(x, v) ∉ M)
  have hcross_of_star : ∀ {ap : V} {U_sub : Finset V} {u v : V},
      ap ∈ X_τ → U_sub ⊆ X_σ \ used_σ → u ∈ U_sub → v ∈ U_sub → u ≠ v →
      IsCrossTriangle X₁ X₂ ({ap, u, v} : Finset V) ∧ (({ap, u, v} : Finset V) ∩ X_σ).card = 2 := by
    intro ap U_sub u v hapX hU hu hv huv
    have huσ : u ∈ X_σ := (mem_sdiff.mp (hU hu)).1
    have hvσ : v ∈ X_σ := (mem_sdiff.mp (hU hv)).1
    have hap_not : ap ∉ X_σ := Finset.disjoint_left.mp hdisj_στ hapX
    have hinter_eq : ({ap, u, v} : Finset V) ∩ X_σ = {u, v} := by
      ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact False.elim (hap_not hz)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), huσ⟩
        · exact ⟨Or.inr (Or.inr rfl), hvσ⟩
    refine ⟨?_, by rw [hinter_eq, card_pair huv]⟩
    rcases hpair_στ with ⟨hτ1, hσ2⟩ | ⟨hτ2, hσ1⟩
    · rw [← hτ1, ← hσ2]
      exact ⟨⟨ap, mem_inter.mpr ⟨by simp, hapX⟩⟩, ⟨u, mem_inter.mpr ⟨by simp, huσ⟩⟩⟩
    · rw [← hσ1, ← hτ2]
      exact ⟨⟨u, mem_inter.mpr ⟨by simp, huσ⟩⟩, ⟨ap, mem_inter.mpr ⟨by simp, hapX⟩⟩⟩
  have htwo_star_bound : ∀ {a b : V}, a ∈ X_τ → b ∈ X_τ → a ≠ b →
      s(a, b) ∈ B_τ → (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      (X_σ.card ≤ (NR a).card + (NR b \ NR a).card + used_σ.card + 2) ∧
      ∃ (r : ℕ) (num : Finset V → ℕ),
        1 ≤ r ∧
        (∀ T, num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ X₂ T ∧ (T ∩ X_σ).card = 2) ∧
        (∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ r) ∧
        2 * (∑ T : Finset V, (num T : ℝ)) =
          (r : ℝ) * (((NR a).card : ℝ) + ((NR b \ NR a).card : ℝ) -
            (if (NR a).card = 1 then (1 : ℝ) else 0) -
            (if (NR b \ NR a).card = 1 then (1 : ℝ) else 0)) := by
    intro a b haX hbX hab he_blue hnot_cov
    let A := NR a
    let B := NR b \ NR a
    have hA_sub : A ⊆ X_σ \ used_σ := filter_subset _ _
    have hB_sub : B ⊆ X_σ \ used_σ := Subset.trans sdiff_subset (filter_subset _ _)
    have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
    have hrem_le2 : ((X_σ \ used_σ) \ (A ∪ B)).card ≤ 2 := by
      have hsub_M : (X_σ \ used_σ) \ (A ∪ B) ⊆
          (X_σ \ used_σ).filter (fun v ↦ s(a, v) ∈ M) ∪
          (X_σ \ used_σ).filter (fun v ↦ s(b, v) ∈ M) := by
        intro v hv
        have hvs := mem_sdiff.mp hv
        by_cases hMa : s(a, v) ∈ M
        · exact mem_union_left _ (mem_filter.mpr ⟨hvs.1, hMa⟩)
        · by_cases hMb : s(b, v) ∈ M
          · exact mem_union_right _ (mem_filter.mpr ⟨hvs.1, hMb⟩)
          · exfalso
            rcases hno_common_στ he_blue hnot_cov v hvs.1 hMa hMb with ha | hb
            · exact hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, ha, hMa⟩))
            · have hnA : v ∉ A := fun hA ↦ hvs.2 (mem_union_left _ hA)
              exact hvs.2 (mem_union_right _
                (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvs.1, hb, hMb⟩, hnA⟩))
      exact (Finset.card_le_card hsub_M).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (hM_deg a _) (hM_deg b _)))
    have hcard_AB : X_σ.card ≤ A.card + B.card + used_σ.card + 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (union_subset hA_sub hB_sub)
      rw [card_union_of_disjoint hdisj_AB] at h1
      have h2 := Finset.card_sdiff_add_card_eq_card hused_σ_sub
      omega
    refine ⟨hcard_AB, ?_⟩
    have ha_notA : a ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj_στ haX (mem_sdiff.mp (hA_sub h)).1
    have hb_notB : b ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj_στ hbX (mem_sdiff.mp (hB_sub h)).1
    obtain ⟨r₁, num₁, hr₁, hsupp₁, hload₁, _, hwt₁, _⟩ :=
      exists_clique_star_rational_packing H ha_notA
        (fun u hu v hv ↦ hX_σ_clean_clique u (hA_sub hu) v (hA_sub hv))
        (fun u hu ↦ (mem_filter.mp hu).2.1)
    obtain ⟨r₂, num₂, hr₂, hsupp₂, hload₂, _, hwt₂, _⟩ :=
      exists_clique_star_rational_packing H hb_notB
        (fun u hu v hv ↦ hX_σ_clean_clique u (hB_sub hu) v (hB_sub hv))
        (fun u hu ↦ (mem_filter.mp (mem_sdiff.mp hu).1).2.1)
    have hdisj_verts : Disjoint (insert a A) (insert b B) := by
      rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or, Finset.disjoint_insert_right]
      exact ⟨⟨hab, fun h ↦ Finset.disjoint_left.mp hdisj_στ haX (mem_sdiff.mp (hB_sub h)).1⟩,
        fun h ↦ Finset.disjoint_left.mp hdisj_στ hbX (mem_sdiff.mp (hA_sub h)).1, hdisj_AB⟩
    let r := r₁ * r₂
    let num : Finset V → ℕ := fun T ↦ r₂ * num₁ T + r₁ * num₂ T
    refine ⟨r, num, Nat.mul_pos hr₁ hr₂, ?_, ?_, ?_⟩
    · intro T hne
      by_cases h1 : num₁ T = 0
      · have h2 : num₂ T ≠ 0 := fun h0 ↦ by simp [num, h1, h0] at hne
        obtain ⟨u, hu, v, hv, huv, rfl, hcl⟩ := hsupp₂ T h2
        exact ⟨hcl, (hcross_of_star hbX hB_sub hu hv huv).1,
          (hcross_of_star hbX hB_sub hu hv huv).2⟩
      · obtain ⟨u, hu, v, hv, huv, rfl, hcl⟩ := hsupp₁ T h1
        exact ⟨hcl, (hcross_of_star haX hA_sub hu hv huv).1,
          (hcross_of_star haX hA_sub hu hv huv).2⟩
    · intro e
      dsimp only [num, r]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      by_cases h1 : (∑ T : Finset V with e ∈ triangleEdges T, num₁ T) = 0
      · rw [h1, mul_zero, zero_add]; exact Nat.mul_le_mul_left r₁ (hload₂ e)
      · have h2 : (∑ T : Finset V with e ∈ triangleEdges T, num₂ T) = 0 := by
          obtain ⟨T₁, hT₁f, hT₁ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
          obtain ⟨u₁, hu₁, v₁, hv₁, _, rfl, _⟩ := hsupp₁ T₁ hT₁ne
          refine Finset.sum_eq_zero fun T₂ hT₂f ↦ ?_
          by_contra hT₂ne
          obtain ⟨u₂, hu₂, v₂, hv₂, _, rfl, _⟩ := hsupp₂ T₂ hT₂ne
          induction e using Sym2.ind with
          | _ x y =>
            have hte₁ := mem_triangleEdges_iff.mp (mem_filter.mp hT₁f).2
            have hte₂ := mem_triangleEdges_iff.mp (mem_filter.mp hT₂f).2
            have hx1 : x ∈ insert a A := by
              have h := hte₁.2.1; simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem hu₁
              · exact mem_insert_of_mem hv₁
            have hx2 : x ∈ insert b B := by
              have h := hte₂.2.1; simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem hu₂
              · exact mem_insert_of_mem hv₂
            exact Finset.disjoint_left.mp hdisj_verts hx1 hx2
        rw [h2, mul_zero, add_zero, mul_comm r₁ r₂]; exact Nat.mul_le_mul_left r₂ (hload₁ e)
    · dsimp only [num, r]
      simp_rw [Nat.cast_add, Nat.cast_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith only [hwt₁, hwt₂]
  have hS₂_guard : ∀ (num' : Finset V → ℕ),
      (∀ T, num' T ≠ 0 → (T ∩ X_σ).card = 2) →
      ((∑ T : Finset V with (T ∩ X₁).card ≠ 2, num' T) = 0 ∨ m₁ ≠ (graphEdgesIn Hᶜ X₁).card) := by
    intro num' hsp
    by_cases h1 : m₁ = (graphEdgesIn Hᶜ X₁).card
    · left
      have hσ1 : X_σ = X₁ := by dsimp only [X_σ]; simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hTf ↦ ?_
      by_contra hne
      have hc := hsp T hne
      rw [hσ1] at hc
      exact (mem_filter.mp hTf).2 hc
    · exact Or.inr h1
  obtain ⟨e₀, he₀_mem⟩ := Finset.card_pos.mp (by rw [huncov_τ_card]; omega)
  have he₀ := mem_sdiff.mp he₀_mem
  induction e₀ using Sym2.ind with
  | _ a₀ b₀ =>
    have hab₀ := mem_intraEdges_iff.mp (mem_inter.mp he₀.1).2
    have hnot₀ : ¬ ∃ T ∈ P_B, s(a₀, b₀) ∈ triangleEdges T := fun h ↦
      he₀.2 (mem_filter.mpr ⟨he₀.1, h⟩)
    obtain ⟨hcard₀, r₀, num₀, hr₀, hsupp₀, hload₀, hwt₀⟩ :=
      htwo_star_bound hab₀.2.1 hab₀.2.2 hab₀.1 he₀.1 hnot₀
    by_cases hm2 : 2 ≤ m
    · refine ⟨r₀, num₀, hr₀, fun T h ↦ ⟨(hsupp₀ T h).1, (hsupp₀ T h).2.1⟩, hload₀, ?_, ?_⟩
      · rcases hS₂_guard num₀ (fun T h ↦ (hsupp₀ T h).2.2) with h0 | hne1
        · left; rw [h0]; omega
        · exact Or.inr hne1
      · rw [hwt₀]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (if (NR a₀).card = 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h2 : (if (NR b₀ \ NR a₀).card = 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if k ≤ 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have hnat : X₂.card ≤ (NR a₀).card + (NR b₀ \ NR a₀).card + 2 * m + 2 := by omega
        have hc := Nat.cast_le (α := ℝ).mpr hnat
        have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        push_cast at hc
        change (X₂.card : ℝ) - 3 * (m : ℝ) - 2 - (if k ≤ 2 then 1 else 0) ≤ _
        linarith only [h1, h2, h3, hc, hm2R]
    · by_cases hm1 : m = 1
      · refine ⟨r₀, num₀, hr₀, fun T h ↦ ⟨(hsupp₀ T h).1, (hsupp₀ T h).2.1⟩, hload₀, ?_, ?_⟩
        · rcases hS₂_guard num₀ (fun T h ↦ (hsupp₀ T h).2.2) with h0 | hne1
          · left; rw [h0]; omega
          · exact Or.inr hne1
        · rw [hwt₀]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hge3 : 3 ≤ (NR a₀).card + (NR b₀ \ NR a₀).card := by omega
          have hnot_both1 : (if (NR a₀).card = 1 then (1 : ℝ) else 0) +
              (if (NR b₀ \ NR a₀).card = 1 then (1 : ℝ) else 0) ≤ 1 := by
            by_cases ha1 : (NR a₀).card = 1 <;> by_cases hb1 : (NR b₀ \ NR a₀).card = 1
            · omega
            · simp [ha1, hb1]
            · simp [ha1, hb1]
            · simp [ha1, hb1]
          have h3 : (0 : ℝ) ≤ (if k ≤ 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have hnat : X₂.card ≤ (NR a₀).card + (NR b₀ \ NR a₀).card + 4 := by omega
          have hc := Nat.cast_le (α := ℝ).mpr hnat
          have hm1R : (m : ℝ) = 1 := by exact_mod_cast hm1
          push_cast at hc
          change (X₂.card : ℝ) - 3 * (m : ℝ) - 2 - (if k ≤ 2 then 1 else 0) ≤ _
          linarith only [hnot_both1, h3, hc, hm1R]
      · have hm0 : m = 0 := by omega
        have hused0_card : used_σ.card = 0 := by omega
        have hused0 : used_σ = ∅ := Finset.card_eq_zero.mp hused0_card
        have hPB_empty : P_B = ∅ := Finset.card_eq_zero.mp hm0
        by_cases hk2 : k ≤ 2
        · refine ⟨r₀, num₀, hr₀, fun T h ↦ ⟨(hsupp₀ T h).1, (hsupp₀ T h).2.1⟩, hload₀, ?_, ?_⟩
          · rcases hS₂_guard num₀ (fun T h ↦ (hsupp₀ T h).2.2) with h0 | hne1
            · left; rw [h0]; omega
            · exact Or.inr hne1
          · rw [hwt₀]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hge5 : 5 ≤ (NR a₀).card + (NR b₀ \ NR a₀).card := by omega
            have hnot_both1 : (if (NR a₀).card = 1 then (1 : ℝ) else 0) +
                (if (NR b₀ \ NR a₀).card = 1 then (1 : ℝ) else 0) ≤ 1 := by
              by_cases ha1 : (NR a₀).card = 1 <;> by_cases hb1 : (NR b₀ \ NR a₀).card = 1
              · omega
              · simp [ha1, hb1]
              · simp [ha1, hb1]
              · simp [ha1, hb1]
            have hnat : X₂.card ≤ (NR a₀).card + (NR b₀ \ NR a₀).card + 2 := by omega
            have hc := Nat.cast_le (α := ℝ).mpr hnat
            have hm0R : (m : ℝ) = 0 := by exact_mod_cast hm0
            push_cast at hc
            change (X₂.card : ℝ) - 3 * (m : ℝ) - 2 - (if k ≤ 2 then 1 else 0) ≤ _
            simp only [hk2, ↓reduceIte, hm0R]
            linarith only [hnot_both1, hc]
        · have hk3 : 3 ≤ k := by omega
          have hcov_τ_empty : cov_τ = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro e _ ⟨T, hTP, _⟩; simp [hPB_empty] at hTP
          have hB_τ_card : B_τ.card = k := by
            rw [hcov_τ_empty, sdiff_empty, hm0] at huncov_τ_card; omega
          let highVerts : Finset V := X_τ.filter (fun x ↦ X_σ.card - 3 ≤ (NR x).card)
          by_cases htwo_high : 2 ≤ highVerts.card
          · obtain ⟨P₂, hP₂_sub, hP₂_card⟩ := Finset.exists_subset_card_eq htwo_high
            obtain ⟨a₁, a₂, ha₁_ne_a₂, rfl⟩ := Finset.card_eq_two.mp hP₂_card
            have ha₁_mem := mem_filter.mp (@hP₂_sub a₁ (by simp))
            have ha₂_mem := mem_filter.mp (@hP₂_sub a₂ (by simp))
            have hNR₁_sub : NR a₁ ⊆ X_σ \ used_σ := filter_subset _ _
            have hNR₂_sub : NR a₂ ⊆ X_σ \ used_σ := filter_subset _ _
            obtain ⟨r₁, num₁, hr₁, hsupp₁, hload₁, hintra₁, hwt₁, hr₁_eq⟩ :=
              exists_clique_star_rational_packing H
                (fun h ↦ Finset.disjoint_left.mp hdisj_στ ha₁_mem.1 (mem_sdiff.mp (hNR₁_sub h)).1)
                (fun u hu v hv ↦ hX_σ_clean_clique u (hNR₁_sub hu) v (hNR₁_sub hv))
                (fun u hu ↦ (mem_filter.mp hu).2.1)
            obtain ⟨r₂, num₂, hr₂, hsupp₂, hload₂, hintra₂, hwt₂, hr₂_eq⟩ :=
              exists_clique_star_rational_packing H
                (fun h ↦ Finset.disjoint_left.mp hdisj_στ ha₂_mem.1 (mem_sdiff.mp (hNR₂_sub h)).1)
                (fun u hu v hv ↦ hX_σ_clean_clique u (hNR₂_sub hu) v (hNR₂_sub hv))
                (fun u hu ↦ (mem_filter.mp hu).2.1)
            have hr₁_ge3 : 3 ≤ r₁ := by rw [hr₁_eq (by omega)]; omega
            have hr₂_ge3 : 3 ≤ r₂ := by rw [hr₂_eq (by omega)]; omega
            let r := r₁ * r₂
            let num : Finset V → ℕ := fun T ↦ r₂ * num₁ T + r₁ * num₂ T
            have hsupp_ov : ∀ T, num T ≠ 0 →
                H.IsNClique 3 T ∧ IsCrossTriangle X₁ X₂ T ∧ (T ∩ X_σ).card = 2 := by
              intro T hne
              by_cases h1 : num₁ T = 0
              · have h2 : num₂ T ≠ 0 := fun h0 ↦ by simp [num, h1, h0] at hne
                obtain ⟨u, hu, v, hv, huv, rfl, hcl⟩ := hsupp₂ T h2
                exact ⟨hcl, (hcross_of_star ha₂_mem.1 hNR₂_sub hu hv huv).1,
                  (hcross_of_star ha₂_mem.1 hNR₂_sub hu hv huv).2⟩
              · obtain ⟨u, hu, v, hv, huv, rfl, hcl⟩ := hsupp₁ T h1
                exact ⟨hcl, (hcross_of_star ha₁_mem.1 hNR₁_sub hu hv huv).1,
                  (hcross_of_star ha₁_mem.1 hNR₁_sub hu hv huv).2⟩
            refine ⟨r, num, Nat.mul_pos hr₁ hr₂,
              fun T h ↦ ⟨(hsupp_ov T h).1, (hsupp_ov T h).2.1⟩, ?_, ?_, ?_⟩
            · intro e
              dsimp only [num, r]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              induction e using Sym2.ind with
              | _ x y =>
                by_cases hboth_σ : x ∈ X_σ ∧ y ∈ X_σ ∧ x ≠ y
                · have hs₁ : (∑ T : Finset V with s(x, y) ∈ triangleEdges T, num₁ T) ≤ 1 := by
                    by_cases hx1 : x ∈ NR a₁ ∧ y ∈ NR a₁
                    · exact hintra₁ x hx1.1 y hx1.2 hboth_σ.2.2
                    · have h0 : (∑ T : Finset V with s(x, y) ∈ triangleEdges T, num₁ T) = 0 := by
                        refine Finset.sum_eq_zero fun T hTf ↦ ?_
                        by_contra hne
                        obtain ⟨u, hu, v, hv, _, rfl, _⟩ := hsupp₁ T hne
                        have hte := mem_triangleEdges_iff.mp (mem_filter.mp hTf).2
                        have hxa1 : x ≠ a₁ := fun h ↦
                          Finset.disjoint_right.mp hdisj_στ hboth_σ.1 (h ▸ ha₁_mem.1)
                        have hya1 : y ≠ a₁ := fun h ↦
                          Finset.disjoint_right.mp hdisj_στ hboth_σ.2.1 (h ▸ ha₁_mem.1)
                        have hxin : x ∈ NR a₁ := by
                          have h := hte.2.1; simp only [mem_insert, mem_singleton] at h
                          rcases h with rfl | rfl | rfl
                          · exact False.elim (hxa1 rfl)
                          · exact hu
                          · exact hv
                        have hyin : y ∈ NR a₁ := by
                          have h := hte.2.2; simp only [mem_insert, mem_singleton] at h
                          rcases h with rfl | rfl | rfl
                          · exact False.elim (hya1 rfl)
                          · exact hu
                          · exact hv
                        exact hx1 ⟨hxin, hyin⟩
                      omega
                  have hs₂ : (∑ T : Finset V with s(x, y) ∈ triangleEdges T, num₂ T) ≤ 1 := by
                    by_cases hx2 : x ∈ NR a₂ ∧ y ∈ NR a₂
                    · exact hintra₂ x hx2.1 y hx2.2 hboth_σ.2.2
                    · have h0 : (∑ T : Finset V with s(x, y) ∈ triangleEdges T, num₂ T) = 0 := by
                        refine Finset.sum_eq_zero fun T hTf ↦ ?_
                        by_contra hne
                        obtain ⟨u, hu, v, hv, _, rfl, _⟩ := hsupp₂ T hne
                        have hte := mem_triangleEdges_iff.mp (mem_filter.mp hTf).2
                        have hxa2 : x ≠ a₂ := fun h ↦
                          Finset.disjoint_right.mp hdisj_στ hboth_σ.1 (h ▸ ha₂_mem.1)
                        have hya2 : y ≠ a₂ := fun h ↦
                          Finset.disjoint_right.mp hdisj_στ hboth_σ.2.1 (h ▸ ha₂_mem.1)
                        have hxin : x ∈ NR a₂ := by
                          have h := hte.2.1; simp only [mem_insert, mem_singleton] at h
                          rcases h with rfl | rfl | rfl
                          · exact False.elim (hxa2 rfl)
                          · exact hu
                          · exact hv
                        have hyin : y ∈ NR a₂ := by
                          have h := hte.2.2; simp only [mem_insert, mem_singleton] at h
                          rcases h with rfl | rfl | rfl
                          · exact False.elim (hya2 rfl)
                          · exact hu
                          · exact hv
                        exact hx2 ⟨hxin, hyin⟩
                      omega
                  nlinarith only [hr₁_ge3, hr₂_ge3, hs₁, hs₂]
                · by_cases hs₁_zero : (∑ T : Finset V with s(x, y) ∈ triangleEdges T, num₁ T) = 0
                  · rw [hs₁_zero, mul_zero, zero_add]
                    exact Nat.mul_le_mul_left r₁ (hload₂ s(x, y))
                  · have hs₂_zero : (∑ T : Finset V with s(x, y) ∈ triangleEdges T, num₂ T) = 0 := by
                      obtain ⟨T₁, hT₁f, hT₁ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs₁_zero
                      obtain ⟨u₁, hu₁, v₁, hv₁, _, rfl, _⟩ := hsupp₁ T₁ hT₁ne
                      refine Finset.sum_eq_zero fun T₂ hT₂f ↦ ?_
                      by_contra hT₂ne
                      obtain ⟨u₂, hu₂, v₂, hv₂, _, rfl, _⟩ := hsupp₂ T₂ hT₂ne
                      have hte₁ := mem_triangleEdges_iff.mp (mem_filter.mp hT₁f).2
                      have hte₂ := mem_triangleEdges_iff.mp (mem_filter.mp hT₂f).2
                      have hu₁σ : u₁ ∈ X_σ := (mem_sdiff.mp (hNR₁_sub hu₁)).1
                      have hv₁σ : v₁ ∈ X_σ := (mem_sdiff.mp (hNR₁_sub hv₁)).1
                      have hu₂σ : u₂ ∈ X_σ := (mem_sdiff.mp (hNR₂_sub hu₂)).1
                      have hv₂σ : v₂ ∈ X_σ := (mem_sdiff.mp (hNR₂_sub hv₂)).1
                      have ha₁_notσ : a₁ ∉ X_σ := Finset.disjoint_left.mp hdisj_στ ha₁_mem.1
                      have hx1 : x = a₁ ∨ x ∈ X_σ := by
                        have h := hte₁.2.1; simp only [mem_insert, mem_singleton] at h
                        rcases h with rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr hu₁σ
                        · exact Or.inr hv₁σ
                      have hy1 : y = a₁ ∨ y ∈ X_σ := by
                        have h := hte₁.2.2; simp only [mem_insert, mem_singleton] at h
                        rcases h with rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr hu₁σ
                        · exact Or.inr hv₁σ
                      have hx2 : x = a₂ ∨ x ∈ X_σ := by
                        have h := hte₂.2.1; simp only [mem_insert, mem_singleton] at h
                        rcases h with rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr hu₂σ
                        · exact Or.inr hv₂σ
                      have hy2 : y = a₂ ∨ y ∈ X_σ := by
                        have h := hte₂.2.2; simp only [mem_insert, mem_singleton] at h
                        rcases h with rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr hu₂σ
                        · exact Or.inr hv₂σ
                      rcases hx1 with rfl | hxσ
                      · rcases hx2 with h12 | h1σ
                        · exact ha₁_ne_a₂ h12
                        · exact ha₁_notσ h1σ
                      · rcases hy1 with rfl | hyσ
                        · rcases hy2 with h12 | h1σ
                          · exact ha₁_ne_a₂ h12
                          · exact ha₁_notσ h1σ
                        · exact hboth_σ ⟨hxσ, hyσ, hte₁.1⟩
                    rw [hs₂_zero, mul_zero, add_zero, mul_comm r₁ r₂]
                    exact Nat.mul_le_mul_left r₂ (hload₁ s(x, y))
            · rcases hS₂_guard num (fun T h ↦ (hsupp_ov T h).2.2) with h0 | hne1
              · left; rw [h0]; omega
              · exact Or.inr hne1
            · dsimp only [num, r]
              simp_rw [Nat.cast_add, Nat.cast_mul]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have hn1 : (NR a₁).card ≠ 1 := by omega
              have hn2 : (NR a₂).card ≠ 1 := by omega
              simp only [hn1, hn2, ↓reduceIte, sub_zero] at hwt₁ hwt₂
              have hge_sum : (X₂.card : ℝ) - 2 ≤ ((NR a₁).card : ℝ) + ((NR a₂).card : ℝ) := by
                have hnat : X₂.card ≤ (NR a₁).card + (NR a₂).card + 2 := by omega
                have hc := Nat.cast_le (α := ℝ).mpr hnat
                push_cast at hc; linarith only [hc]
              have hm0R : (m : ℝ) = 0 := by exact_mod_cast hm0
              change ((r₁ : ℝ) * (r₂ : ℝ)) * ((X₂.card : ℝ) - 3 * (m : ℝ) - 2 -
                (if k ≤ 2 then 1 else 0)) ≤ _
              simp only [hk2, ↓reduceIte, hm0R]
              have hr1R : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg r₁
              have hr2R : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg r₂
              have hmul_sum := mul_le_mul_of_nonneg_left hge_sum (mul_nonneg hr1R hr2R)
              nlinarith only [hwt₁, hwt₂, hmul_sum]
          · have hhigh_le1 : highVerts.card ≤ 1 := by omega
            by_cases hex_good_edge : ∃ u ∈ X_τ, ∃ w ∈ X_τ, u ≠ w ∧ s(u, w) ∈ B_τ ∧
                X₂.card + (if (NR u).card = 1 then 1 else 0) +
                  (if (NR w \ NR u).card = 1 then 1 else 0) ≤
                  (NR u).card + (NR w \ NR u).card + 2
            · obtain ⟨u, huX, w, hwX, huw, he_uw, hgood⟩ := hex_good_edge
              have hnot_uw : ¬ ∃ T ∈ P_B, s(u, w) ∈ triangleEdges T := by
                rintro ⟨T, hTP, _⟩; simp [hPB_empty] at hTP
              obtain ⟨_, r_u, num_u, hr_u, hsupp_u, hload_u, hwt_u⟩ :=
                htwo_star_bound huX hwX huw he_uw hnot_uw
              refine ⟨r_u, num_u, hr_u,
                fun T h ↦ ⟨(hsupp_u T h).1, (hsupp_u T h).2.1⟩, hload_u, ?_, ?_⟩
              · rcases hS₂_guard num_u (fun T h ↦ (hsupp_u T h).2.2) with h0 | hne1
                · left; rw [h0]; omega
                · exact Or.inr hne1
              · rw [hwt_u]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hm0R : (m : ℝ) = 0 := by exact_mod_cast hm0
                change (X₂.card : ℝ) - 3 * (m : ℝ) - 2 - (if k ≤ 2 then 1 else 0) ≤ _
                simp only [hk2, ↓reduceIte, hm0R]
                let i₁ : ℕ := if (NR u).card = 1 then 1 else 0
                let i₂ : ℕ := if (NR w \ NR u).card = 1 then 1 else 0
                have hi₁ : (if (NR u).card = 1 then (1 : ℝ) else 0) = (i₁ : ℝ) := by
                  dsimp only [i₁]; split_ifs <;> simp
                have hi₂ : (if (NR w \ NR u).card = 1 then (1 : ℝ) else 0) = (i₂ : ℝ) := by
                  dsimp only [i₂]; split_ifs <;> simp
                rw [hi₁, hi₂]
                change X₂.card + i₁ + i₂ ≤ (NR u).card + (NR w \ NR u).card + 2 at hgood
                have hc : (X₂.card : ℝ) + (i₁ : ℝ) + (i₂ : ℝ) ≤
                    ((NR u).card : ℝ) + ((NR w \ NR u).card : ℝ) + 2 := by exact_mod_cast hgood
                linarith only [hc]
            · -- Unique high-degree star in `B_τ` (`L597–L599`)!
              have hedge_star_prop : ∀ {u w : V}, s(u, w) ∈ B_τ →
                  (u ∈ highVerts ∧ (NR u).card = X_σ.card - 3 ∧
                    (NR w).card = 1 ∧ Disjoint (NR u) (NR w)) ∨
                  (w ∈ highVerts ∧ (NR w).card = X_σ.card - 3 ∧
                    (NR u).card = 1 ∧ Disjoint (NR w) (NR u)) := by
                intro u w he_uw
                have huw_in := mem_intraEdges_iff.mp (mem_inter.mp he_uw).2
                have hnot_uw : ¬ ∃ T ∈ P_B, s(u, w) ∈ triangleEdges T := by
                  rintro ⟨T, hTP, _⟩; simp [hPB_empty] at hTP
                have hnot_wu : ¬ ∃ T ∈ P_B, s(w, u) ∈ triangleEdges T := by
                  simpa [Sym2.eq_swap] using hnot_uw
                have he_wu : s(w, u) ∈ B_τ := by simpa [Sym2.eq_swap] using he_uw
                obtain ⟨hc_uw, _⟩ := htwo_star_bound huw_in.2.1 huw_in.2.2 huw_in.1 he_uw hnot_uw
                obtain ⟨hc_wu, _⟩ := htwo_star_bound huw_in.2.2 huw_in.2.1 huw_in.1.symm he_wu hnot_wu
                have hfail_uw : ¬ (X₂.card + (if (NR u).card = 1 then 1 else 0) +
                    (if (NR w \ NR u).card = 1 then 1 else 0) ≤
                    (NR u).card + (NR w \ NR u).card + 2) := fun hg ↦
                  hex_good_edge ⟨u, huw_in.2.1, w, huw_in.2.2, huw_in.1, he_uw, hg⟩
                have hfail_wu : ¬ (X₂.card + (if (NR w).card = 1 then 1 else 0) +
                    (if (NR u \ NR w).card = 1 then 1 else 0) ≤
                    (NR w).card + (NR u \ NR w).card + 2) := fun hg ↦
                  hex_good_edge ⟨w, huw_in.2.2, u, huw_in.2.1, huw_in.1.symm, he_wu, hg⟩
                have hunion_eq1 : (NR u).card + (NR w \ NR u).card = (NR u ∪ NR w).card := by
                  rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
                have hunion_eq2 : (NR w).card + (NR u \ NR w).card = (NR u ∪ NR w).card := by
                  rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union,
                    union_comm]
                have hunion_exact : (NR u ∪ NR w).card = X_σ.card - 2 := by
                  by_contra hne_u
                  have hge1 : X_σ.card - 1 ≤ (NR u ∪ NR w).card := by omega
                  apply hfail_uw
                  by_cases h1 : (NR u).card = 1 <;> by_cases h2 : (NR w \ NR u).card = 1 <;>
                    simp only [h1, h2, ↓reduceIte] at * <;> omega
                have hor_1 : (NR u).card = 1 ∨ (NR w \ NR u).card = 1 := by
                  by_contra! hneither
                  apply hfail_uw; simp only [hneither.1, hneither.2, ↓reduceIte]; omega
                have hor_2 : (NR w).card = 1 ∨ (NR u \ NR w).card = 1 := by
                  by_contra! hneither
                  apply hfail_wu; simp only [hneither.1, hneither.2, ↓reduceIte]; omega
                rcases hor_1 with hu1 | hwu1
                · right
                  have hwu_big : (NR w \ NR u).card = X_σ.card - 3 := by omega
                  have hw_ge : X_σ.card - 3 ≤ (NR w).card :=
                    hwu_big ▸ Finset.card_le_card sdiff_subset
                  have hw_high : w ∈ highVerts := mem_filter.mpr ⟨huw_in.2.2, hw_ge⟩
                  have hw_le : (NR w).card ≤ (NR u ∪ NR w).card :=
                    Finset.card_le_card subset_union_right
                  have hw_ne1 : (NR w).card ≠ 1 := by omega
                  have huw_1 : (NR u \ NR w).card = 1 := hor_2.resolve_left hw_ne1
                  have hw_exact : (NR w).card = X_σ.card - 3 := by omega
                  have hEq_sdiff : NR u \ NR w = NR u :=
                    Finset.eq_of_subset_of_card_le sdiff_subset (by omega)
                  exact ⟨hw_high, hw_exact, hu1,
                    (Finset.sdiff_eq_self_iff_disjoint.mp hEq_sdiff).symm⟩
                · left
                  have hu_exact : (NR u).card = X_σ.card - 3 := by omega
                  have hu_high : u ∈ highVerts :=
                    mem_filter.mpr ⟨huw_in.2.1, le_of_eq hu_exact.symm⟩
                  have hw_not_high : w ∉ highVerts := fun hwh ↦
                    huw_in.1 (Finset.card_le_one.mp hhigh_le1 u hu_high w hwh)
                  have hw_lt : (NR w).card < X_σ.card - 3 := by
                    by_contra! hge; exact hw_not_high (mem_filter.mpr ⟨huw_in.2.2, hge⟩)
                  have hw1 : (NR w).card = 1 := hor_2.resolve_right (by omega)
                  have hEq_sdiff : NR w \ NR u = NR w :=
                    Finset.eq_of_subset_of_card_le sdiff_subset (by omega)
                  exact ⟨hu_high, hu_exact, hw1,
                    (Finset.sdiff_eq_self_iff_disjoint.mp hEq_sdiff).symm⟩
              obtain ⟨e_first, he_first⟩ := Finset.card_pos.mp (by omega : 0 < B_τ.card)
              have ha_exists : ∃ a ∈ highVerts, ∀ e ∈ B_τ, a ∈ e := by
                induction e_first using Sym2.ind with
                | _ u₀ w₀ =>
                  rcases hedge_star_prop he_first with ⟨huh, _, _, _⟩ | ⟨hwh, _, _, _⟩
                  · refine ⟨u₀, huh, fun e he ↦ ?_⟩
                    induction e using Sym2.ind with
                    | _ u w =>
                      rcases hedge_star_prop he with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
                      · have heq := Finset.card_le_one.mp hhigh_le1 u₀ huh u h1; subst heq; simp
                      · have heq := Finset.card_le_one.mp hhigh_le1 u₀ huh w h1; subst heq; simp
                  · refine ⟨w₀, hwh, fun e he ↦ ?_⟩
                    induction e using Sym2.ind with
                    | _ u w =>
                      rcases hedge_star_prop he with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
                      · have heq := Finset.card_le_one.mp hhigh_le1 w₀ hwh u h1; subst heq; simp
                      · have heq := Finset.card_le_one.mp hhigh_le1 w₀ hwh w h1; subst heq; simp
              obtain ⟨a, ha_high, hall_a⟩ := ha_exists
              have haX_τ : a ∈ X_τ := (mem_filter.mp ha_high).1
              let blueNbrs : Finset V := (X_τ.erase a).filter (fun b ↦ s(a, b) ∈ B_τ)
              have hblueNbrs_card : B_τ.card ≤ blueNbrs.card := by
                have hsub_img : B_τ ⊆ blueNbrs.image (fun b ↦ s(a, b)) := by
                  intro e he
                  have hain := hall_a e he
                  induction e using Sym2.ind with
                  | _ u w =>
                    have hin := mem_intraEdges_iff.mp (mem_inter.mp he).2
                    rcases Sym2.mem_iff.mp hain with rfl | rfl
                    · exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨hin.1.symm, hin.2.2⟩, he⟩, rfl⟩
                    · exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_erase.mpr ⟨hin.1, hin.2.1⟩,
                        by simpa [Sym2.eq_swap] using he⟩, Sym2.eq_swap⟩
                exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
              obtain ⟨B₃, hB₃_sub, hB₃_card⟩ :=
                Finset.exists_subset_card_eq (show 3 ≤ blueNbrs.card by omega)
              obtain ⟨b₁, b₂, b₃, hb₁₂, hb₁₃, hb₂₃, rfl⟩ := Finset.card_eq_three.mp hB₃_card
              have hb₁_f := mem_filter.mp (@hB₃_sub b₁ (by simp))
              have hb₂_f := mem_filter.mp (@hB₃_sub b₂ (by simp))
              have hb₃_f := mem_filter.mp (@hB₃_sub b₃ (by simp))
              have hb₁_er := mem_erase.mp hb₁_f.1
              have hb₂_er := mem_erase.mp hb₂_f.1
              have hb₃_er := mem_erase.mp hb₃_f.1
              have hb₁_prop : (NR a).card = X_σ.card - 3 ∧ (NR b₁).card = 1 ∧
                  Disjoint (NR a) (NR b₁) := by
                rcases hedge_star_prop hb₁_f.2 with ⟨_, h1, h2, h3⟩ | ⟨hbh, _, _, _⟩
                · exact ⟨h1, h2, h3⟩
                · exact False.elim (hb₁_er.1 (Finset.card_le_one.mp hhigh_le1 b₁ hbh a ha_high))
              obtain ⟨c, hNR_b₁_eq⟩ := Finset.card_eq_one.mp hb₁_prop.2.1
              have hc_in_NRb₁ : c ∈ NR b₁ := hNR_b₁_eq ▸ by simp
              have hc_not_NRa : c ∉ NR a := Finset.disjoint_right.mp hb₁_prop.2.2 hc_in_NRb₁
              have hc_in_Xσ : c ∈ X_σ \ used_σ := (mem_filter.mp hc_in_NRb₁).1
              have hac_notM : s(a, c) ∉ M := by
                let rest := (X_σ \ used_σ) \ (NR a ∪ NR b₁)
                have hrest_sub : rest ⊆
                    (X_σ \ used_σ).filter (fun v ↦ s(a, v) ∈ M) ∪
                    (X_σ \ used_σ).filter (fun v ↦ s(b₁, v) ∈ M) := by
                  intro v hv
                  have hvs := mem_sdiff.mp hv
                  by_cases hMa : s(a, v) ∈ M
                  · exact mem_union_left _ (mem_filter.mpr ⟨hvs.1, hMa⟩)
                  · by_cases hMb : s(b₁, v) ∈ M
                    · exact mem_union_right _ (mem_filter.mpr ⟨hvs.1, hMb⟩)
                    · exfalso
                      have hnot_ab₁ : ¬ ∃ T ∈ P_B, s(a, b₁) ∈ triangleEdges T := by
                        rintro ⟨T, hTP, _⟩; simp [hPB_empty] at hTP
                      rcases hno_common_στ hb₁_f.2 hnot_ab₁ v hvs.1 hMa hMb with ha' | hb'
                      · exact hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, ha', hMa⟩))
                      · exact hvs.2 (mem_union_right _ (mem_filter.mpr ⟨hvs.1, hb', hMb⟩))
                have hrest_card : rest.card = 2 := by
                  have hadd := Finset.card_sdiff_add_card_eq_card
                    (union_subset (filter_subset _ _) (filter_subset _ _) :
                      NR a ∪ NR b₁ ⊆ X_σ \ used_σ)
                  rw [card_union_of_disjoint hb₁_prop.2.2, hb₁_prop.1, hb₁_prop.2.1] at hadd
                  have hu0 := Finset.card_sdiff_add_card_eq_card hused_σ_sub
                  change rest.card + (X_σ.card - 3 + 1) = (X_σ \ used_σ).card at hadd
                  omega
                intro hacM
                have hrest_not_c : c ∉ rest := fun hr ↦
                  (mem_sdiff.mp hr).2 (mem_union_right _ hc_in_NRb₁)
                have hsub_ins : insert c rest ⊆
                    (X_σ \ used_σ).filter (fun v ↦ s(a, v) ∈ M) ∪
                    (X_σ \ used_σ).filter (fun v ↦ s(b₁, v) ∈ M) :=
                  insert_subset_iff.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hc_in_Xσ, hacM⟩), hrest_sub⟩
                have hc_ins := Finset.card_le_card hsub_ins
                rw [card_insert_of_notMem hrest_not_c, hrest_card] at hc_ins
                have hle2 := (Finset.card_union_le _ _).trans
                  (Nat.add_le_add (hM_deg a (X_σ \ used_σ)) (hM_deg b₁ (X_σ \ used_σ)))
                omega
              have hac_not_red : ¬ H.Adj a c := fun hred ↦
                hc_not_NRa (mem_filter.mpr ⟨hc_in_Xσ, hred, hac_notM⟩)
              have hex_bstar : ∃ b_star : V, (b_star = b₂ ∨ b_star = b₃) ∧ s(b_star, c) ∉ M := by
                by_cases hm2c : s(b₂, c) ∈ M
                · refine ⟨b₃, Or.inr rfl, fun hm3c ↦ ?_⟩
                  have hne_e : s(c, b₂) ≠ s(c, b₃) := by
                    rw [ne_eq, Sym2.eq_iff]
                    rintro (⟨_, h⟩ | ⟨rfl, rfl⟩) <;> exact hb₂₃ (by first | exact h | rfl)
                  exact hM.2 s(c, b₂) (by simpa [Sym2.eq_swap] using hm2c)
                    s(c, b₃) (by simpa [Sym2.eq_swap] using hm3c) hne_e c ⟨by simp, by simp⟩
                · exact ⟨b₂, Or.inl rfl, hm2c⟩
              obtain ⟨b_star, hb_or, hbc_notM⟩ := hex_bstar
              have hb_star_in : b_star ≠ a ∧ b_star ∈ X_τ ∧ s(a, b_star) ∈ B_τ := by
                rcases hb_or with rfl | rfl
                · exact ⟨hb₂_er.1, hb₂_er.2, hb₂_f.2⟩
                · exact ⟨hb₃_er.1, hb₃_er.2, hb₃_f.2⟩
              have hb₁_ne_bstar : b₁ ≠ b_star := by rcases hb_or with rfl | rfl <;> assumption
              have hbstar_c_red : H.Adj b_star c := by
                have hnot_abstar : ¬ ∃ T ∈ P_B, s(a, b_star) ∈ triangleEdges T := by
                  rintro ⟨T, hTP, _⟩; simp [hPB_empty] at hTP
                rcases hno_common_στ hb_star_in.2.2 hnot_abstar c hc_in_Xσ hac_notM hbc_notM with h1 | h2
                · exact False.elim (hac_not_red h1)
                · exact h2
              have hb₁_bstar_red : H.Adj b₁ b_star := by
                by_contra hnot_red
                have hblue_b : s(b₁, b_star) ∈ B_τ :=
                  mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H b₁ b_star).mpr
                      ⟨hb₁_ne_bstar, hnot_red⟩),
                    mem_intraEdges_iff.mpr ⟨hb₁_ne_bstar, hb₁_er.2, hb_star_in.2.1⟩⟩
                rcases Sym2.mem_iff.mp (hall_a s(b₁, b_star) hblue_b) with h1 | h2
                · exact hb₁_er.1 h1.symm
                · exact hb_star_in.1 h2.symm
              have hNRa_sub : NR a ⊆ X_σ \ used_σ := filter_subset _ _
              obtain ⟨r_a, num_a, hr_a, hsupp_a, hload_a, _, hwt_a, _⟩ :=
                exists_clique_star_rational_packing H
                  (fun h ↦ Finset.disjoint_left.mp hdisj_στ haX_τ (mem_sdiff.mp (hNRa_sub h)).1)
                  (fun u hu v hv ↦ hX_σ_clean_clique u (hNRa_sub hu) v (hNRa_sub hv))
                  (fun u hu ↦ (mem_filter.mp hu).2.1)
              let T_ex : Finset V := {b₁, b_star, c}
              have hTex_cl : H.IsNClique 3 T_ex :=
                is3Clique_iff.mpr ⟨b₁, b_star, c, hb₁_bstar_red,
                  (mem_filter.mp hc_in_NRb₁).2.1, hbstar_c_red, rfl⟩
              have hTex_cross : IsCrossTriangle X₁ X₂ T_ex := by
                have hcσ : c ∈ X_σ := (mem_sdiff.mp hc_in_Xσ).1
                rcases hpair_στ with ⟨hτ1, hσ2⟩ | ⟨hτ2, hσ1⟩
                · rw [← hτ1, ← hσ2]
                  exact ⟨⟨b₁, mem_inter.mpr ⟨by simp [T_ex], hb₁_er.2⟩⟩,
                    ⟨c, mem_inter.mpr ⟨by simp [T_ex], hcσ⟩⟩⟩
                · rw [← hσ1, ← hτ2]
                  exact ⟨⟨c, mem_inter.mpr ⟨by simp [T_ex], hcσ⟩⟩,
                    ⟨b₁, mem_inter.mpr ⟨by simp [T_ex], hb₁_er.2⟩⟩⟩
              have hTex_disj_verts : Disjoint T_ex (insert a (NR a)) := by
                rw [Finset.disjoint_left]
                intro z hzT hzA
                simp only [T_ex, mem_insert, mem_singleton] at hzT hzA
                rcases hzT with rfl | rfl | rfl <;> rcases hzA with hza | hzNR
                · exact hb₁_er.1 hza
                · exact Finset.disjoint_left.mp hdisj_στ hb₁_er.2 (mem_sdiff.mp (hNRa_sub hzNR)).1
                · exact hb_star_in.1 hza
                · exact Finset.disjoint_left.mp hdisj_στ hb_star_in.2.1 (mem_sdiff.mp (hNRa_sub hzNR)).1
                · exact Finset.disjoint_right.mp hdisj_στ (mem_sdiff.mp hc_in_Xσ).1 (hza ▸ haX_τ)
                · exact hc_not_NRa hzNR
              let num_fin : Finset V → ℕ := fun T ↦ num_a T + (if T = T_ex then r_a else 0)
              have hnum_a_σ2 : ∀ T, num_a T ≠ 0 →
                  H.IsNClique 3 T ∧ IsCrossTriangle X₁ X₂ T ∧ (T ∩ X_σ).card = 2 := by
                intro T hne
                obtain ⟨u, hu, v, hv, huv, rfl, hcl⟩ := hsupp_a T hne
                exact ⟨hcl, (hcross_of_star haX_τ hNRa_sub hu hv huv).1,
                  (hcross_of_star haX_τ hNRa_sub hu hv huv).2⟩
              refine ⟨r_a, num_fin, hr_a, ?_, ?_, ?_, ?_⟩
              · intro T hne
                by_cases hT : T = T_ex
                · subst hT; exact ⟨hTex_cl, hTex_cross⟩
                · have hna : num_a T ≠ 0 := by simpa [num_fin, hT] using hne
                  exact ⟨(hnum_a_σ2 T hna).1, (hnum_a_σ2 T hna).2.1⟩
              · intro e
                dsimp only [num_fin]
                rw [Finset.sum_add_distrib]
                by_cases he_ex : e ∈ triangleEdges T_ex
                · have h0 : (∑ T : Finset V with e ∈ triangleEdges T, num_a T) = 0 := by
                    refine Finset.sum_eq_zero fun T hTf ↦ ?_
                    by_contra hne
                    obtain ⟨u, hu, v, hv, _, rfl, _⟩ := hsupp_a T hne
                    induction e using Sym2.ind with
                    | _ x y =>
                      have hte_ex := mem_triangleEdges_iff.mp he_ex
                      have hte := mem_triangleEdges_iff.mp (mem_filter.mp hTf).2
                      have hxin : x ∈ insert a (NR a) := by
                        have h := hte.2.1; simp only [mem_insert, mem_singleton] at h
                        rcases h with rfl | rfl | rfl
                        · exact mem_insert_self _ _
                        · exact mem_insert_of_mem hu
                        · exact mem_insert_of_mem hv
                      exact Finset.disjoint_left.mp hTex_disj_verts hte_ex.2.1 hxin
                  have h1 : (∑ T : Finset V with e ∈ triangleEdges T,
                      (if T = T_ex then r_a else 0)) ≤ r_a := by
                    calc
                      (∑ T : Finset V with e ∈ triangleEdges T,
                          (if T = T_ex then r_a else 0))
                        ≤ ∑ T : Finset V, (if T = T_ex then r_a else 0) :=
                          Finset.sum_le_sum_of_subset (subset_univ _)
                      _ = r_a := by simp
                  omega
                · have h0 : (∑ T : Finset V with e ∈ triangleEdges T,
                      (if T = T_ex then r_a else 0)) = 0 := by
                    refine Finset.sum_eq_zero fun T hTf ↦ ?_
                    have hne : T ≠ T_ex := fun h ↦ he_ex (h ▸ (mem_filter.mp hTf).2)
                    simp [hne]
                  rw [h0, add_zero]; exact hload_a e
              · rcases hS₂_guard num_a (fun T h ↦ (hnum_a_σ2 T h).2.2) with h0 | hne1
                · left
                  dsimp only [num_fin]
                  rw [Finset.sum_add_distrib, h0, zero_add]
                  calc
                    (∑ T : Finset V with (T ∩ X₁).card ≠ 2, (if T = T_ex then r_a else 0))
                      ≤ ∑ T : Finset V, (if T = T_ex then r_a else 0) :=
                        Finset.sum_le_sum_of_subset (subset_univ _)
                    _ = r_a := by simp
                · exact Or.inr hne1
              · dsimp only [num_fin]
                simp_rw [Nat.cast_add]
                rw [Finset.sum_add_distrib]
                have hex_sum : (∑ T : Finset V, ((if T = T_ex then r_a else 0 : ℕ) : ℝ)) =
                    (r_a : ℝ) := by
                  have hite : ∀ T : Finset V,
                      ((if T = T_ex then r_a else 0 : ℕ) : ℝ) =
                        if T = T_ex then (r_a : ℝ) else 0 := by intro T; split_ifs <;> simp
                  simp_rw [hite]; simp
                rw [hex_sum]
                have hne1 : (NR a).card ≠ 1 := by omega
                simp only [hne1, ↓reduceIte, sub_zero] at hwt_a
                have hge_a : (X₂.card : ℝ) - 3 ≤ ((NR a).card : ℝ) := by
                  have hnat : X₂.card ≤ (NR a).card + 3 := by omega
                  have hc := Nat.cast_le (α := ℝ).mpr hnat
                  push_cast at hc; linarith only [hc]
                have hm0R : (m : ℝ) = 0 := by exact_mod_cast hm0
                change (r_a : ℝ) * ((X₂.card : ℝ) - 3 * (m : ℝ) - 2 - (if k ≤ 2 then 1 else 0)) ≤ _
                simp only [hk2, ↓reduceIte, hm0R]
                have hraR : (0 : ℝ) ≤ (r_a : ℝ) := Nat.cast_nonneg r_a
                nlinarith only [hwt_a, hge_a, hraR]

/-- **Proposition 4.2 of Gruslys–Letzter (`prop:cover-k-triangles`, `L482–L616`)**. -/
theorem prop_cover_k_triangles
    (h_n_four : NFourHyp) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 22 ≤ Fintype.card V)
    (hfpack : fpack H ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 4)
    (X : Finset V) (hk : (bipartiteCutDefect Hᶜ X : ℝ) ≤ (Fintype.card V : ℝ) / 8)
    (M : Finset (Sym2 V)) (hM : IsCrossMatching X (Finset.univ \ X) M) :
    ∃ P_B : Finset (Finset V),
      IsTrianglePacking Hᶜ P_B ∧
      (∀ T ∈ P_B, IsCrossTriangle X (Finset.univ \ X) T) ∧
      (∀ T ∈ P_B, ∀ e ∈ triangleEdges T, e ∉ M) ∧
      (∀ e ∈ graphEdgesIn Hᶜ X ∪ graphEdgesIn Hᶜ (Finset.univ \ X),
        ∃ T ∈ P_B, e ∈ triangleEdges T) ∧
      P_B.card = bipartiteCutDefect Hᶜ X := by
  classical
  suffices hmain : ∀ (X₁ : Finset V) (M₁ : Finset (Sym2 V)),
      (Finset.univ \ X₁).card ≤ X₁.card →
      (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ (Fintype.card V : ℝ) / 8 →
      IsCrossMatching X₁ (Finset.univ \ X₁) M₁ →
      ∃ P_B : Finset (Finset V),
        IsTrianglePacking Hᶜ P_B ∧
        (∀ T ∈ P_B, IsCrossTriangle X₁ (Finset.univ \ X₁) T) ∧
        (∀ T ∈ P_B, ∀ e ∈ triangleEdges T, e ∉ M₁) ∧
        (∀ e ∈ graphEdgesIn Hᶜ X₁ ∪ graphEdgesIn Hᶜ (Finset.univ \ X₁),
          ∃ T ∈ P_B, e ∈ triangleEdges T) ∧
        P_B.card = bipartiteCutDefect Hᶜ X₁ by
    by_cases hle : (Finset.univ \ X).card ≤ X.card
    · exact hmain X M hle hk hM
    · let X' := Finset.univ \ X
      have hcompl : Finset.univ \ X' = X := by ext v; simp [X']
      have hle' : (Finset.univ \ X').card ≤ X'.card := by rw [hcompl]; dsimp only [X']; omega
      have hk' : (bipartiteCutDefect Hᶜ X' : ℝ) ≤ (Fintype.card V : ℝ) / 8 := by
        rwa [bipartiteCutDefect_compl_set]
      have hcross_symm : crossEdges X (Finset.univ \ X) = crossEdges X' (Finset.univ \ X') := by
        rw [hcompl]; exact crossEdges_comm X X'
      obtain ⟨P_B, hpack, hcross, havoid, hcov, hcard⟩ :=
        hmain X' M hle' hk' ⟨hcross_symm ▸ hM.1, hM.2⟩
      refine ⟨P_B, hpack, fun T hT ↦ ?_, havoid, ?_, ?_⟩
      · have hc := hcross T hT; rw [hcompl] at hc; exact ⟨hc.2, hc.1⟩
      · rw [hcompl, union_comm] at hcov; exact hcov
      · rw [bipartiteCutDefect_compl_set] at hcard; exact hcard
  clear hk hM X M
  intro X₁ M hX₂_le_X₁ hk hM
  let X₂ := Finset.univ \ X₁
  let B₁_edges := graphEdgesIn Hᶜ X₁
  let B₂_edges := graphEdgesIn Hᶜ X₂
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have huniv_X : X₁ ∪ X₂ = Finset.univ := by ext v; simp [X₂]
  have hsum_X : X₁.card + X₂.card = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ] at h; change X₂.card + X₁.card = _ at h; omega
  obtain ⟨_, _, _, _, h7_X₂⟩ := prop_min_four_applicable h_n_four H (by omega) hfpack X₁ hk
  let isValidBluePacking (P : Finset (Finset V)) : Prop :=
    IsTrianglePacking Hᶜ P ∧
    (∀ T ∈ P, IsCrossTriangle X₁ X₂ T) ∧
    (∀ T ∈ P, ∀ e ∈ triangleEdges T, e ∉ M)
  let validSet : Finset (Finset (Finset V)) := Finset.univ.filter (fun P ↦ isValidBluePacking P)
  obtain ⟨P_B, hPB_mem, hPB_max⟩ := validSet.exists_max_image Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, ⟨by simp, by simp [IsEdgeDisjointFamily]⟩, by simp, by simp⟩⟩
  have hPB_valid : isValidBluePacking P_B := (mem_filter.mp hPB_mem).2
  let P_B1 := P_B.filter (fun T ↦ (T ∩ X₁).card = 2)
  let P_B2 := P_B.filter (fun T ↦ (T ∩ X₁).card ≠ 2)
  let m₁ := P_B1.card
  let m₂ := P_B2.card
  have hm_eq : m₁ + m₂ = P_B.card := by
    have hd : Disjoint P_B1 P_B2 := by
      rw [Finset.disjoint_left]; intro T h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hd]
    congr 1; ext T; simp only [P_B1, P_B2, mem_union, mem_filter]; tauto
  have hPB_intra : ∀ T ∈ P_B,
      ∃! e : Sym2 V, e ∈ triangleEdges T ∧ e ∈ B₁_edges ∪ B₂_edges := by
    intro T hT
    have hcl := hPB_valid.1.1 T hT
    have hblue_of_mem : ∀ e ∈ triangleEdges T, e ∈ Hᶜ.edgeFinset := by
      intro e he; induction e using Sym2.ind with
      | _ u v =>
        have hte := mem_triangleEdges_iff.mp he
        exact mem_edgeFinset.mpr (hcl.isClique hte.2.1 hte.2.2 hte.1)
    rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hT) with
      ⟨_, _, ⟨e₀, ⟨he₀T, he₀I⟩, huniq⟩, _⟩ | ⟨_, _, ⟨e₀, ⟨he₀T, he₀I⟩, huniq⟩, _⟩
    · refine ⟨e₀, ⟨he₀T, ?_⟩, fun e ⟨heT, heB⟩ ↦ huniq e ⟨heT, ?_⟩⟩
      · exact he₀I.elim (fun h ↦ mem_union_left _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
          (fun h ↦ mem_union_right _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
      · exact (mem_union.mp heB).elim (fun h ↦ Or.inl (mem_inter.mp h).2)
          (fun h ↦ Or.inr (mem_inter.mp h).2)
    · refine ⟨e₀, ⟨he₀T, ?_⟩, fun e ⟨heT, heB⟩ ↦ huniq e ⟨heT, ?_⟩⟩
      · exact he₀I.elim (fun h ↦ mem_union_left _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
          (fun h ↦ mem_union_right _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
      · exact (mem_union.mp heB).elim (fun h ↦ Or.inl (mem_inter.mp h).2)
          (fun h ↦ Or.inr (mem_inter.mp h).2)
  let covB₁ := B₁_edges.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  let covB₂ := B₂_edges.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  have hcovB₁_card : covB₁.card = m₁ := by
    symm
    refine Finset.card_bij (fun T hT ↦ (hPB_intra T (mem_filter.mp hT).1).choose) ?_ ?_ ?_
    · intro T hT
      have hf := mem_filter.mp hT
      have hspec := (hPB_intra T hf.1).choose_spec.1
      have hcl := hPB_valid.1.1 T hf.1
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hf.1) with
        ⟨_, _, _, hn2⟩ | ⟨hc1, _, _, _⟩
      · have hin1 : (hPB_intra T hf.1).choose ∈ B₁_edges :=
          (mem_union.mp hspec.2).resolve_right fun h2 ↦ hn2 _ hspec.1 (mem_inter.mp h2).2
        exact mem_filter.mpr ⟨hin1, T, hf.1, hspec.1⟩
      · omega
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hs₁ := (hPB_intra T₁ (mem_filter.mp hT₁).1).choose_spec.1.1
      have hs₂ := (hPB_intra T₂ (mem_filter.mp hT₂).1).choose_spec.1.1
      rw [hEq] at hs₁
      by_contra hne
      have hdisj_e := card_inter_le_one_iff_disjoint_triangleEdges.mp
        (hPB_valid.1.2 (mem_filter.mp hT₁).1 (mem_filter.mp hT₂).1 hne)
      exact Finset.disjoint_left.mp hdisj_e hs₁ hs₂
    · intro e he
      have hf := mem_filter.mp he
      obtain ⟨T, hTP, heT⟩ := hf.2
      have hcl := hPB_valid.1.1 T hTP
      have hc2 : (T ∩ X₁).card = 2 := by
        rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hTP) with
          ⟨hc, _, _, _⟩ | ⟨_, _, _, hn1⟩
        · exact hc
        · exact False.elim (hn1 e heT (mem_inter.mp hf.1).2)
      exact ⟨T, mem_filter.mpr ⟨hTP, hc2⟩,
        ((hPB_intra T hTP).choose_spec.2 e ⟨heT, mem_union_left _ hf.1⟩).symm⟩
  have hcovB₂_card : covB₂.card = m₂ := by
    symm
    refine Finset.card_bij (fun T hT ↦ (hPB_intra T (mem_filter.mp hT).1).choose) ?_ ?_ ?_
    · intro T hT
      have hf := mem_filter.mp hT
      have hspec := (hPB_intra T hf.1).choose_spec.1
      have hcl := hPB_valid.1.1 T hf.1
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hf.1) with
        ⟨hc2, _, _, _⟩ | ⟨_, _, _, hn1⟩
      · exact False.elim (hf.2 hc2)
      · have hin2 : (hPB_intra T hf.1).choose ∈ B₂_edges :=
          (mem_union.mp hspec.2).resolve_left fun h1 ↦ hn1 _ hspec.1 (mem_inter.mp h1).2
        exact mem_filter.mpr ⟨hin2, T, hf.1, hspec.1⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hs₁ := (hPB_intra T₁ (mem_filter.mp hT₁).1).choose_spec.1.1
      have hs₂ := (hPB_intra T₂ (mem_filter.mp hT₂).1).choose_spec.1.1
      rw [hEq] at hs₁
      by_contra hne
      have hdisj_e := card_inter_le_one_iff_disjoint_triangleEdges.mp
        (hPB_valid.1.2 (mem_filter.mp hT₁).1 (mem_filter.mp hT₂).1 hne)
      exact Finset.disjoint_left.mp hdisj_e hs₁ hs₂
    · intro e he
      have hf := mem_filter.mp he
      obtain ⟨T, hTP, heT⟩ := hf.2
      have hcl := hPB_valid.1.1 T hTP
      have hnc2 : (T ∩ X₁).card ≠ 2 := by
        rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hTP) with
          ⟨_, _, _, hn2⟩ | ⟨hc1, _, _, _⟩
        · exact False.elim (hn2 e heT (mem_inter.mp hf.1).2)
        · omega
      exact ⟨T, mem_filter.mpr ⟨hTP, hnc2⟩,
        ((hPB_intra T hTP).choose_spec.2 e ⟨heT, mem_union_right _ hf.1⟩).symm⟩
  have hm₁_le : m₁ ≤ B₁_edges.card := hcovB₁_card ▸ Finset.card_filter_le _ _
  have hm₂_le : m₂ ≤ B₂_edges.card := hcovB₂_card ▸ Finset.card_filter_le _ _
  have hk_sum : B₁_edges.card + B₂_edges.card = bipartiteCutDefect Hᶜ X₁ :=
    (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  by_cases hmk : P_B.card = bipartiteCutDefect Hᶜ X₁
  · have hEq₁ : covB₁ = B₁_edges := Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hEq₂ : covB₂ = B₂_edges := Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    refine ⟨P_B, hPB_valid.1, hPB_valid.2.1, hPB_valid.2.2, ?_, hmk⟩
    intro e he
    change e ∈ B₁_edges ∪ B₂_edges at he
    rcases mem_union.mp he with he1 | he2
    · rw [← hEq₁] at he1; exact (mem_filter.mp he1).2
    · rw [← hEq₂] at he2; exact (mem_filter.mp he2).2
  -- Contradiction when `P_B.card < bipartiteCutDefect Hᶜ X₁`!
  exfalso
  have hno_common_gen : ∀ {S₁' S₂' : Finset V},
      ((S₁' = X₁ ∧ S₂' = X₂) ∨ (S₁' = X₂ ∧ S₂' = X₁)) →
      ∀ {a b : V}, s(a, b) ∈ graphEdgesIn Hᶜ S₁' →
      (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      ∀ v ∈ S₂' \ S₂'.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T),
        s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v := by
    intro S₁' S₂' hpair a b hab_blue hnot_cov v hv hMa hMb
    by_contra! hboth_blue
    have hvs := mem_sdiff.mp hv
    have hdisj' : Disjoint S₁' S₂' := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj_X; exact hdisj_X.symm
    have hab_intra := mem_intraEdges_iff.mp (mem_inter.mp hab_blue).2
    have hab_adj : Hᶜ.Adj a b := mem_edgeFinset.mp (mem_inter.mp hab_blue).1
    have hva : v ≠ a := fun h ↦ Finset.disjoint_right.mp hdisj' hvs.1 (h ▸ hab_intra.2.1)
    have hvb : v ≠ b := fun h ↦ Finset.disjoint_right.mp hdisj' hvs.1 (h ▸ hab_intra.2.2)
    let T₀ : Finset V := {a, b, v}
    have hT₀_cl : Hᶜ.IsNClique 3 T₀ := is3Clique_iff.mpr ⟨a, b, v, hab_adj,
      (compl_adj H a v).mpr ⟨hva.symm, hboth_blue.1⟩,
      (compl_adj H b v).mpr ⟨hvb.symm, hboth_blue.2⟩, rfl⟩
    have hT₀_notMem : T₀ ∉ P_B := fun hmem ↦
      hnot_cov ⟨T₀, hmem, mem_triangleEdges_iff.mpr ⟨hab_intra.1, by simp [T₀], by simp [T₀]⟩⟩
    have hT₀_cross : IsCrossTriangle X₁ X₂ T₀ := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨a, mem_inter.mpr ⟨by simp [T₀], hab_intra.2.1⟩⟩,
          ⟨v, mem_inter.mpr ⟨by simp [T₀], hvs.1⟩⟩⟩
      · exact ⟨⟨v, mem_inter.mpr ⟨by simp [T₀], hvs.1⟩⟩,
          ⟨a, mem_inter.mpr ⟨by simp [T₀], hab_intra.2.1⟩⟩⟩
    have hT₀_edges : triangleEdges T₀ = {s(a, b), s(a, v), s(b, v)} :=
      triangleEdges_triple hab_intra.1 hva.symm hvb.symm
    have hT₀_avoid : ∀ e ∈ triangleEdges T₀, e ∉ M := by
      rw [hT₀_edges]; intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · intro hm
        have hcr := (mem_crossEdges_iff hdisj_X).mp (hM.1 hm)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcr.elim (fun h ↦ Finset.disjoint_left.mp hdisj_X hab_intra.2.2 h.2)
            (fun h ↦ Finset.disjoint_left.mp hdisj_X hab_intra.2.1 h.1)
        · exact hcr.elim (fun h ↦ Finset.disjoint_right.mp hdisj_X hab_intra.2.1 h.1)
            (fun h ↦ Finset.disjoint_right.mp hdisj_X hab_intra.2.2 h.2)
      · exact hMa
      · exact hMb
    have hT₀_disj : ∀ T ∈ P_B, Disjoint (triangleEdges T₀) (triangleEdges T) := by
      intro T hT; rw [hT₀_edges, Finset.disjoint_left]; intro e he heT
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hnot_cov ⟨T, hT, heT⟩
      · exact hvs.2 (mem_filter.mpr ⟨hvs.1, T, hT, (mem_triangleEdges_iff.mp heT).2.2⟩)
      · exact hvs.2 (mem_filter.mpr ⟨hvs.1, T, hT, (mem_triangleEdges_iff.mp heT).2.2⟩)
    have hvalid_ins : insert T₀ P_B ∈ validSet := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro T hT; rcases mem_insert.mp hT with rfl | hTP; exact hT₀_cl; exact hPB_valid.1.1 T hTP
      · intro T₁ h₁ T₂ h₂ hne
        rw [card_inter_le_one_iff_disjoint_triangleEdges]
        rcases mem_insert.mp h₁ with rfl | h1P <;> rcases mem_insert.mp h₂ with rfl | h2P
        · exact False.elim (hne rfl)
        · exact hT₀_disj T₂ h2P
        · exact (hT₀_disj T₁ h1P).symm
        · exact card_inter_le_one_iff_disjoint_triangleEdges.mp (hPB_valid.1.2 h1P h2P hne)
      · intro T hT; rcases mem_insert.mp hT with rfl | hTP; exact hT₀_cross; exact hPB_valid.2.1 T hTP
      · intro T hT; rcases mem_insert.mp hT with rfl | hTP; exact hT₀_avoid; exact hPB_valid.2.2 T hTP
    have hle_max := hPB_max (insert T₀ P_B) hvalid_ins
    rw [card_insert_of_notMem hT₀_notMem] at hle_max
    omega
  have hm_nu : (P_B.card : ℝ) ≤ nuStar Hᶜ := by
    rw [← fractionalWeight_indicatorPacking P_B]
    exact hPB_valid.1.isFractionalTrianglePacking.fractionalWeight_le_nuStar
  by_cases hboth : m₁ < B₁_edges.card ∧ m₂ < B₂_edges.card
  · obtain ⟨num, hsupp, hload, hwt⟩ := claim_both_sides_unsaturated H X₁ M hM P_B
      (fun T hT ↦ (hPB_valid.1.1 T hT).card_eq)
      (hno_common_gen (Or.inl ⟨rfl, rfl⟩)) (hno_common_gen (Or.inr ⟨rfl, rfl⟩))
      hm_eq hcovB₁_card hcovB₂_card hboth
    rcases rational_cross_packing_bound h_n_four H hn hfpack X₁ hX₂_le_X₁ hk hm_nu
        le_rfl num hsupp hload with hle_pack | ⟨_, _, hk1_0, _, _, _, _⟩
    · rw [Nat.cast_one, one_mul] at hle_pack
      have hnR : (22 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      have hmR : (0 : ℝ) ≤ (P_B.card : ℝ) := Nat.cast_nonneg _
      have hsq0 : 0 ≤ ((X₁.card : ℝ) - (X₂.card : ℝ)) ^ 2 := sq_nonneg _
      change 2 * (∑ T : Finset V, (num T : ℝ)) ≤
        (Fintype.card V : ℝ) / 4 - 3 * (P_B.card : ℝ) + (bipartiteCutDefect Hᶜ X₁ : ℝ) -
          (((X₁.card : ℝ) - (X₂.card : ℝ)) ^ 2) / 4 at hle_pack
      nlinarith only [hwt, hle_pack, hk, hnR, hmR, hsq0]
    · change B₁_edges.card = 0 at hk1_0
      omega
  · have hone : (m₁ = B₁_edges.card ∧ m₂ < B₂_edges.card) ∨
        (m₂ = B₂_edges.card ∧ m₁ < B₁_edges.card) := by omega
    obtain ⟨r_fin, num_fin, hr_fin, hsupp_fin, hload_fin, hguard_fin, hwt_fin⟩ :=
      claim_one_side_unsaturated H X₁ hX₂_le_X₁ h7_X₂ M hM P_B
        ⟨hPB_valid.1, hPB_valid.2.1⟩
        (hno_common_gen (Or.inl ⟨rfl, rfl⟩)) (hno_common_gen (Or.inr ⟨rfl, rfl⟩))
        hm_eq hcovB₁_card hcovB₂_card hone
    rcases rational_cross_packing_bound h_n_four H hn hfpack X₁ hX₂_le_X₁ hk hm_nu
        hr_fin num_fin hsupp_fin hload_fin with
      hle_pack | ⟨hcap2_lt, _, hk1_0, hk2_3, hm_0, _, hX2_11⟩
    · have hr_pos : (0 : ℝ) < (r_fin : ℝ) := by exact_mod_cast hr_fin
      have hdiv := le_of_mul_le_mul_left (hwt_fin.trans hle_pack) hr_pos
      have hsumR : (X₁.card : ℝ) + (X₂.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hsum_X
      have hnR : (22 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      have hsq_half : 0 ≤ (((X₁.card : ℝ) - (X₂.card : ℝ)) / 2 - 1 / 2) ^ 2 := sq_nonneg _
      change (X₂.card : ℝ) - 3 * (P_B.card : ℝ) - 2 -
        (if bipartiteCutDefect Hᶜ X₁ ≤ 2 then 1 else 0) ≤
        (Fintype.card V : ℝ) / 4 - 3 * (P_B.card : ℝ) + (bipartiteCutDefect Hᶜ X₁ : ℝ) -
          (((X₁.card : ℝ) - (X₂.card : ℝ)) ^ 2) / 4 at hdiv
      by_cases hk2 : bipartiteCutDefect Hᶜ X₁ ≤ 2
      · simp only [hk2, ↓reduceIte] at hdiv
        have hkR : (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ 2 := by exact_mod_cast hk2
        nlinarith only [hdiv, hsumR, hnR, hkR, hsq_half]
      · simp only [hk2, ↓reduceIte] at hdiv
        nlinarith only [hdiv, hsumR, hnR, hk, hsq_half]
    · rcases hguard_fin with hS₂_le_r | hm1_ne
      · rw [hX2_11, hk2_3] at hcap2_lt
        omega
      · rw [hm_0] at hm_eq
        exact hm1_ne ((show m₁ = 0 by omega).trans hk1_0.symm)

end PropCoverKTriangles

/-! ### 6. Main Almost-Bipartite Theorems (`prop_almost_bip_extremal_bound_of_n_four` &
`lem_almost_bip_step_of_n_four`, `arXiv:2008.05311` §4 L620–L709 & §6 L725–L734) -/

section AlmostBipMainTheorems

private lemma pred_sq_div_four_le_add_choose_two {a b n : ℕ} (hab : a + b = n) (hn : 1 ≤ n) :
    (((n - 1) ^ 2 / 4 : ℕ) : ℝ) ≤ (a.choose 2 : ℝ) + (b.choose 2 : ℝ) := by
  have hch := add_choose_two_eq_sq_diff hab
  have hsq0 : (0 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := sq_nonneg _
  have hreal : (((n - 1) ^ 2 : ℕ) : ℝ) ≤ ((4 * (a.choose 2 + b.choose 2) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_sub hn]
    push_cast
    linarith only [hch, hsq0]
  have hnat : (n - 1) ^ 2 ≤ 4 * (a.choose 2 + b.choose 2) + 1 := Nat.cast_le.mp hreal
  have hdiv : (n - 1) ^ 2 / 4 ≤ a.choose 2 + b.choose 2 := by
    let x := n - 1
    change x ^ 2 ≤ 4 * (a.choose 2 + b.choose 2) + 1 at hnat
    change x ^ 2 / 4 ≤ a.choose 2 + b.choose 2
    let q := x / 2
    have hmod : x = 2 * q ∨ x = 2 * q + 1 := by omega
    rcases hmod with hx | hx
    · have hx2 : x ^ 2 = 4 * (q * q) := by rw [hx]; ring
      rw [hx2] at hnat ⊢; omega
    · have hx2 : x ^ 2 = 4 * (q * q + q) + 1 := by rw [hx]; ring
      rw [hx2] at hnat ⊢; omega
  have hc := Nat.cast_le (α := ℝ).mpr hdiv
  rwa [Nat.cast_add] at hc

/-- **Section 6 Almost-Bipartite Extremal Lower Bound (`arXiv:2008.05311` L725–L734, `0` `sorry`s)**:
If $n \ge 22$, $\operatorname{pack}(G) \le n(n - 1)/4$, and $Gᶜ$ is $(n / 8)$-close to bipartite,
then $\operatorname{pack}(G) \ge \lfloor (n - 1)^2 / 4 \rfloor$. -/
theorem prop_almost_bip_extremal_bound_of_n_four
    (h_n_four : NFourHyp) {n : ℕ} (hn : 22 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfpack : fpack G ≤ (n : ℝ) * ((n : ℝ) - 1) / 4)
    (hbip : IsCloseToBipartite Gᶜ ((n : ℝ) / 8)) :
    (((n - 1) ^ 2 / 4 : ℕ) : ℝ) ≤ fpack G := by
  classical
  obtain ⟨X₁, hk⟩ := hbip
  let X₂ := Finset.univ \ X₁
  let k := bipartiteCutDefect Gᶜ X₁
  have hcardV : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hdisj : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ, hcardV] at h
    change X₂.card + X₁.card = n at h; omega
  have hk_sum : (graphEdgesIn Gᶜ X₁).card + (graphEdgesIn Gᶜ X₂).card = k :=
    (bipartiteCutDefect_eq_add_graphEdgesIn Gᶜ X₁).symm
  obtain ⟨_, hk4_1, hk4_2, h7_1, h7_2⟩ :=
    prop_min_four_applicable h_n_four G (by rw [hcardV]; omega)
      (by rwa [hcardV]) X₁ (by rwa [hcardV])
  change k + 4 ≤ X₁.card at hk4_1
  change k + 4 ≤ X₂.card at hk4_2
  change 7 ≤ X₂.card at h7_2
  obtain ⟨P_B, hPB_pack, _, _, _, hPB_card⟩ :=
    prop_cover_k_triangles h_n_four G (by rw [hcardV]; omega)
      (by rwa [hcardV]) X₁ (by rwa [hcardV]) ∅ ⟨empty_subset _, by simp⟩
  have hk_nu : (k : ℝ) ≤ nuStar Gᶜ := by
    change (bipartiteCutDefect Gᶜ X₁ : ℝ) ≤ nuStar Gᶜ
    rw [← hPB_card, ← fractionalWeight_indicatorPacking P_B]
    exact hPB_pack.isFractionalTrianglePacking.fractionalWeight_le_nuStar
  have hred_card₁ : X₁.card.choose 2 - (X₁.card - 4) ≤ (graphEdgesIn G X₁).card := by
    have htot := card_graphEdgesIn_add_compl G X₁; omega
  have hred_card₂ : X₂.card.choose 2 - (X₂.card - 4) ≤ (graphEdgesIn G X₂).card := by
    have htot := card_graphEdgesIn_add_compl G X₂; omega
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) - 2 * ε ≤ fpack G := by
    intro ε hε
    obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_le, hw₁_wt⟩ :=
      exists_blob_decomposition h_n_four G X₁ h7_1 (graphEdgesIn G X₁) (Subset.refl _) hred_card₁ hε
    obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_le, hw₂_wt⟩ :=
      exists_blob_decomposition h_n_four G X₂ h7_2 (graphEdgesIn G X₂) (Subset.refl _) hred_card₂ hε
    have hw_red : IsFractionalTrianglePacking G (fun T ↦ w₁ T + w₂ T) := by
      refine isFractionalTrianglePacking_add
        (fun T h ↦ (hw₁_supp T h).2) (fun T h ↦ (hw₂_supp T h).2) (fun e ↦ ?_)
      have hdisj_e : Disjoint (graphEdgesIn G X₁) (graphEdgesIn G X₂) :=
        Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges hdisj)
      by_cases he1 : e ∈ graphEdgesIn G X₁
      · rw [hw₂_zero e (Finset.disjoint_left.mp hdisj_e he1), add_zero]; exact hw₁_le e
      · rw [hw₁_zero e he1, zero_add]; exact hw₂_le e
    have hnu_red : fractionalWeight w₁ + fractionalWeight w₂ ≤ nuStar G := by
      rw [← fractionalWeight_add]; exact hw_red.fractionalWeight_le_nuStar
    have htot₁ : ((graphEdgesIn G X₁).card : ℝ) + ((graphEdgesIn Gᶜ X₁).card : ℝ) =
        (X₁.card.choose 2 : ℝ) := by exact_mod_cast card_graphEdgesIn_add_compl G X₁
    have htot₂ : ((graphEdgesIn G X₂).card : ℝ) + ((graphEdgesIn Gᶜ X₂).card : ℝ) =
        (X₂.card.choose 2 : ℝ) := by exact_mod_cast card_graphEdgesIn_add_compl G X₂
    have hk_cast : ((graphEdgesIn Gᶜ X₁).card : ℝ) + ((graphEdgesIn Gᶜ X₂).card : ℝ) = (k : ℝ) := by
      exact_mod_cast hk_sum
    unfold fpack
    linarith only [hw₁_wt, hw₂_wt, hnu_red, hk_nu, htot₁, htot₂, hk_cast]
  have hpack_ge : (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) ≤ fpack G := by
    by_contra! hgt
    let δ := ((X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) - fpack G) / 4
    have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
    dsimp only [δ] at hle; linarith only [hle, hgt]
  have hfloor := pred_sq_div_four_le_add_choose_two hsum_X (by omega)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith only [hfloor, hpack_ge, hk0]

private lemma union_trianglePacking_of_inter_le_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {Q₁ Q₂ : Finset (Finset V)} {Z₁ Z₂ : Finset V}
    (hq₁ : IsTrianglePacking G Q₁) (hq₂ : IsTrianglePacking G Q₂)
    (hz₁ : ∀ T ∈ Q₁, T ⊆ Z₁) (hz₂ : ∀ T ∈ Q₂, T ⊆ Z₂)
    (hint : (Z₁ ∩ Z₂).card ≤ 1) :
    IsTrianglePacking G (Q₁ ∪ Q₂) ∧ (Q₁ ∪ Q₂).card = Q₁.card + Q₂.card := by
  have hdQ : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    have hc3 : T.card = 3 := (hq₁.1 T h1).card_eq
    have hsub : T ⊆ Z₁ ∩ Z₂ := subset_inter (hz₁ T h1) (hz₂ T h2)
    have hle := (Finset.card_le_card hsub).trans hint
    omega
  refine ⟨⟨fun T hT ↦ (mem_union.mp hT).elim (hq₁.1 T) (hq₂.1 T), ?_⟩,
    card_union_of_disjoint hdQ⟩
  intro T₁ h₁ T₂ h₂ hne
  rcases mem_union.mp h₁ with h1a | h1b <;> rcases mem_union.mp h₂ with h2a | h2b
  · exact hq₁.2 h1a h2a hne
  · exact (Finset.card_le_card (inter_subset_inter (hz₁ T₁ h1a) (hz₂ T₂ h2b))).trans hint
  · rw [inter_comm]
    exact (Finset.card_le_card (inter_subset_inter (hz₁ T₂ h2a) (hz₂ T₁ h1b))).trans hint
  · exact hq₂.2 h1b h2b hne

private lemma card_graphEdgesIn_map_succAbove {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (u : Fin (n + 1)) (S : Finset (Fin n)) :
    (graphEdgesIn G (S.map u.succAboveEmb)).card =
      (graphEdgesIn (deleteVertex G u) S).card := by
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map u.succAboveEmb e) ?_ ?_ ?_
  · intro e he
    have hm := mem_inter.mp he
    induction e using Sym2.ind with
    | _ i j =>
      have hin := mem_intraEdges_iff.mp hm.2
      have hadj : G.Adj (u.succAbove i) (u.succAbove j) := mem_edgeFinset.mp hm.1
      exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨u.succAboveEmb.injective.ne hin.1,
          mem_map_of_mem _ hin.2.1, mem_map_of_mem _ hin.2.2⟩⟩
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective u.succAboveEmb.injective hEq
  · intro e he
    have hm := mem_inter.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hin := mem_intraEdges_iff.mp hm.2
      obtain ⟨i, hiS, rfl⟩ := mem_map.mp hin.2.1
      obtain ⟨j, hjS, rfl⟩ := mem_map.mp hin.2.2
      have hij : i ≠ j := fun h ↦ hin.1 (congrArg u.succAboveEmb h)
      have hadj : (deleteVertex G u).Adj i j := mem_edgeFinset.mp hm.1
      exact ⟨s(i, j), mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨hij, hiS, hjS⟩⟩, rfl⟩

private lemma card_graphEdgesIn_insert_map_succAbove {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (u : Fin (n + 1)) (S : Finset (Fin n)) :
    (graphEdgesIn G (insert u (S.map u.succAboveEmb))).card =
      (graphEdgesIn (deleteVertex G u) S).card +
        (S.filter (fun i ↦ G.Adj u (u.succAbove i))).card := by
  classical
  let E_all := graphEdgesIn G (insert u (S.map u.succAboveEmb))
  let E_no_u := graphEdgesIn G (S.map u.succAboveEmb)
  let E_u := E_all.filter (fun e ↦ u ∈ e)
  have hpart : E_all = E_no_u ∪ E_u := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [E_all, E_no_u, E_u, graphEdgesIn, mem_union, mem_filter, mem_inter,
        mem_intraEdges_iff, mem_insert, Sym2.mem_iff]
      constructor
      · rintro ⟨hedge, hxy, hx, hy⟩
        by_cases hu : u = x ∨ u = y
        · exact Or.inr ⟨⟨hedge, hxy, hx, hy⟩, hu⟩
        · simp only [not_or] at hu
          exact Or.inl ⟨hedge, hxy, hx.resolve_left (Ne.symm hu.1), hy.resolve_left (Ne.symm hu.2)⟩
      · rintro (⟨hedge, hxy, hx, hy⟩ | ⟨h, _⟩)
        · exact ⟨hedge, hxy, Or.inr hx, Or.inr hy⟩
        · exact h
  have hdisj : Disjoint E_no_u E_u := by
    rw [Finset.disjoint_left]
    intro e hno hu
    have hmem_u := (mem_filter.mp hu).2
    have hin := (mem_inter.mp hno).2
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := mem_intraEdges_iff.mp hin
      rcases Sym2.mem_iff.mp hmem_u with rfl | rfl
      · exact notMem_map_succAbove u S hxy.2.1
      · exact notMem_map_succAbove u S hxy.2.2
  have hEu_card : E_u.card = (S.filter (fun i ↦ G.Adj u (u.succAbove i))).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ s(u, u.succAbove i)) ?_ ?_ ?_
    · intro i hi
      have hf := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_edgeFinset.mpr hf.2,
        mem_intraEdges_iff.mpr ⟨(Fin.succAbove_ne u i).symm, mem_insert_self _ _,
          mem_insert_of_mem (mem_map_of_mem _ hf.1)⟩⟩, by simp⟩
    · intro i₁ _ i₂ _ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact u.succAboveEmb.injective h
      · exact False.elim ((Fin.succAbove_ne u i₂) h.symm)
    · intro e he
      have hf := mem_filter.mp he
      have hm := mem_inter.mp hf.1
      induction e using Sym2.ind with
      | _ x y =>
        have hin := mem_intraEdges_iff.mp hm.2
        have hadj := mem_edgeFinset.mp hm.1
        rcases Sym2.mem_iff.mp hf.2 with rfl | rfl
        · rcases mem_insert.mp hin.2.2 with rfl | hyS
          · exact False.elim (hin.1 rfl)
          · obtain ⟨i, hiS, rfl⟩ := mem_map.mp hyS
            exact ⟨i, mem_filter.mpr ⟨hiS, hadj⟩, rfl⟩
        · rcases mem_insert.mp hin.2.1 with rfl | hxS
          · exact False.elim (hin.1 rfl)
          · obtain ⟨i, hiS, rfl⟩ := mem_map.mp hxS
            exact ⟨i, mem_filter.mpr ⟨hiS, hadj.symm⟩, Sym2.eq_swap⟩
  change E_all.card = _
  rw [hpart, card_union_of_disjoint hdisj, hEu_card, card_graphEdgesIn_map_succAbove]

private lemma blue_lifting_nuStar_ge
    (h_n_four : NFourHyp) {n : ℕ} (hn : 22 ≤ n)
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (u : Fin (n + 1))
    (hH : fpack (deleteVertex G u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4)
    (X : Finset (Fin n))
    (hk : (bipartiteCutDefect (deleteVertex G u)ᶜ X : ℝ) ≤ (n : ℝ) / 8)
    (M₀ : Finset (Sym2 (Fin n)))
    (hM₀_cross : IsCrossMatching X (Finset.univ \ X) M₀)
    (hM₀_blue : ∀ e ∈ M₀, e ∈ (deleteVertex G u)ᶜ.edgeFinset)
    (hM₀_u : ∀ e ∈ M₀, ∀ i ∈ e, Gᶜ.Adj u (u.succAbove i)) :
    (((bipartiteCutDefect (deleteVertex G u)ᶜ X + M₀.card : ℕ)) : ℝ) ≤ nuStar Gᶜ := by
  classical
  let H := deleteVertex G u
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨P_B0, hPB0_pack, _, hPB0_avoid, _, hPB0_card⟩ :=
    prop_cover_k_triangles h_n_four H (by rw [hcard]; omega)
      (by rwa [hcard]) X (by rwa [hcard]) M₀ hM₀_cross
  let pushT (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map u.succAboveEmb
  let P_B : Finset (Finset (Fin (n + 1))) := P_B0.image pushT
  have hpush_inj : Set.InjOn pushT (P_B0 : Set (Finset (Fin n))) :=
    fun _ _ _ _ h ↦ Finset.map_injective u.succAboveEmb h
  have hPB_card : P_B.card = bipartiteCutDefect Hᶜ X :=
    (Finset.card_image_of_injOn hpush_inj).trans hPB0_card
  have hPB_pack : IsTrianglePacking Gᶜ P_B := by
    refine ⟨?_, ?_⟩
    · intro T hT
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
      have hcl := hPB0_pack.1 S hS
      rw [isNClique_iff]
      refine ⟨?_, by rw [card_map, hcl.card_eq]⟩
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      have hij : i ≠ j := fun h ↦ hxy (congrArg u.succAboveEmb h)
      have hadj : (deleteVertex Gᶜ u).Adj i j := by
        rw [deleteVertex_compl]; exact hcl.isClique hi hj hij
      exact hadj
    · intro T₁ h₁ T₂ h₂ hne
      obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp h₁
      obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp h₂
      have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg pushT h)
      have hEq : pushT S₁ ∩ pushT S₂ = (S₁ ∩ S₂).map u.succAboveEmb :=
        (Finset.map_inter S₁ S₂).symm
      rw [hEq, card_map]
      exact hPB0_pack.2 hS₁ hS₂ hSne
  let N_B : Finset (Fin (n + 1)) :=
    (Finset.univ.filter (fun i : Fin n ↦ Gᶜ.Adj u (u.succAbove i))).map u.succAboveEmb
  let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
    ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
  let M_lift : Finset (Sym2 (Fin (n + 1))) := M₀.map symEmb
  have hM_sub : M_lift ⊆ intraEdges N_B := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hne_ij : i ≠ j := ((deleteVertex G u)ᶜ.ne_of_adj (mem_edgeFinset.mp (hM₀_blue _ he₀)))
      exact mem_intraEdges_iff.mpr ⟨u.succAboveEmb.injective.ne hne_ij,
        mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hM₀_u s(i, j) he₀ i (by simp)⟩),
        mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hM₀_u s(i, j) he₀ j (by simp)⟩)⟩
  have hM_disj : ∀ e₁ ∈ M_lift, ∀ e₂ ∈ M_lift, e₁ ≠ e₂ →
      ∀ v : Fin (n + 1), ¬ (v ∈ e₁ ∧ v ∈ e₂) := by
    intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    obtain ⟨f₁, hf₁, rfl⟩ := mem_map.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := mem_map.mp he₂
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (congrArg symEmb h)
    have hv_ne_u : v ≠ u := by
      induction f₁ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> exact Fin.succAbove_ne u _
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hv_ne_u
    have hk₁ : k ∈ f₁ := by
      induction f₁ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₁ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    have hk₂ : k ∈ f₂ := by
      induction f₂ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₂ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    exact hM₀_cross.2 f₁ hf₁ f₂ hf₂ hfne k ⟨hk₁, hk₂⟩
  have hM_blue_lift : ∀ e ∈ M_lift, e ∈ Gᶜ.edgeFinset := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hadj : (deleteVertex Gᶜ u).Adj i j := by
        rw [deleteVertex_compl]; exact mem_edgeFinset.mp (hM₀_blue _ he₀)
      exact mem_edgeFinset.mpr hadj
  have hu_adj_NB : ∀ v ∈ N_B, Gᶜ.Adj u v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hi).2
  have hsp := attach_pairs_trianglePacking Gᶜ (notMem_map_succAbove u _)
    hM_sub hM_disj hM_blue_lift hu_adj_NB
  let P_M := M_lift.image (fun e ↦ Finset.univ.filter (fun z ↦ z = u ∨ z ∈ e))
  have hdisj_BM : Disjoint P_B P_M := by
    rw [Finset.disjoint_left]
    intro T hB hM
    obtain ⟨S, _, rfl⟩ := mem_image.mp hB
    exact notMem_map_succAbove u S (hsp.2.2 _ hM).1
  have hunion_pack : IsTrianglePacking Gᶜ (P_B ∪ P_M) := by
    refine ⟨fun T hT ↦ (mem_union.mp hT).elim (hPB_pack.1 T) (hsp.2.1.1 T), ?_⟩
    intro T₁ h₁ T₂ h₂ hne
    have hcross_disj : ∀ {TB TM : Finset (Fin (n + 1))}, TB ∈ P_B → TM ∈ P_M →
        (TB ∩ TM).card ≤ 1 := by
      intro TB TM hTB hTM
      rw [card_inter_le_one_iff_disjoint_triangleEdges, Finset.disjoint_left]
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hTB
      obtain ⟨e_l, he_l, rfl⟩ := mem_image.mp hTM
      obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he_l
      intro e he1 he2
      induction e₀ using Sym2.ind with
      | _ i₀ j₀ =>
        induction e using Sym2.ind with
        | _ x y =>
          have hte1 := mem_triangleEdges_iff.mp he1
          have hte2 := mem_triangleEdges_iff.mp he2
          obtain ⟨i, hiS, rfl⟩ := mem_map.mp hte1.2.1
          obtain ⟨j, hjS, rfl⟩ := mem_map.mp hte1.2.2
          have hij : i ≠ j := fun h ↦ hte1.1 (congrArg u.succAboveEmb h)
          have hx_in : u.succAbove i ∈ s(u.succAbove i₀, u.succAbove j₀) := by
            have h := (mem_filter.mp hte2.2.1).2
            exact h.resolve_left (Fin.succAbove_ne u i)
          have hy_in : u.succAbove j ∈ s(u.succAbove i₀, u.succAbove j₀) := by
            have h := (mem_filter.mp hte2.2.2).2
            exact h.resolve_left (Fin.succAbove_ne u j)
          have heq_s : s(i, j) = s(i₀, j₀) := by
            rcases Sym2.mem_iff.mp hx_in with hxi | hxj <;>
              rcases Sym2.mem_iff.mp hy_in with hyi | hyj
            · exact False.elim (hij ((u.succAboveEmb.injective hxi).trans
                (u.succAboveEmb.injective hyi).symm))
            · rw [u.succAboveEmb.injective hxi, u.succAboveEmb.injective hyj]
            · rw [u.succAboveEmb.injective hxj, u.succAboveEmb.injective hyi, Sym2.eq_swap]
            · exact False.elim (hij ((u.succAboveEmb.injective hxj).trans
                (u.succAboveEmb.injective hyj).symm))
          exact hPB0_avoid S hS s(i, j) (mem_triangleEdges_iff.mpr ⟨hij, hiS, hjS⟩)
            (heq_s ▸ he₀)
    rcases mem_union.mp h₁ with h1B | h1M <;> rcases mem_union.mp h₂ with h2B | h2M
    · exact hPB_pack.2 h1B h2B hne
    · exact hcross_disj h1B h2M
    · rw [inter_comm]; exact hcross_disj h2B h1M
    · exact hsp.2.1.2 h1M h2M hne
  have hcard_union : (P_B ∪ P_M).card = bipartiteCutDefect Hᶜ X + M₀.card := by
    rw [card_union_of_disjoint hdisj_BM, hPB_card, hsp.1, card_map]
  rw [← hcard_union, ← fractionalWeight_indicatorPacking (P_B ∪ P_M)]
  exact hunion_pack.isFractionalTrianglePacking.fractionalWeight_le_nuStar

private lemma graphEdgesIn_mono {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {W S : Finset V} (hWS : W ⊆ S) :
    graphEdgesIn H W ⊆ graphEdgesIn H S := by
  intro e he
  have hm := mem_inter.mp he
  induction e using Sym2.ind with
  | _ x y =>
    have hin := mem_intraEdges_iff.mp hm.2
    exact mem_inter.mpr ⟨hm.1, mem_intraEdges_iff.mpr ⟨hin.1, hWS hin.2.1, hWS hin.2.2⟩⟩

private lemma card_disjoint_pairs_two_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {W : Finset V} {E : Finset (Sym2 V)}
    (hsub : E ⊆ graphEdgesIn H W)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) :
    2 * E.card ≤ W.card := by
  classical
  have hbi_sub : E.biUnion (fun e ↦ W.filter (fun v ↦ v ∈ e)) ⊆ W :=
    biUnion_subset.mpr fun _ _ ↦ filter_subset _ _
  have hbi_card : (E.biUnion (fun e ↦ W.filter (fun v ↦ v ∈ e))).card = 2 * E.card := by
    rw [Finset.card_biUnion]
    · have htwo : ∀ e ∈ E, (W.filter (fun v ↦ v ∈ e)).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hin := mem_intraEdges_iff.mp (mem_inter.mp (hsub he)).2
          have hEq : W.filter (fun v ↦ v ∈ s(x, y)) = {x, y} := by
            ext z; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun hx ↦ hx ▸ hin.2.1) (fun hy ↦ hy ▸ hin.2.2), h⟩⟩
          rw [hEq, card_pair hin.1]
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hdisj e₁ he₁ e₂ he₂ hne v ⟨(mem_filter.mp hv₁).2, (mem_filter.mp hv₂).2⟩
  have hle := Finset.card_le_card hbi_sub
  rwa [hbi_card] at hle

private lemma lift_pairs_succAbove {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (u : Fin (n + 1))
    {W : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hsub : E ⊆ graphEdgesIn (deleteVertex G u) W)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂)) :
    let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
      ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
    E.map symEmb ⊆ graphEdgesIn G (W.map u.succAboveEmb) ∧
    (∀ e₁ ∈ E.map symEmb, ∀ e₂ ∈ E.map symEmb, e₁ ≠ e₂ →
      ∀ v : Fin (n + 1), ¬ (v ∈ e₁ ∧ v ∈ e₂)) := by
  let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
    ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hm := mem_inter.mp (hsub he₀)
      have hin := mem_intraEdges_iff.mp hm.2
      have hadj : G.Adj (u.succAbove i) (u.succAbove j) := mem_edgeFinset.mp hm.1
      exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨u.succAboveEmb.injective.ne hin.1,
          mem_map_of_mem _ hin.2.1, mem_map_of_mem _ hin.2.2⟩⟩
  · intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    obtain ⟨f₁, hf₁, rfl⟩ := mem_map.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := mem_map.mp he₂
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (congrArg symEmb h)
    have hv_ne_u : v ≠ u := by
      induction f₁ using Sym2.ind with
      | _ i j => rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> exact Fin.succAbove_ne u _
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hv_ne_u
    have hq₁ : q ∈ f₁ := by
      induction f₁ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₁ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    have hq₂ : q ∈ f₂ := by
      induction f₂ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₂ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    exact hdisj f₁ hf₁ f₂ hf₂ hfne q ⟨hq₁, hq₂⟩

private lemma exists_red_matching_in_subset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V) :
    ∃ E : Finset (Sym2 V),
      E ⊆ graphEdgesIn H W ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) ∧
      W.card ≤ 2 * E.card + (graphEdgesIn Hᶜ W).card + 1 := by
  classical
  have hblue_sub : graphEdgesIn Hᶜ W ⊆ intraEdges W := inter_subset_right
  obtain ⟨C, hCW, hC_card, hC_cov⟩ := exists_vertex_cover_le_card W (graphEdgesIn Hᶜ W) hblue_sub
  obtain ⟨E, hE_intra, hE_card, hE_disj⟩ := exists_disjoint_pairs (W \ C)
  have hE_red : E ⊆ graphEdgesIn H W := by
    intro e he
    have hin := hE_intra he
    induction e using Sym2.ind with
    | _ u v =>
      have hm := mem_intraEdges_iff.mp hin
      have hadj : H.Adj u v := by
        by_contra hnot
        have hbl : s(u, v) ∈ graphEdgesIn Hᶜ W :=
          mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨hm.1, hnot⟩),
            mem_intraEdges_iff.mpr ⟨hm.1, (mem_sdiff.mp hm.2.1).1, (mem_sdiff.mp hm.2.2).1⟩⟩
        exact hC_cov u hm.2.1 v hm.2.2 hbl
      exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨hm.1, (mem_sdiff.mp hm.2.1).1, (mem_sdiff.mp hm.2.2).1⟩⟩
  have hadd := Finset.card_sdiff_add_card_eq_card hCW
  refine ⟨E, hE_red, hE_disj, by omega⟩

/-- **Claim 4.3 (`claim:full-matching`, `arXiv:2008.05311` L624–L668, `0` `sorry`s)**:
There exists a blue matching between $B_1$ and $B_2$ in $Hᶜ$ saturating $\min(|B_1|, |B_2|)$. -/
private lemma claim_full_matching
    (h_n_four : NFourHyp) {n : ℕ} (hn : 22 ≤ n)
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (u : Fin (n + 1))
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    (hH : fpack (deleteVertex G u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4)
    (X₁ : Finset (Fin n)) (hX₂_le_X₁ : (Finset.univ \ X₁).card ≤ X₁.card)
    (hk : (bipartiteCutDefect (deleteVertex G u)ᶜ X₁ : ℝ) ≤ (n : ℝ) / 8) :
    let H := deleteVertex G u
    let X₂ := Finset.univ \ X₁
    let B₁ := X₁.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
    let B₂ := X₂.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
    ∃ M₀ : Finset (Sym2 (Fin n)),
      M₀ ⊆ crossEdges B₁ B₂ ∧
      (∀ e ∈ M₀, e ∈ Hᶜ.edgeFinset) ∧
      (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂)) ∧
      M₀.card = min B₁.card B₂.card := by
  classical
  let H := deleteVertex G u
  let X₂ := Finset.univ \ X₁
  let k := bipartiteCutDefect Hᶜ X₁
  let k₁ := (graphEdgesIn Hᶜ X₁).card
  let k₂ := (graphEdgesIn Hᶜ X₂).card
  let R₁ := X₁.filter (fun i ↦ G.Adj u (u.succAbove i))
  let B₁ := X₁.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  let R₂ := X₂.filter (fun i ↦ G.Adj u (u.succAbove i))
  let B₂ := X₂.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hdisj_B : Disjoint B₁ B₂ := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_X
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ, hcard] at h; change X₂.card + X₁.card = n at h; omega
  have hk_eq : k₁ + k₂ = k := (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  obtain ⟨_, hk4_1, hk4_2, h7_1, h7_2⟩ :=
    prop_min_four_applicable h_n_four H (by rw [hcard]; omega)
      (by rwa [hcard]) X₁ (by rwa [hcard])
  change X₂.card ≤ X₁.card at hX₂_le_X₁
  change k + 4 ≤ X₁.card at hk4_1
  change k + 4 ≤ X₂.card at hk4_2
  change 7 ≤ X₂.card at h7_2
  have hRB_part : ∀ (S : Finset (Fin n)),
      (S.filter (fun i ↦ G.Adj u (u.succAbove i))).card +
        (S.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))).card = S.card ∧
      Disjoint (S.filter (fun i ↦ G.Adj u (u.succAbove i)))
        (S.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))) := by
    intro S
    have hdisj_S : Disjoint (S.filter (fun i ↦ G.Adj u (u.succAbove i)))
        (S.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact ((compl_adj G u (u.succAbove i)).mp (mem_filter.mp hi2).2).2 (mem_filter.mp hi1).2
    refine ⟨?_, hdisj_S⟩
    rw [← card_union_of_disjoint hdisj_S]
    congr 1; ext i
    simp only [mem_union, mem_filter, compl_adj]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      by_cases hadj : G.Adj u (u.succAbove i)
      · exact Or.inl ⟨hi, hadj⟩
      · exact Or.inr ⟨hi, (Fin.succAbove_ne u i).symm, hadj⟩
  have hRB₁ := hRB_part X₁
  have hRB₂ := hRB_part X₂
  change R₁.card + B₁.card = X₁.card ∧ Disjoint R₁ B₁ at hRB₁
  change R₂.card + B₂.card = X₂.card ∧ Disjoint R₂ B₂ at hRB₂
  let isValidM (M : Finset (Sym2 (Fin n))) : Prop :=
    M ⊆ crossEdges B₁ B₂ ∧
    (∀ e ∈ M, e ∈ Hᶜ.edgeFinset) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂))
  let validMs : Finset (Finset (Sym2 (Fin n))) := Finset.univ.filter isValidM
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := validMs.exists_max_image Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty_subset _, by simp, by simp⟩⟩
  have hM₀ : isValidM M₀ := (mem_filter.mp hM₀_mem).2
  let m := M₀.card
  let U_M1 := B₁.filter (fun x ↦ ∃ e ∈ M₀, x ∈ e)
  let U_M2 := B₂.filter (fun y ↦ ∃ e ∈ M₀, y ∈ e)
  have hUM_card : U_M1.card = m ∧ U_M2.card = m := by
    have h1 : ∀ (B_side B_other : Finset (Fin n)),
        Disjoint B_side B_other → M₀ ⊆ crossEdges B_side B_other →
        (B_side.filter (fun x ↦ ∃ e ∈ M₀, x ∈ e)).card = M₀.card := by
      intro B_side B_other hd hsub_c
      have hex_u : ∀ e ∈ M₀, ∃! x : Fin n, x ∈ B_side ∧ x ∈ e := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rcases (mem_crossEdges_iff hd).mp (hsub_c he) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · refine ⟨a, ⟨ha, by simp⟩, fun z ⟨hzB, hze⟩ ↦ ?_⟩
            rcases Sym2.mem_iff.mp hze with rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hd hzB hb)
          · refine ⟨b, ⟨hb, by simp⟩, fun z ⟨hzB, hze⟩ ↦ ?_⟩
            rcases Sym2.mem_iff.mp hze with rfl | rfl
            · exact False.elim (Finset.disjoint_left.mp hd hzB ha)
            · rfl
      symm
      refine Finset.card_bij (fun e he ↦ (hex_u e he).choose) ?_ ?_ ?_
      · intro e he
        have hs := (hex_u e he).choose_spec.1
        exact mem_filter.mpr ⟨hs.1, e, he, hs.2⟩
      · intro e₁ he₁ e₂ he₂ hEq
        by_contra hne
        have hs₁ := (hex_u e₁ he₁).choose_spec.1.2
        have hs₂ := (hex_u e₂ he₂).choose_spec.1.2
        rw [hEq] at hs₁
        exact hM₀.2.2 e₁ he₁ e₂ he₂ hne _ ⟨hs₁, hs₂⟩
      · intro x hx
        obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
        exact ⟨e, he, ((hex_u e he).choose_spec.2 x ⟨(mem_filter.mp hx).1, hxe⟩).symm⟩
    exact ⟨h1 B₁ B₂ hdisj_B hM₀.1, h1 B₂ B₁ hdisj_B.symm (crossEdges_comm B₁ B₂ ▸ hM₀.1)⟩
  have hm_le_min : m ≤ min B₁.card B₂.card :=
    le_min (hUM_card.1 ▸ Finset.card_filter_le _ _) (hUM_card.2 ▸ Finset.card_filter_le _ _)
  by_cases hm_eq : m = min B₁.card B₂.card
  · exact ⟨M₀, hM₀.1, hM₀.2.1, hM₀.2.2, hm_eq⟩
  -- Contradiction when `m < min B₁.card B₂.card` (`L629–L668`)!
  exfalso
  have hm_lt1 : m < B₁.card := lt_of_lt_of_le (lt_of_le_of_ne hm_le_min hm_eq) (min_le_left _ _)
  have hm_lt2 : m < B₂.card := lt_of_lt_of_le (lt_of_le_of_ne hm_le_min hm_eq) (min_le_right _ _)
  let A₁ := B₁ \ U_M1
  let A₂ := B₂ \ U_M2
  have hUM1_sub : U_M1 ⊆ B₁ := filter_subset _ _
  have hUM2_sub : U_M2 ⊆ B₂ := filter_subset _ _
  have hA₁_add : A₁.card + m = B₁.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hUM1_sub
    have hu1 : U_M1.card = m := hUM_card.1
    change A₁.card + U_M1.card = B₁.card at hadd
    omega
  have hA₂_add : A₂.card + m = B₂.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hUM2_sub
    have hu2 : U_M2.card = m := hUM_card.2
    change A₂.card + U_M2.card = B₂.card at hadd
    omega
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (show 0 < A₁.card by omega)
  obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (show 0 < A₂.card by omega)
  have hall_A_red : ∀ x ∈ A₁, ∀ y ∈ A₂, H.Adj x y := by
    intro x hx y hy
    by_contra hnot_red
    have hxB := (mem_sdiff.mp hx).1
    have hyB := (mem_sdiff.mp hy).1
    have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj_B hxB (h ▸ hyB)
    have hblue : s(x, y) ∈ Hᶜ.edgeFinset :=
      mem_edgeFinset.mpr ((compl_adj H x y).mpr ⟨hxy_ne, hnot_red⟩)
    have hnot_M : s(x, y) ∉ M₀ := fun hm ↦
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxB, s(x, y), hm, by simp⟩)
    have hvalid_ins : isValidM (insert s(x, y) M₀) := by
      refine ⟨insert_subset_iff.mpr ⟨(mem_crossEdges_iff hdisj_B).mpr (Or.inl ⟨hxB, hyB⟩), hM₀.1⟩,
        fun e he ↦ (mem_insert.mp he).elim (fun h ↦ h ▸ hblue) (hM₀.2.1 e), ?_⟩
      intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
      have hdisj_new : ∀ e ∈ M₀, ¬ (v ∈ s(x, y) ∧ v ∈ e) := by
        rintro e he ⟨hvxy, hve⟩
        rcases Sym2.mem_iff.mp hvxy with rfl | rfl
        · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxB, e, he, hve⟩)
        · exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyB, e, he, hve⟩)
      rcases mem_insert.mp he₁ with rfl | h1M <;> rcases mem_insert.mp he₂ with rfl | h2M
      · exact hne rfl
      · exact hdisj_new e₂ h2M ⟨hv₁, hv₂⟩
      · exact hdisj_new e₁ h1M ⟨hv₂, hv₁⟩
      · exact hM₀.2.2 e₁ h1M e₂ h2M hne v ⟨hv₁, hv₂⟩
    have hle := hM₀_max (insert s(x, y) M₀) (mem_filter.mpr ⟨mem_univ _, hvalid_ins⟩)
    rw [card_insert_of_notMem hnot_M] at hle
    omega
  have hM₀_cross_X : IsCrossMatching X₁ X₂ M₀ :=
    ⟨Subset.trans hM₀.1 fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_crossEdges_iff hdisj_B] at he
        rw [mem_crossEdges_iff hdisj_X]
        exact he.elim (fun h ↦ Or.inl ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩)
          (fun h ↦ Or.inr ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩), hM₀.2.2⟩
  have hM₀_u : ∀ e ∈ M₀, ∀ i ∈ e, Gᶜ.Adj u (u.succAbove i) := by
    intro e he i hi
    have hcr := hM₀.1 he
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff hdisj_B).mp hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.mem_iff.mp hi with rfl | rfl
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
  have hnu_blue : ((k + m : ℕ) : ℝ) ≤ nuStar Gᶜ :=
    blue_lifting_nuStar_ge h_n_four hn G u hH X₁ hk M₀ hM₀_cross_X hM₀.2.1 hM₀_u
  -- Matchings inside `R₁`, `A₁ \ {a₁}`, `R₂`, and `A₂` (`L630–L644`)
  let A₁' := A₁.erase a₁
  obtain ⟨ER₁, hER₁_sub, hER₁_disj, hER₁_lb⟩ := exists_red_matching_in_subset H R₁
  obtain ⟨EA₁, hEA₁_sub, hEA₁_disj, hEA₁_lb⟩ := exists_red_matching_in_subset H A₁'
  obtain ⟨ER₂_raw, hER₂_sub, hER₂_disj, hER₂_lb⟩ := exists_red_matching_in_subset H R₂
  obtain ⟨EA₂_raw, hEA₂_sub, hEA₂_disj, hEA₂_lb⟩ := exists_red_matching_in_subset H A₂
  have hblue_split : ∀ {S W₁ W₂ : Finset (Fin n)},
      W₁ ⊆ S → W₂ ⊆ S → Disjoint W₁ W₂ →
      (graphEdgesIn Hᶜ W₁).card + (graphEdgesIn Hᶜ W₂).card ≤ (graphEdgesIn Hᶜ S).card := by
    intro S W₁ W₂ h1 h2 hd
    have hd_e : Disjoint (graphEdgesIn Hᶜ W₁) (graphEdgesIn Hᶜ W₂) :=
      Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges hd)
    rw [← card_union_of_disjoint hd_e]
    exact Finset.card_le_card (union_subset (graphEdgesIn_mono Hᶜ h1) (graphEdgesIn_mono Hᶜ h2))
  have hR₁_sub : R₁ ⊆ X₁ := filter_subset _ _
  have hR₂_sub : R₂ ⊆ X₂ := filter_subset _ _
  have hA₁'_sub : A₁' ⊆ X₁ := Subset.trans (erase_subset _ _) (Subset.trans sdiff_subset (filter_subset _ _))
  have hA₂_sub : A₂ ⊆ X₂ := Subset.trans sdiff_subset (filter_subset _ _)
  have hdisj_RA₁ : Disjoint R₁ A₁' :=
    Disjoint.mono_right (Subset.trans (erase_subset _ _) sdiff_subset) hRB₁.2
  have hdisj_RA₂ : Disjoint R₂ A₂ := Disjoint.mono_right sdiff_subset hRB₂.2
  have hblue_1 := hblue_split hR₁_sub hA₁'_sub hdisj_RA₁
  have hblue_2 := hblue_split hR₂_sub hA₂_sub hdisj_RA₂
  have hA₁'_card : A₁'.card + 1 = A₁.card := card_erase_add_one ha₁
  have hF₁_lb : X₁.card ≤ 2 * (ER₁.card + EA₁.card) + m + k₁ + 3 := by
    change (graphEdgesIn Hᶜ R₁).card + (graphEdgesIn Hᶜ A₁').card ≤ k₁ at hblue_1
    omega
  have hF₂_raw_lb : X₂.card ≤ 2 * (ER₂_raw.card + EA₂_raw.card) + m + k₂ + 2 := by
    change (graphEdgesIn Hᶜ R₂).card + (graphEdgesIn Hᶜ A₂).card ≤ k₂ at hblue_2
    omega
  have hF₁_ub2 : 2 * (ER₁.card + EA₁.card) ≤ X₁.card - 1 := by
    have h1 := card_disjoint_pairs_two_mul_le hER₁_sub hER₁_disj
    have h2 := card_disjoint_pairs_two_mul_le hEA₁_sub hEA₁_disj
    have hRA_le : R₁.card + A₁.card ≤ X₁.card := by omega
    omega
  have hF₁_cap : ER₁.card + EA₁.card ≤ X₁.card - 4 - k₁ := by
    by_contra! hgt
    have hnR : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsumR : (X₁.card : ℝ) + (X₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_X
    have hgeR : (X₂.card : ℝ) ≤ (X₁.card : ℝ) := Nat.cast_le.mpr hX₂_le_X₁
    have hk1_le_k : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    have hineq_nat : 2 * (X₁.card - 4 - k₁ + 1) ≤ X₁.card - 1 := by omega
    have hineq_R := Nat.cast_le (α := ℝ).mpr hineq_nat
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)] at hineq_R
    push_cast at hineq_R
    change (k : ℝ) ≤ (n : ℝ) / 8 at hk
    linarith only [hnR, hsumR, hgeR, hk1_le_k, hk, hineq_R]
  -- Cap `ER₂, EA₂` at `L₂ = X₂.card - 4 - k₂` (`L643`)!
  let L₂ := X₂.card - 4 - k₂
  let cR₂ := min L₂ ER₂_raw.card
  obtain ⟨ER₂, hER₂_sub_raw, hER₂_card⟩ := Finset.exists_subset_card_eq (min_le_right L₂ ER₂_raw.card)
  let cA₂ := min (L₂ - cR₂) EA₂_raw.card
  obtain ⟨EA₂, hEA₂_sub_raw, hEA₂_card⟩ :=
    Finset.exists_subset_card_eq (min_le_right (L₂ - cR₂) EA₂_raw.card)
  have hF₂_cap : ER₂.card + EA₂.card ≤ L₂ := by
    rw [hER₂_card, hEA₂_card]; dsimp only [cR₂, cA₂]; omega
  have hF₂_cases : ER₂.card + EA₂.card = ER₂_raw.card + EA₂_raw.card ∨
      ER₂.card + EA₂.card = L₂ := by
    rw [hER₂_card, hEA₂_card]; dsimp only [cR₂, cA₂]; omega
  -- Lift the 4 red star-matching triangle packings to `G` (`Fin (n + 1)`)!
  let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
    ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
  have hL_ER₁ := lift_pairs_succAbove G u hER₁_sub hER₁_disj
  have hL_EA₁ := lift_pairs_succAbove G u hEA₁_sub hEA₁_disj
  have hL_ER₂ := lift_pairs_succAbove G u (Subset.trans hER₂_sub_raw hER₂_sub)
    (fun e₁ h1 e₂ h2 ↦ hER₂_disj e₁ (hER₂_sub_raw h1) e₂ (hER₂_sub_raw h2))
  have hL_EA₂ := lift_pairs_succAbove G u (Subset.trans hEA₂_sub_raw hEA₂_sub)
    (fun e₁ h1 e₂ h2 ↦ hEA₂_disj e₁ (hEA₂_sub_raw h1) e₂ (hEA₂_sub_raw h2))
  have hsp1 := attach_pairs_trianglePacking G (notMem_map_succAbove u R₁)
    (Subset.trans hL_ER₁.1 inter_subset_right) hL_ER₁.2
    (fun _ he ↦ (mem_inter.mp (hL_ER₁.1 he)).1)
    (fun _ hv ↦ by obtain ⟨i, hi, rfl⟩ := mem_map.mp hv; exact (mem_filter.mp hi).2)
  have hsp2 := attach_pairs_trianglePacking G (notMem_map_succAbove u R₂)
    (Subset.trans hL_ER₂.1 inter_subset_right) hL_ER₂.2
    (fun _ he ↦ (mem_inter.mp (hL_ER₂.1 he)).1)
    (fun _ hv ↦ by obtain ⟨i, hi, rfl⟩ := mem_map.mp hv; exact (mem_filter.mp hi).2)
  have ha₂_not_A₁' : u.succAbove a₂ ∉ A₁'.map u.succAboveEmb := by
    intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
    have := u.succAboveEmb.injective hEq; subst this
    exact Finset.disjoint_left.mp hdisj_X (hA₁'_sub hi) (hA₂_sub ha₂)
  have ha₁_not_A₂ : u.succAbove a₁ ∉ A₂.map u.succAboveEmb := by
    intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
    have := u.succAboveEmb.injective hEq; subst this
    exact Finset.disjoint_left.mp hdisj_X
      (Subset.trans sdiff_subset (filter_subset _ _) ha₁) (hA₂_sub hi)
  have hsp3 := attach_pairs_trianglePacking G ha₂_not_A₁'
    (Subset.trans hL_EA₁.1 inter_subset_right) hL_EA₁.2
    (fun _ he ↦ (mem_inter.mp (hL_EA₁.1 he)).1)
    (fun _ hv ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
      exact (hall_A_red i (erase_subset _ _ hi) a₂ ha₂).symm)
  have hsp4 := attach_pairs_trianglePacking G ha₁_not_A₂
    (Subset.trans hL_EA₂.1 inter_subset_right) hL_EA₂.2
    (fun _ he ↦ (mem_inter.mp (hL_EA₂.1 he)).1)
    (fun _ hv ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
      exact hall_A_red a₁ ha₁ i hi)
  let Z₁ := insert u (R₁.map u.succAboveEmb)
  let Z₂ := insert u (R₂.map u.succAboveEmb)
  let Z₃ := insert (u.succAbove a₂) (A₁'.map u.succAboveEmb)
  let Z₄ := insert (u.succAbove a₁) (A₂.map u.succAboveEmb)
  have hint_12 : (Z₁ ∩ Z₂).card ≤ 1 := by
    have hsub : Z₁ ∩ Z₂ ⊆ {u} := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hz1, hz2⟩
      rcases mem_insert.mp hz1 with hzu | hr1
      · rw [hzu]; exact mem_singleton_self u
      · rcases mem_insert.mp hz2 with hzu | hr2
        · rw [hzu]; exact mem_singleton_self u
        · obtain ⟨i₁, hi₁, rfl⟩ := mem_map.mp hr1
          obtain ⟨i₂, hi₂, hEq⟩ := mem_map.mp hr2
          have := u.succAboveEmb.injective hEq; subst this
          exact False.elim (Finset.disjoint_left.mp hdisj_X (mem_filter.mp hi₁).1 (mem_filter.mp hi₂).1)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hint_34 : (Z₃ ∩ Z₄).card ≤ 1 := by
    have hsub : Z₃ ∩ Z₄ ⊆ {u.succAbove a₂} := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hz3, hz4⟩
      rcases mem_insert.mp hz3 with rfl | h3
      · exact mem_singleton_self _
      · obtain ⟨i₁, hi₁, rfl⟩ := mem_map.mp h3
        rcases mem_insert.mp hz4 with hEq1 | h4
        · have := u.succAboveEmb.injective hEq1; subst this
          exact False.elim ((mem_erase.mp hi₁).1 rfl)
        · obtain ⟨i₂, hi₂, hEq2⟩ := mem_map.mp h4
          have := u.succAboveEmb.injective hEq2; subst this
          exact False.elim (Finset.disjoint_left.mp hdisj_X (hA₁'_sub hi₁) (hA₂_sub hi₂))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdisj_12_34 : Disjoint (Z₁ ∪ Z₂) (Z₃ ∪ Z₄) := by
    rw [Finset.disjoint_left]
    intro z hz12 hz34
    have hz_not_u : z ≠ u := by
      rcases mem_union.mp hz34 with hz3 | hz4
      · rcases mem_insert.mp hz3 with rfl | h3
        · exact Fin.succAbove_ne u a₂
        · exact fun h ↦ notMem_map_succAbove u A₁' (h ▸ h3)
      · rcases mem_insert.mp hz4 with rfl | h4
        · exact Fin.succAbove_ne u a₁
        · exact fun h ↦ notMem_map_succAbove u A₂ (h ▸ h4)
    have hz_in_R : ∃ i ∈ R₁ ∪ R₂, z = u.succAbove i := by
      rcases mem_union.mp hz12 with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_insert.mp hz1).resolve_left hz_not_u)
        exact ⟨i, mem_union_left _ hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_insert.mp hz2).resolve_left hz_not_u)
        exact ⟨i, mem_union_right _ hi, rfl⟩
    have hz_in_B : ∃ j ∈ B₁ ∪ B₂, z = u.succAbove j := by
      rcases mem_union.mp hz34 with hz3 | hz4
      · rcases mem_insert.mp hz3 with rfl | h3
        · exact ⟨a₂, mem_union_right _ (mem_sdiff.mp ha₂).1, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := mem_map.mp h3
          exact ⟨j, mem_union_left _ (mem_sdiff.mp (erase_subset _ _ hj)).1, rfl⟩
      · rcases mem_insert.mp hz4 with rfl | h4
        · exact ⟨a₁, mem_union_left _ (mem_sdiff.mp ha₁).1, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := mem_map.mp h4
          exact ⟨j, mem_union_right _ (mem_sdiff.mp hj).1, rfl⟩
    obtain ⟨i, hiR, rfl⟩ := hz_in_R
    obtain ⟨j, hjB, hEq⟩ := hz_in_B
    have := u.succAboveEmb.injective hEq; subst this
    rcases mem_union.mp hiR with hi1 | hi2 <;> rcases mem_union.mp hjB with hj1 | hj2
    · exact Finset.disjoint_left.mp hRB₁.2 hi1 hj1
    · exact Finset.disjoint_left.mp hdisj_X (mem_filter.mp hi1).1 (mem_filter.mp hj2).1
    · exact Finset.disjoint_right.mp hdisj_X (mem_filter.mp hi2).1 (mem_filter.mp hj1).1
    · exact Finset.disjoint_left.mp hRB₂.2 hi2 hj2
  have hp12 := union_trianglePacking_of_inter_le_one hsp1.2.1 hsp2.2.1
    (fun T hT ↦ (hsp1.2.2 T hT).2.1) (fun T hT ↦ (hsp2.2.2 T hT).2.1) hint_12
  have hp34 := union_trianglePacking_of_inter_le_one hsp3.2.1 hsp4.2.1
    (fun T hT ↦ (hsp3.2.2 T hT).2.1) (fun T hT ↦ (hsp4.2.2 T hT).2.1) hint_34
  have hp_red := union_trianglePacking_of_inter_le_one hp12.1 hp34.1
    (fun T hT ↦ (mem_union.mp hT).elim
      (fun h ↦ Subset.trans (hsp1.2.2 T h).2.1 subset_union_left)
      (fun h ↦ Subset.trans (hsp2.2.2 T h).2.1 subset_union_right))
    (fun T hT ↦ (mem_union.mp hT).elim
      (fun h ↦ Subset.trans (hsp3.2.2 T h).2.1 subset_union_left)
      (fun h ↦ Subset.trans (hsp4.2.2 T h).2.1 subset_union_right))
    (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_12_34]; simp)
  let P_red := ((ER₁.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u ∨ z ∈ e)) ∪
      (ER₂.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u ∨ z ∈ e))) ∪
      ((EA₁.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u.succAbove a₂ ∨ z ∈ e)) ∪
      (EA₂.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u.succAbove a₁ ∨ z ∈ e)))
  let t_red := (ER₁.card + EA₁.card) + (ER₂.card + EA₂.card)
  have hPred_card : P_red.card = t_red := by
    change _ = (ER₁.card + EA₁.card) + (ER₂.card + EA₂.card)
    rw [hp_red.2, hp12.2, hp34.2, hsp1.1, hsp2.1, hsp3.1, hsp4.1,
      card_map, card_map, card_map, card_map]
    omega
  -- Remaining red edges inside `X₁.map u.succAboveEmb` and `X₂.map u.succAboveEmb`
  let X₁_G := X₁.map u.succAboveEmb
  let X₂_G := X₂.map u.succAboveEmb
  let F₁_G := ER₁.map symEmb ∪ EA₁.map symEmb
  let F₂_G := ER₂.map symEmb ∪ EA₂.map symEmb
  have hF₁_sub_X₁ : F₁_G ⊆ graphEdgesIn G X₁_G :=
    union_subset (Subset.trans hL_ER₁.1 (graphEdgesIn_mono G (map_subset_map.mpr (filter_subset _ _))))
      (Subset.trans hL_EA₁.1 (graphEdgesIn_mono G (map_subset_map.mpr hA₁'_sub)))
  have hF₂_sub_X₂ : F₂_G ⊆ graphEdgesIn G X₂_G :=
    union_subset (Subset.trans hL_ER₂.1 (graphEdgesIn_mono G (map_subset_map.mpr (filter_subset _ _))))
      (Subset.trans hL_EA₂.1 (graphEdgesIn_mono G (map_subset_map.mpr hA₂_sub)))
  have hdisj_F₁ : Disjoint (ER₁.map symEmb) (EA₁.map symEmb) :=
    Disjoint.mono (Subset.trans hL_ER₁.1 inter_subset_right)
      (Subset.trans hL_EA₁.1 inter_subset_right)
      (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_RA₁))
  have hdisj_F₂ : Disjoint (ER₂.map symEmb) (EA₂.map symEmb) :=
    Disjoint.mono (Subset.trans hL_ER₂.1 inter_subset_right)
      (Subset.trans hL_EA₂.1 inter_subset_right)
      (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_RA₂))
  have hF₁_G_card : F₁_G.card = ER₁.card + EA₁.card := by
    rw [card_union_of_disjoint hdisj_F₁, card_map, card_map]
  have hF₂_G_card : F₂_G.card = ER₂.card + EA₂.card := by
    rw [card_union_of_disjoint hdisj_F₂, card_map, card_map]
  let E_allow1 := graphEdgesIn G X₁_G \ F₁_G
  let E_allow2 := graphEdgesIn G X₂_G \ F₂_G
  have hE1_card_eq : E_allow1.card = X₁.card.choose 2 - k₁ - (ER₁.card + EA₁.card) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hF₁_sub_X₁
    have h2 := card_graphEdgesIn_map_succAbove G u X₁
    have h3 := card_graphEdgesIn_add_compl H X₁
    change E_allow1.card + F₁_G.card = (graphEdgesIn G X₁_G).card at h1
    change (graphEdgesIn G X₁_G).card = (graphEdgesIn H X₁).card at h2
    change (graphEdgesIn H X₁).card + k₁ = X₁.card.choose 2 at h3
    rw [hF₁_G_card, h2] at h1
    omega
  have hE2_card_eq : E_allow2.card = X₂.card.choose 2 - k₂ - (ER₂.card + EA₂.card) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hF₂_sub_X₂
    have h2 := card_graphEdgesIn_map_succAbove G u X₂
    have h3 := card_graphEdgesIn_add_compl H X₂
    change E_allow2.card + F₂_G.card = (graphEdgesIn G X₂_G).card at h1
    change (graphEdgesIn G X₂_G).card = (graphEdgesIn H X₂).card at h2
    change (graphEdgesIn H X₂).card + k₂ = X₂.card.choose 2 at h3
    rw [hF₂_G_card, h2] at h1
    omega
  have hPred_avoid_allow : ∀ T ∈ P_red, ∀ e ∈ triangleEdges T,
      e ∉ E_allow1 ∧ e ∉ E_allow2 := by
    intro T hT e heT
    have hin_pair : ∀ {ap : Fin (n + 1)} {E_m S_G : Finset (Sym2 (Fin (n + 1)))} {V_G : Finset (Fin (n + 1))},
        ap ∉ V_G → E_m ⊆ S_G →
        T ∈ E_m.image (fun f ↦ Finset.univ.filter (fun z ↦ z = ap ∨ z ∈ f)) →
        e ∈ intraEdges V_G → e ∈ S_G := by
      intro ap E_m S_G V_G hap hEm hTim heV
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hTim
      induction f using Sym2.ind with
      | _ p q =>
        induction e using Sym2.ind with
        | _ x y =>
          have hte := mem_triangleEdges_iff.mp heT
          have hinV := mem_intraEdges_iff.mp heV
          have hx_pq : x ∈ s(p, q) :=
            ((mem_filter.mp hte.2.1).2).resolve_left (fun h ↦ hap (h ▸ hinV.2.1))
          have hy_pq : y ∈ s(p, q) :=
            ((mem_filter.mp hte.2.2).2).resolve_left (fun h ↦ hap (h ▸ hinV.2.2))
          have heq_f : s(x, y) = s(p, q) := by
            rcases Sym2.mem_iff.mp hx_pq with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hy_pq with rfl | rfl
            · exact False.elim (hte.1 rfl)
            · rfl
            · exact Sym2.eq_swap
            · exact False.elim (hte.1 rfl)
          exact heq_f ▸ hEm hf
    have hno_cross : ∀ {ap : Fin (n + 1)} {W_G V_G : Finset (Fin (n + 1))} {E_m : Finset (Sym2 (Fin (n + 1)))},
        Disjoint W_G V_G → E_m ⊆ intraEdges W_G →
        T ∈ E_m.image (fun f ↦ Finset.univ.filter (fun z ↦ z = ap ∨ z ∈ f)) →
        e ∉ intraEdges V_G := by
      intro ap W_G V_G E_m hdWV hEm hTim heV
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hTim
      induction f using Sym2.ind with
      | _ p q =>
        induction e using Sym2.ind with
        | _ x y =>
          have hte := mem_triangleEdges_iff.mp heT
          have hinV := mem_intraEdges_iff.mp heV
          have hinW := mem_intraEdges_iff.mp (hEm hf)
          have hx := (mem_filter.mp hte.2.1).2
          have hy := (mem_filter.mp hte.2.2).2
          rcases hx with rfl | hxpq
          · rcases hy with rfl | hypq
            · exact hte.1 rfl
            · rcases Sym2.mem_iff.mp hypq with rfl | rfl
              · exact Finset.disjoint_left.mp hdWV hinW.2.1 hinV.2.2
              · exact Finset.disjoint_left.mp hdWV hinW.2.2 hinV.2.2
          · rcases Sym2.mem_iff.mp hxpq with rfl | rfl
            · exact Finset.disjoint_left.mp hdWV hinW.2.1 hinV.2.1
            · exact Finset.disjoint_left.mp hdWV hinW.2.2 hinV.2.1
    have hd_X12_G : Disjoint X₁_G X₂_G := Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X
    refine ⟨fun he1 ↦ ?_, fun he2 ↦ ?_⟩
    · have he1_s := mem_sdiff.mp he1
      have he1_in := (mem_inter.mp he1_s.1).2
      rcases mem_union.mp hT with h12 | h34
      · rcases mem_union.mp h12 with h1 | h2
        · exact he1_s.2 (hin_pair (notMem_map_succAbove u X₁) subset_union_left h1 he1_in)
        · exact hno_cross hd_X12_G.symm
            (Subset.trans hL_ER₂.1 (Subset.trans (graphEdgesIn_mono G (map_subset_map.mpr (filter_subset _ _))) inter_subset_right))
            h2 he1_in
      · rcases mem_union.mp h34 with h3 | h4
        · have ha₂_not_X₁ : u.succAbove a₂ ∉ X₁_G := by
            intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
            have := u.succAboveEmb.injective hEq; subst this
            exact Finset.disjoint_right.mp hdisj_X (hA₂_sub ha₂) hi
          exact he1_s.2 (hin_pair ha₂_not_X₁ subset_union_right h3 he1_in)
        · exact hno_cross hd_X12_G.symm
            (Subset.trans hL_EA₂.1 (Subset.trans (graphEdgesIn_mono G (map_subset_map.mpr hA₂_sub)) inter_subset_right))
            h4 he1_in
    · have he2_s := mem_sdiff.mp he2
      have he2_in := (mem_inter.mp he2_s.1).2
      rcases mem_union.mp hT with h12 | h34
      · rcases mem_union.mp h12 with h1 | h2
        · exact hno_cross hd_X12_G
            (Subset.trans hL_ER₁.1 (Subset.trans (graphEdgesIn_mono G (map_subset_map.mpr (filter_subset _ _))) inter_subset_right))
            h1 he2_in
        · exact he2_s.2 (hin_pair (notMem_map_succAbove u X₂) subset_union_left h2 he2_in)
      · rcases mem_union.mp h34 with h3 | h4
        · exact hno_cross hd_X12_G
            (Subset.trans hL_EA₁.1 (Subset.trans (graphEdgesIn_mono G (map_subset_map.mpr hA₁'_sub)) inter_subset_right))
            h3 he2_in
        · have ha₁_not_X₂ : u.succAbove a₁ ∉ X₂_G := by
            intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
            have := u.succAboveEmb.injective hEq; subst this
            exact Finset.disjoint_left.mp hdisj_X (Subset.trans sdiff_subset (filter_subset _ _) ha₁) hi
          exact he2_s.2 (hin_pair ha₁_not_X₂ subset_union_right h4 he2_in)
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) +
        2 * (t_red : ℝ) - 2 * ε ≤ fpack G := by
    intro ε hε
    obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_le, hw₁_wt⟩ :=
      exists_blob_decomposition h_n_four G X₁_G (by rw [card_map]; exact h7_1)
        E_allow1 sdiff_subset (by rw [card_map, hE1_card_eq]; omega) hε
    obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_le, hw₂_wt⟩ :=
      exists_blob_decomposition h_n_four G X₂_G (by rw [card_map]; exact h7_2)
        E_allow2 sdiff_subset (by rw [card_map, hE2_card_eq]; omega) hε
    let wP := indicatorPacking P_red
    have hwP_pack : IsFractionalTrianglePacking G wP := hp_red.1.isFractionalTrianglePacking
    have hw_all : IsFractionalTrianglePacking G (fun T ↦ wP T + (w₁ T + w₂ T)) := by
      refine isFractionalTrianglePacking_add hwP_pack.1
        (fun T hne ↦ by
          by_cases h1 : w₁ T = 0
          · simp [h1] at hne; exact (hw₂_supp T hne).2
          · exact (hw₁_supp T h1).2)
        (fun e ↦ ?_)
      rw [edgeLoad_add]
      have hd_allow : Disjoint E_allow1 E_allow2 :=
        Disjoint.mono (Subset.trans sdiff_subset inter_subset_right)
          (Subset.trans sdiff_subset inter_subset_right)
          (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X))
      have hwP_zero_of_allow : e ∈ E_allow1 ∨ e ∈ E_allow2 → edgeLoad wP e = 0 := by
        intro hmem
        unfold edgeLoad wP indicatorPacking
        refine Finset.sum_eq_zero fun T hTf ↦ ?_
        have heT := (mem_filter.mp hTf).2
        by_cases hTP : T ∈ P_red
        · exact False.elim (hmem.elim (hPred_avoid_allow T hTP e heT).1
            (hPred_avoid_allow T hTP e heT).2)
        · simp [hTP]
      by_cases he1 : e ∈ E_allow1
      · rw [hwP_zero_of_allow (Or.inl he1), hw₂_zero e (Finset.disjoint_left.mp hd_allow he1),
          zero_add, add_zero]
        exact hw₁_le e
      · by_cases he2 : e ∈ E_allow2
        · rw [hwP_zero_of_allow (Or.inr he2), hw₁_zero e he1, zero_add, zero_add]
          exact hw₂_le e
        · rw [hw₁_zero e he1, hw₂_zero e he2, add_zero, add_zero]
          exact hwP_pack.2 e
    have hnu_red : (t_red : ℝ) + (fractionalWeight w₁ + fractionalWeight w₂) ≤ nuStar G := by
      have hfwP : fractionalWeight wP = (t_red : ℝ) := by
        rw [fractionalWeight_indicatorPacking, hPred_card]
      rw [← hfwP, ← fractionalWeight_add, ← fractionalWeight_add]
      exact hw_all.fractionalWeight_le_nuStar
    have hE1_R : (E_allow1.card : ℝ) =
        (X₁.card.choose 2 : ℝ) - (k₁ : ℝ) - ((ER₁.card + EA₁.card : ℕ) : ℝ) := by
      have hle1 : k₁ ≤ X₁.card.choose 2 := by
        have := card_graphEdgesIn_add_compl H X₁; omega
      have hle2 : ER₁.card + EA₁.card ≤ X₁.card.choose 2 - k₁ :=
        hF₁_cap.trans (Nat.sub_le_sub_right (choose_two_ge_sub_four h7_1) k₁)
      rw [hE1_card_eq, Nat.cast_sub hle2, Nat.cast_sub hle1]
    have hE2_R : (E_allow2.card : ℝ) =
        (X₂.card.choose 2 : ℝ) - (k₂ : ℝ) - ((ER₂.card + EA₂.card : ℕ) : ℝ) := by
      have hle1 : k₂ ≤ X₂.card.choose 2 := by
        have := card_graphEdgesIn_add_compl H X₂; omega
      have hle2 : ER₂.card + EA₂.card ≤ X₂.card.choose 2 - k₂ :=
        hF₂_cap.trans (Nat.sub_le_sub_right (choose_two_ge_sub_four h7_2) k₂)
      rw [hE2_card_eq, Nat.cast_sub hle2, Nat.cast_sub hle1]
    have ht_R : (t_red : ℝ) =
        ((ER₁.card + EA₁.card : ℕ) : ℝ) + ((ER₂.card + EA₂.card : ℕ) : ℝ) := by
      dsimp only [t_red]; push_cast; rfl
    have hk_R : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
    have hnu_b_R : (k : ℝ) + (m : ℝ) ≤ nuStar Gᶜ := by exact_mod_cast hnu_blue
    unfold fpack
    rw [hE1_R] at hw₁_wt
    rw [hE2_R] at hw₂_wt
    linarith only [hw₁_wt, hw₂_wt, hnu_red, hnu_b_R, ht_R, hk_R]
  have hpack_ge :
      (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) +
        2 * (t_red : ℝ) ≤ fpack G := by
    by_contra! hgt
    let δ := ((X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) +
      2 * (t_red : ℝ) - fpack G) / 4
    have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
    dsimp only [δ] at hle; linarith only [hle, hgt]
  have hch := add_choose_two_eq_sq_diff hsum_X
  have hnR : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsumR : (X₁.card : ℝ) + (X₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_X
  have hmR0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk_R : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
  rcases hF₂_cases with huncapped | hcapped
  · have ht_lb : (n : ℝ) - 2 * (m : ℝ) - (k : ℝ) - 5 ≤ 2 * (t_red : ℝ) := by
      have hnat : n ≤ 2 * t_red + 2 * m + k + 5 := by dsimp only [t_red]; omega
      have hc := Nat.cast_le (α := ℝ).mpr hnat
      push_cast at hc; linarith only [hc]
    have hsq0 : 0 ≤ ((X₁.card : ℝ) - (X₂.card : ℝ)) ^ 2 := sq_nonneg _
    nlinarith only [hpack_ge, hG, hch, ht_lb, hnR, hmR0, hsq0]
  · have ht_lb : (X₁.card : ℝ) + 2 * (X₂.card : ℝ) - (m : ℝ) - (k : ℝ) - 2 * (k₂ : ℝ) - 11 ≤
        2 * (t_red : ℝ) := by
      have hnat : X₁.card + 2 * X₂.card ≤ 2 * t_red + m + k + 2 * k₂ + 11 := by
        dsimp only [t_red, L₂] at hcapped ⊢; omega
      have hc := Nat.cast_le (α := ℝ).mpr hnat
      push_cast at hc; linarith only [hc]
    have hk2_le_k : (k₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
    have hsq_half : 0 ≤ (((X₁.card : ℝ) - (X₂.card : ℝ)) / 2 - 1 / 2) ^ 2 := sq_nonneg _
    change (k : ℝ) ≤ (n : ℝ) / 8 at hk
    nlinarith only [hpack_ge, hG, hch, ht_lb, hsumR, hnR, hmR0, hk2_le_k, hk, hsq_half]

/-- **Lemma 2.7 of Gruslys–Letzter (`lem:almost-bip-step`, `arXiv:2008.05311` Section 4
L620–L709, `0` `sorry`s)**:
Parameterized cleanly by `NFourHyp` (`thm_n_four`), if $n \ge 22$,
$\operatorname{pack}(G) \le n(n + 1)/4$, $\operatorname{pack}(G \setminus \{u\}) \le n(n - 1)/4$,
and $(G \setminus \{u\})ᶜ$ is $(n / 8)$-close to bipartite, then $Gᶜ$ is $((n + 1) / 8)$-close to
bipartite. -/
theorem lem_almost_bip_step_of_n_four
    (h_n_four : NFourHyp) {n : ℕ} (hn : 22 ≤ n)
    (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1))
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    (hH : fpack (deleteVertex G u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4)
    (hbip : @IsCloseToBipartite (Fin n) _ _ (deleteVertex G u)ᶜ (Classical.decRel _) ((n : ℝ) / 8)) :
    @IsCloseToBipartite (Fin (n + 1)) _ _ Gᶜ (Classical.decRel _) (((n : ℝ) + 1) / 8) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let H := deleteVertex G u
  obtain ⟨X₀, hk₀⟩ := hbip
  have hdec_eq : (bipartiteCutDefect Hᶜ X₀) =
      (@bipartiteCutDefect (Fin n) _ _ Hᶜ (Classical.decRel Hᶜ.Adj) X₀) := by
    congr 1
  have hk₀' : (bipartiteCutDefect Hᶜ X₀ : ℝ) ≤ (n : ℝ) / 8 := by rwa [hdec_eq]
  have hex_X₁ : ∃ X₁ : Finset (Fin n),
      (Finset.univ \ X₁).card ≤ X₁.card ∧
      (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ (n : ℝ) / 8 := by
    by_cases hle : (Finset.univ \ X₀).card ≤ X₀.card
    · exact ⟨X₀, hle, hk₀'⟩
    · refine ⟨Finset.univ \ X₀, ?_, by rwa [bipartiteCutDefect_compl_set]⟩
      have hc : Finset.univ \ (Finset.univ \ X₀) = X₀ := by ext v; simp
      rw [hc]; omega
  obtain ⟨X₁, hX₂_le_X₁, hk⟩ := hex_X₁
  let X₂ := Finset.univ \ X₁
  let k := bipartiteCutDefect Hᶜ X₁
  let k₁ := (graphEdgesIn Hᶜ X₁).card
  let k₂ := (graphEdgesIn Hᶜ X₂).card
  let B₁ := X₁.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  let B₂ := X₂.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hdisj_B : Disjoint B₁ B₂ := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_X
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ, hcard] at h; change X₂.card + X₁.card = n at h; omega
  have hk_eq : k₁ + k₂ = k := (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  obtain ⟨_, hk4_1, hk4_2, h7_1, h7_2⟩ :=
    prop_min_four_applicable h_n_four H (by rw [hcard]; omega)
      (by rwa [hcard]) X₁ (by rwa [hcard])
  change X₂.card ≤ X₁.card at hX₂_le_X₁
  change k + 4 ≤ X₁.card at hk4_1
  change k + 4 ≤ X₂.card at hk4_2
  change 7 ≤ X₂.card at h7_2
  obtain ⟨M₀, hM₀_sub, hM₀_blue, hM₀_disj, hM₀_card⟩ :=
    claim_full_matching h_n_four hn G u hG hH X₁ hX₂_le_X₁ hk
  let m := min B₁.card B₂.card
  change M₀.card = m at hM₀_card
  have hM₀_cross : IsCrossMatching X₁ X₂ M₀ :=
    ⟨Subset.trans hM₀_sub fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_crossEdges_iff hdisj_B] at he
        rw [mem_crossEdges_iff hdisj_X]
        exact he.elim (fun h ↦ Or.inl ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩)
          (fun h ↦ Or.inr ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩), hM₀_disj⟩
  have hM₀_u : ∀ e ∈ M₀, ∀ i ∈ e, Gᶜ.Adj u (u.succAbove i) := by
    intro e he i hi
    have hcr := hM₀_sub he
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff hdisj_B).mp hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.mem_iff.mp hi with rfl | rfl
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
  have hnu_blue : ((k + m : ℕ) : ℝ) ≤ nuStar Gᶜ := by
    rw [← hM₀_card]
    exact blue_lifting_nuStar_ge h_n_four hn G u hH X₁ hk M₀ hM₀_cross hM₀_blue hM₀_u
  -- Claim 4.4 (`claim:m-small`, `L677–L700`): `m + k ≤ X₂.card - 4`!
  have hm_small : m + k ≤ X₂.card - 4 := by
    by_contra! hgt_m
    let X₁_G := X₁.map u.succAboveEmb
    let X₂_G := X₂.map u.succAboveEmb
    have hred1 : X₁_G.card.choose 2 - (X₁_G.card - 4) ≤ (graphEdgesIn G X₁_G).card := by
      have hcG : X₁_G.card = X₁.card := card_map _
      rw [hcG, card_graphEdgesIn_map_succAbove]
      have htot := card_graphEdgesIn_add_compl H X₁
      change (graphEdgesIn H X₁).card + k₁ = X₁.card.choose 2 at htot
      change X₁.card.choose 2 - (X₁.card - 4) ≤ (graphEdgesIn H X₁).card
      omega
    have hred2 : X₂_G.card.choose 2 - (X₂_G.card - 4) ≤ (graphEdgesIn G X₂_G).card := by
      have hcG : X₂_G.card = X₂.card := card_map _
      rw [hcG, card_graphEdgesIn_map_succAbove]
      have htot := card_graphEdgesIn_add_compl H X₂
      change (graphEdgesIn H X₂).card + k₂ = X₂.card.choose 2 at htot
      change X₂.card.choose 2 - (X₂.card - 4) ≤ (graphEdgesIn H X₂).card
      omega
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) - 2 * ε ≤
          fpack G := by
      intro ε hε
      obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_le, hw₁_wt⟩ :=
        exists_blob_decomposition h_n_four G X₁_G (by rw [card_map]; exact h7_1)
          (graphEdgesIn G X₁_G) (Subset.refl _) hred1 hε
      obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_le, hw₂_wt⟩ :=
        exists_blob_decomposition h_n_four G X₂_G (by rw [card_map]; exact h7_2)
          (graphEdgesIn G X₂_G) (Subset.refl _) hred2 hε
      have hw_red : IsFractionalTrianglePacking G (fun T ↦ w₁ T + w₂ T) := by
        refine isFractionalTrianglePacking_add
          (fun T h ↦ (hw₁_supp T h).2) (fun T h ↦ (hw₂_supp T h).2) (fun e ↦ ?_)
        have hd_e : Disjoint (graphEdgesIn G X₁_G) (graphEdgesIn G X₂_G) :=
          Disjoint.mono inf_le_right inf_le_right
            (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X))
        by_cases he1 : e ∈ graphEdgesIn G X₁_G
        · rw [hw₂_zero e (Finset.disjoint_left.mp hd_e he1), add_zero]; exact hw₁_le e
        · rw [hw₁_zero e he1, zero_add]; exact hw₂_le e
      have hnu_red : fractionalWeight w₁ + fractionalWeight w₂ ≤ nuStar G := by
        rw [← fractionalWeight_add]; exact hw_red.fractionalWeight_le_nuStar
      have h1_R : ((graphEdgesIn G X₁_G).card : ℝ) + (k₁ : ℝ) = (X₁.card.choose 2 : ℝ) := by
        rw [card_graphEdgesIn_map_succAbove]
        exact_mod_cast card_graphEdgesIn_add_compl H X₁
      have h2_R : ((graphEdgesIn G X₂_G).card : ℝ) + (k₂ : ℝ) = (X₂.card.choose 2 : ℝ) := by
        rw [card_graphEdgesIn_map_succAbove]
        exact_mod_cast card_graphEdgesIn_add_compl H X₂
      have hk_R : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      have hnu_b_R : (k : ℝ) + (m : ℝ) ≤ nuStar Gᶜ := by exact_mod_cast hnu_blue
      unfold fpack
      linarith only [hw₁_wt, hw₂_wt, hnu_red, hnu_b_R, h1_R, h2_R, hk_R]
    have hpack_ge :
        (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) ≤ fpack G := by
      by_contra! hgt
      let δ := ((X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) -
        fpack G) / 4
      have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
      dsimp only [δ] at hle; linarith only [hle, hgt]
    have hch := add_choose_two_eq_sq_diff hsum_X
    have hnR : (22 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsumR : (X₁.card : ℝ) + (X₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_X
    have hmk_R : (X₂.card : ℝ) - 3 ≤ (m : ℝ) + (k : ℝ) := by
      have hc := Nat.cast_le (α := ℝ).mpr (show X₂.card ≤ m + k + 3 by omega)
      push_cast at hc; linarith only [hc]
    have hsq_32 : 0 ≤ (((X₁.card : ℝ) - (X₂.card : ℝ)) / 2 - 3 / 2) ^ 2 := sq_nonneg _
    change (k : ℝ) ≤ (n : ℝ) / 8 at hk
    nlinarith only [hpack_ge, hG, hch, hnR, hsumR, hmk_R, hk, hsq_32]
  -- Adjoin `u` to the side attaining `m = min B₁.card B₂.card` (`L671` & `L702–L709`)!
  let X₁' : Finset (Fin (n + 1)) :=
    if B₁.card ≤ B₂.card then insert u (X₁.map u.succAboveEmb) else X₁.map u.succAboveEmb
  let X₂' : Finset (Fin (n + 1)) := Finset.univ \ X₁'
  have hX₂'_eq : X₂' =
      if B₁.card ≤ B₂.card then X₂.map u.succAboveEmb else insert u (X₂.map u.succAboveEmb) := by
    have hpart_univ : ∀ v : Fin (n + 1),
        v = u ∨ v ∈ X₁.map u.succAboveEmb ∨ v ∈ X₂.map u.succAboveEmb := by
      intro v
      by_cases hvu : v = u
      · exact Or.inl hvu
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hvu
        by_cases hi : i ∈ X₁
        · exact Or.inr (Or.inl (mem_map_of_mem _ hi))
        · exact Or.inr (Or.inr (mem_map_of_mem _ (mem_sdiff.mpr ⟨mem_univ i, hi⟩)))
    have hd12 : Disjoint (X₁.map u.succAboveEmb) (X₂.map u.succAboveEmb) :=
      Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X
    dsimp only [X₂', X₁']
    by_cases hB : B₁.card ≤ B₂.card
    · simp only [hB, ↓reduceIte]
      ext v; simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro ⟨hnu, hn1⟩
        exact ((hpart_univ v).resolve_left hnu).resolve_left hn1
      · intro hv2
        exact ⟨fun h ↦ notMem_map_succAbove u X₂ (h ▸ hv2),
          fun hv1 ↦ Finset.disjoint_right.mp hd12 hv2 hv1⟩
    · simp only [hB, ↓reduceIte]
      ext v; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
      constructor
      · intro hn1
        rcases hpart_univ v with hvu | hv1 | hv2
        · exact Or.inl hvu
        · exact False.elim (hn1 hv1)
        · exact Or.inr hv2
      · rintro (hvu | hv2)
        · rw [hvu]; exact notMem_map_succAbove u X₁
        · exact Finset.disjoint_right.mp hd12 hv2
  have hcards_blue :
      (graphEdgesIn Gᶜ X₁').card + (graphEdgesIn Gᶜ X₂').card = k + m ∧
      7 ≤ X₁'.card ∧ 7 ≤ X₂'.card ∧
      X₂.card ≤ X₁'.card ∧ X₂.card ≤ X₂'.card := by
    rw [hX₂'_eq]; dsimp only [X₁']
    by_cases hB : B₁.card ≤ B₂.card
    · simp only [hB, ↓reduceIte]
      have hm_B1 : m = B₁.card := Nat.min_eq_left hB
      rw [card_graphEdgesIn_insert_map_succAbove, card_graphEdgesIn_map_succAbove,
        card_insert_of_notMem (notMem_map_succAbove u X₁), card_map, card_map]
      simp_rw [deleteVertex_compl]
      refine ⟨?_, by omega, h7_2, by omega, le_rfl⟩
      change k₁ + B₁.card + k₂ = k + m
      omega
    · simp only [hB, ↓reduceIte]
      have hm_B2 : m = B₂.card := Nat.min_eq_right (by omega)
      rw [card_graphEdgesIn_map_succAbove, card_graphEdgesIn_insert_map_succAbove,
        card_insert_of_notMem (notMem_map_succAbove u X₂), card_map, card_map]
      simp_rw [deleteVertex_compl]
      refine ⟨?_, h7_1, by omega, hX₂_le_X₁, by omega⟩
      change k₁ + (k₂ + B₂.card) = k + m
      omega
  have hdefect_X₁' : bipartiteCutDefect Gᶜ X₁' = k + m := by
    rw [bipartiteCutDefect_eq_add_graphEdgesIn]
    exact hcards_blue.1
  have hsum_X' : X₁'.card + X₂'.card = n + 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁')
    rw [Finset.card_univ, Fintype.card_fin] at h
    change X₂'.card + X₁'.card = n + 1 at h; omega
  have hred1' : X₁'.card.choose 2 - (X₁'.card - 4) ≤ (graphEdgesIn G X₁').card := by
    have htot := card_graphEdgesIn_add_compl G X₁'
    have := hcards_blue.1; have := hcards_blue.2.2.2.1; omega
  have hred2' : X₂'.card.choose 2 - (X₂'.card - 4) ≤ (graphEdgesIn G X₂').card := by
    have htot := card_graphEdgesIn_add_compl G X₂'
    have := hcards_blue.1; have := hcards_blue.2.2.2.2; omega
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (X₁'.card.choose 2 : ℝ) + (X₂'.card.choose 2 : ℝ) + 2 * ((k + m : ℕ) : ℝ) - 2 * ε ≤
        fpack G := by
    intro ε hε
    obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_le, hw₁_wt⟩ :=
      exists_blob_decomposition h_n_four G X₁' hcards_blue.2.1
        (graphEdgesIn G X₁') (Subset.refl _) hred1' hε
    obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_le, hw₂_wt⟩ :=
      exists_blob_decomposition h_n_four G X₂' hcards_blue.2.2.1
        (graphEdgesIn G X₂') (Subset.refl _) hred2' hε
    have hw_red : IsFractionalTrianglePacking G (fun T ↦ w₁ T + w₂ T) := by
      refine isFractionalTrianglePacking_add
        (fun T h ↦ (hw₁_supp T h).2) (fun T h ↦ (hw₂_supp T h).2) (fun e ↦ ?_)
      have hd_e : Disjoint (graphEdgesIn G X₁') (graphEdgesIn G X₂') :=
        Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges disjoint_sdiff_self_right)
      by_cases he1 : e ∈ graphEdgesIn G X₁'
      · rw [hw₂_zero e (Finset.disjoint_left.mp hd_e he1), add_zero]; exact hw₁_le e
      · rw [hw₁_zero e he1, zero_add]; exact hw₂_le e
    have hnu_red : fractionalWeight w₁ + fractionalWeight w₂ ≤ nuStar G := by
      rw [← fractionalWeight_add]; exact hw_red.fractionalWeight_le_nuStar
    have htot1 : ((graphEdgesIn G X₁').card : ℝ) + ((graphEdgesIn Gᶜ X₁').card : ℝ) =
        (X₁'.card.choose 2 : ℝ) := by exact_mod_cast card_graphEdgesIn_add_compl G X₁'
    have htot2 : ((graphEdgesIn G X₂').card : ℝ) + ((graphEdgesIn Gᶜ X₂').card : ℝ) =
        (X₂'.card.choose 2 : ℝ) := by exact_mod_cast card_graphEdgesIn_add_compl G X₂'
    have hkm_R : ((graphEdgesIn Gᶜ X₁').card : ℝ) + ((graphEdgesIn Gᶜ X₂').card : ℝ) =
        ((k + m : ℕ) : ℝ) := by exact_mod_cast hcards_blue.1
    unfold fpack
    linarith only [hw₁_wt, hw₂_wt, hnu_red, hnu_blue, htot1, htot2, hkm_R]
  have hpack_ge :
      (X₁'.card.choose 2 : ℝ) + (X₂'.card.choose 2 : ℝ) + 2 * ((k + m : ℕ) : ℝ) ≤ fpack G := by
    by_contra! hgt
    let δ := ((X₁'.card.choose 2 : ℝ) + (X₂'.card.choose 2 : ℝ) + 2 * ((k + m : ℕ) : ℝ) -
      fpack G) / 4
    have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
    dsimp only [δ] at hle; linarith only [hle, hgt]
  have hch' := add_choose_two_eq_sq_diff hsum_X'
  rw [Nat.cast_add, Nat.cast_one] at hch'
  have hsq0 : 0 ≤ ((X₁'.card : ℝ) - (X₂'.card : ℝ)) ^ 2 := sq_nonneg _
  have hkm_bound : ((k + m : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 8 := by
    nlinarith only [hpack_ge, hG, hch', hsq0]
  refine ⟨X₁', ?_⟩
  have hdec_G : (@bipartiteCutDefect (Fin (n + 1)) _ _ Gᶜ (Classical.decRel Gᶜ.Adj) X₁') =
      bipartiteCutDefect Gᶜ X₁' := by
    congr 1
  rw [hdec_G, hdefect_X₁']
  exact hkm_bound

end AlmostBipMainTheorems

end Erdos76
