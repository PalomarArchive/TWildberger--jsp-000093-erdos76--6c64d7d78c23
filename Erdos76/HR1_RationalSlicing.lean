module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.CastCard

/-!
# Pillar A.1 (`HR1_RationalSlicing.lean`): Regularity Edge Accounting & Quantitative Triple Counts

Quantitative Szemerédi-regularity counting foundations for Haxell–Rödl ($K_3$):
1. `card_sdiff_regularityReduced_le`: decoupled regularity-reduced edge loss bound.
2. `fractionalWeight_sub_subgraph_le`: fractional triangle packing loss on dropped edges.
3. `card_badCodegPairs_le`: upper bound $3 \varepsilon_0 |U| |V|$ on high-codegree pairs.
4. `card_goodRegOrderedTriples_ge`: lower bound $(d_{UV} d_{UW} d_{VW} - 14 \varepsilon_0)|U||V||W|$
   on ordered triangles whose three edges are all codegree-regular.

Proved unconditionally (zero proof holes).
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped NNReal BigOperators Classical

namespace Erdos76

section RegularityAccounting

lemma unreduced_edges_subset_general {α : Type*} [DecidableEq α] {A : Finset α}
    (P : Finpartition A) (G : SimpleGraph α) [DecidableRel G.Adj] (ε₀ d_min : ℝ) :
    (A ×ˢ A).filter (fun (x, y) ↦ G.Adj x y ∧ ¬ (G.regularityReduced P ε₀ d_min).Adj x y) ⊆
      (P.nonUniforms G ε₀).biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G d_min).biUnion fun (U, V) ↦ G.interedges U V := by
  rintro ⟨x, y⟩ hxy
  simp only [mem_filter, mem_product, regularityReduced_adj, not_and, not_exists] at hxy
  obtain ⟨⟨hxA, hyA⟩, hadj, hnot⟩ := hxy
  replace hnot := hnot hadj
  obtain ⟨U, hU, hxU⟩ := P.exists_mem hxA
  obtain ⟨V, hV, hyV⟩ := P.exists_mem hyA
  simp only [mem_union, mem_biUnion, Prod.exists, mem_product, mem_offDiag,
    P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inl (Or.inr ⟨U, hU, hxU, hyV, G.ne_of_adj hadj⟩)
  · by_cases hunif : G.IsUniform ε₀ U V
    · refine Or.inr ⟨U, V, ⟨hU, hV, hUV, ?_⟩, hxU, hyV, hadj⟩
      by_contra! hd
      exact hnot U hU V hV hxU hyV hUV hunif hd
    · exact Or.inl (Or.inl ⟨U, V, ⟨hU, hV, hUV, hunif⟩, hxU, hyV⟩)

/-- Decoupled bound on edges lost when passing from `G` to `G.regularityReduced P ε₀ d_min`. -/
theorem card_sdiff_regularityReduced_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (P : Finpartition (univ : Finset α))
    (hP : P.IsEquipartition) {ε₀ d_min : ℝ} (hε₀ : 0 < ε₀) (hd : 0 < d_min)
    (hPε : P.IsUniform G ε₀) (hP' : 4 / d_min ≤ (P.parts.card : ℝ)) :
    ((G.edgeFinset \ (G.regularityReduced P ε₀ d_min).edgeFinset).card : ℝ) ≤
      (2 * ε₀ + (9 / 4) * d_min) * (Fintype.card α : ℝ) ^ 2 := by
  let G_red := G.regularityReduced P ε₀ d_min
  have hsub : G_red.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    induction e using Sym2.ind with | _ u v => rw [mem_edgeFinset] at he ⊢; exact regularityReduced_le he
  let A := (P.nonUniforms G ε₀).biUnion fun (U, V) ↦ U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G d_min).biUnion fun (U, V) ↦ G.interedges U V
  have h2 : 2 * ((G.edgeFinset \ G_red.edgeFinset).card : ℝ) ≤
      (4 * ε₀ + (9 / 2) * d_min) * (Fintype.card α : ℝ) ^ 2 := by
    calc 2 * ((G.edgeFinset \ G_red.edgeFinset).card : ℝ)
      _ = 2 * ((G.edgeFinset.card : ℝ) - (G_red.edgeFinset.card : ℝ)) := by rw [Finset.cast_card_sdiff hsub]
      _ = (((univ ×ˢ univ).filter fun (x, y) ↦ G.Adj x y ∧ ¬ G_red.Adj x y).card : ℝ) := by
          rw [univ_product_univ, mul_sub, filter_and_not, Finset.cast_card_sdiff]
          · norm_cast; rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
          · exact Finset.monotone_filter_right _ fun _ _ hxy ↦ regularityReduced_le hxy
      _ ≤ ((A ∪ B ∪ C).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (unreduced_edges_subset_general P G ε₀ d_min))
      _ ≤ (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by
          exact_mod_cast (Finset.card_union_le (A ∪ B) C).trans
            (Nat.add_le_add_right (Finset.card_union_le A B) C.card)
      _ ≤ 4 * ε₀ * (Fintype.card α : ℝ) ^ 2 + (d_min / 2) * (Fintype.card α : ℝ) ^ 2 +
            4 * d_min * (Fintype.card α : ℝ) ^ 2 := by
          have hA := hP.sum_nonUniforms_lt univ_nonempty hε₀ hPε
          have hB := hP.card_biUnion_offDiag_le hd hP'
          have hC := hP.card_interedges_sparsePairs_le (G := G) (ε := d_min) hd.le
          rw [Finset.card_univ] at hA hB hC; linarith
      _ = (4 * ε₀ + (9 / 2) * d_min) * (Fintype.card α : ℝ) ^ 2 := by ring
  linarith

/-- Fractional weight outside `G'.cliqueFinset 3` is at most `#(G.edgeFinset \ G'.edgeFinset)`. -/
theorem fractionalWeight_sub_subgraph_le {α : Type*} [Fintype α] [DecidableEq α]
    {G G' : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {w : Finset α → ℝ≥0} (hw : IsFractionalTrianglePacking G w) :
    fractionalWeight w - (∑ T ∈ G'.cliqueFinset 3, (w T : ℝ)) ≤
      ((G.edgeFinset \ G'.edgeFinset).card : ℝ) := by
  let E_drop := G.edgeFinset \ G'.edgeFinset
  let T_drop := (Finset.univ : Finset (Finset α)).filter (fun T ↦ T ∉ G'.cliqueFinset 3)
  have hsplit : fractionalWeight w - (∑ T ∈ G'.cliqueFinset 3, (w T : ℝ)) = ∑ T ∈ T_drop, (w T : ℝ) := by
    unfold fractionalWeight
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T ↦ T ∈ G'.cliqueFinset 3)]
    rw [show (Finset.univ : Finset (Finset α)).filter (fun T ↦ T ∈ G'.cliqueFinset 3) =
      G'.cliqueFinset 3 by ext T; simp]; ring
  rw [hsplit]
  have hterm : ∀ T ∈ T_drop, (w T : ℝ) ≤ ∑ e ∈ E_drop, (if e ∈ triangleEdges T then (w T : ℝ) else 0) := by
    intro T hT
    by_cases hw0 : w T = 0
    · simp [hw0]
    · have hclG : G.IsNClique 3 T := hw.1 T hw0
      have hnotG' : ¬ G'.IsNClique 3 T := by simpa [T_drop, mem_filter, mem_cliqueFinset_iff] using hT
      have hnotCl : ¬ G'.IsClique T := fun hcl ↦ hnotG' ⟨hcl, hclG.card_eq⟩
      simp only [SimpleGraph.IsClique, Set.Pairwise, mem_coe, not_forall] at hnotCl
      obtain ⟨u, hu, v, hv, huv, hnotAdj⟩ := hnotCl
      have he_mem : s(u, v) ∈ E_drop := mem_sdiff.mpr
        ⟨mem_edgeFinset.mpr (hclG.isClique hu hv huv), by rw [mem_edgeFinset]; exact hnotAdj⟩
      simpa [mem_triangleEdges_iff.mpr ⟨huv, hu, hv⟩] using Finset.single_le_sum
        (f := fun e ↦ if e ∈ triangleEdges T then (w T : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) he_mem
  calc
    ∑ T ∈ T_drop, (w T : ℝ)
      ≤ ∑ T ∈ T_drop, ∑ e ∈ E_drop, (if e ∈ triangleEdges T then (w T : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ e ∈ E_drop, ∑ T ∈ T_drop, (if e ∈ triangleEdges T then (w T : ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ e ∈ E_drop, (edgeLoad w e : ℝ) := Finset.sum_le_sum fun e _ ↦ by
        unfold edgeLoad; rw [NNReal.coe_sum]
        dsimp only [T_drop]
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun T _ ↦ ?_
        split_ifs <;> linarith [NNReal.coe_nonneg (w T)]
    _ ≤ ∑ _e ∈ E_drop, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ NNReal.coe_le_coe.mpr (hw.2 e)
    _ = (E_drop.card : ℝ) := by simp

end RegularityAccounting

section QuantitativeRegularTriples

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

lemma card_interedges_eq_sum (s t : Finset α) :
    (G.interedges s t).card = ∑ u ∈ s, (t.filter (G.Adj u)).card := by
  have hEq : G.interedges s t =
      s.biUnion (fun u ↦ (t.filter (G.Adj u)).image (fun v ↦ (u, v))) := by
    ext ⟨x, y⟩; simp [SimpleGraph.mem_interedges_iff, and_assoc]
  rw [hEq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun u _ ↦ Finset.card_image_of_injective _ (Prod.mk_right_injective u)
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro _ hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
    obtain ⟨_, _, heq⟩ := mem_image.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm

noncomputable def lowDegVertices (ε₀ : ℝ) (U V : Finset α) : Finset α :=
  U.filter fun u ↦ ((V.filter (G.Adj u)).card : ℝ) < ((G.edgeDensity U V : ℝ) - ε₀) * (V.card : ℝ)

noncomputable def highDegVertices (ε₀ : ℝ) (U V : Finset α) : Finset α :=
  U.filter fun u ↦ ((G.edgeDensity U V : ℝ) + ε₀) * (V.card : ℝ) < ((V.filter (G.Adj u)).card : ℝ)

omit [DecidableEq α] in
lemma nonempty_of_two_mul_le_edgeDensity {ε₀ : ℝ} {U V : Finset α}
    (hε₀ : 0 < ε₀) (hd : 2 * ε₀ ≤ (G.edgeDensity U V : ℝ)) :
    U.Nonempty ∧ V.Nonempty ∧ ε₀ ≤ 1 := by
  have hd_pos : 0 < (G.edgeDensity U V : ℝ) := by linarith
  have hle1 : (G.edgeDensity U V : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one U V
  refine ⟨Finset.nonempty_iff_ne_empty.mpr fun hU ↦ ?_,
    Finset.nonempty_iff_ne_empty.mpr fun hV ↦ ?_, by linarith⟩
  · rw [hU, G.edgeDensity_empty_left, Rat.cast_zero] at hd_pos; exact lt_irrefl 0 hd_pos
  · rw [hV, G.edgeDensity_empty_right, Rat.cast_zero] at hd_pos; exact lt_irrefl 0 hd_pos

lemma card_lowDegVertices_le {ε₀ : ℝ} {U V : Finset α}
    (hd : 2 * ε₀ ≤ (G.edgeDensity U V : ℝ)) (hunif : G.IsUniform ε₀ U V) :
    ((lowDegVertices G ε₀ U V).card : ℝ) ≤ (U.card : ℝ) * ε₀ := by
  obtain ⟨_, hVne, hε1⟩ := nonempty_of_two_mul_le_edgeDensity G hunif.pos hd
  let S := lowDegVertices G ε₀ U V
  by_contra! hgt
  have hSne : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hunif.pos.le) hgt
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVne.card_pos
  have hsum : ((G.interedges S V).card : ℝ) ≤ (S.card : ℝ) * (((G.edgeDensity U V : ℝ) - ε₀) * (V.card : ℝ)) := by
    rw [card_interedges_eq_sum, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu ↦ ((mem_filter.mp hu).2).le
  have hdens : (G.edgeDensity S V : ℝ) ≤ (G.edgeDensity U V : ℝ) - ε₀ := by
    rw [G.edgeDensity_def S V]; push_cast; rw [div_le_iff₀ (mul_pos hSne hVpos)]; linarith
  have hub := hunif (filter_subset _ U) Subset.rfl hgt.le (mul_le_of_le_one_right (Nat.cast_nonneg _) hε1)
  dsimp only [S, lowDegVertices] at hdens
  rw [abs_sub_lt_iff] at hub; linarith

lemma card_highDegVertices_le {ε₀ : ℝ} {U V : Finset α}
    (hd : 2 * ε₀ ≤ (G.edgeDensity U V : ℝ)) (hunif : G.IsUniform ε₀ U V) :
    ((highDegVertices G ε₀ U V).card : ℝ) ≤ (U.card : ℝ) * ε₀ := by
  obtain ⟨_, hVne, hε1⟩ := nonempty_of_two_mul_le_edgeDensity G hunif.pos hd
  let S := highDegVertices G ε₀ U V
  by_contra! hgt
  have hSne : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hunif.pos.le) hgt
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVne.card_pos
  have hsum : (S.card : ℝ) * (((G.edgeDensity U V : ℝ) + ε₀) * (V.card : ℝ)) ≤ ((G.interedges S V).card : ℝ) := by
    rw [card_interedges_eq_sum, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u hu ↦ ((mem_filter.mp hu).2).le
  have hdens : (G.edgeDensity U V : ℝ) + ε₀ ≤ (G.edgeDensity S V : ℝ) := by
    rw [G.edgeDensity_def S V]; push_cast; rw [le_div_iff₀ (mul_pos hSne hVpos)]; linarith
  have hub := hunif (filter_subset _ U) Subset.rfl hgt.le (mul_le_of_le_one_right (Nat.cast_nonneg _) hε1)
  dsimp only [S, highDegVertices] at hdens
  rw [abs_sub_lt_iff] at hub; linarith

/-- Pair `(u, v) ∈ U × V` has regular upper codegree into `W`. Symmetric in `(U, u)` and `(V, v)`. -/
def isGoodCodegPair (ε₀ : ℝ) (U V W : Finset α) (u v : α) : Prop :=
  ((W.filter (fun w ↦ G.Adj u w ∧ G.Adj v w)).card : ℝ) ≤
    ((G.edgeDensity U W : ℝ) * (G.edgeDensity V W : ℝ) + 3 * ε₀) * (W.card : ℝ)

omit [DecidableEq α] in
lemma isGoodCodegPair_symm {ε₀ : ℝ} {U V W : Finset α} {u v : α}
    (h : isGoodCodegPair G ε₀ U V W u v) : isGoodCodegPair G ε₀ V U W v u := by
  unfold isGoodCodegPair at h ⊢
  rw [Finset.filter_congr (fun _ _ ↦ and_comm), mul_comm (G.edgeDensity V W : ℝ)]
  exact h

noncomputable def badCodegPairs (ε₀ : ℝ) (U V W : Finset α) : Finset (α × α) :=
  (U ×ˢ V).filter fun uv ↦ ¬ isGoodCodegPair G ε₀ U V W uv.1 uv.2

/-- At most `3 ε₀ |U| |V|` pairs in `U ×ˢ V` violate `isGoodCodegPair`. -/
theorem card_badCodegPairs_le {ε₀ : ℝ} {U V W : Finset α}
    (hdUW : 2 * ε₀ ≤ (G.edgeDensity U W : ℝ)) (huUW : G.IsUniform ε₀ U W)
    (hdVW : 2 * ε₀ ≤ (G.edgeDensity V W : ℝ)) (huVW : G.IsUniform ε₀ V W) :
    ((badCodegPairs G ε₀ U V W).card : ℝ) ≤ 3 * ε₀ * (U.card : ℝ) * (V.card : ℝ) := by
  obtain ⟨_, hWne, hε1⟩ := nonempty_of_two_mul_le_edgeDensity G huUW.pos hdUW
  have hε0 : 0 < ε₀ := huUW.pos
  have hdUW1 : (G.edgeDensity U W : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one U W
  have hdVW1 : (G.edgeDensity V W : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one V W
  let U_bad := lowDegVertices G ε₀ U W ∪ highDegVertices G ε₀ U W
  have hU_bad : (U_bad.card : ℝ) ≤ 2 * ε₀ * (U.card : ℝ) := by
    have hu : (U_bad.card : ℝ) ≤
        ((lowDegVertices G ε₀ U W).card : ℝ) + ((highDegVertices G ε₀ U W).card : ℝ) :=
      mod_cast Finset.card_union_le _ _
    linarith [card_lowDegVertices_le G hdUW huUW, card_highDegVertices_le G hdUW huUW]
  let V_bad : α → Finset α := fun u ↦ V.filter fun v ↦ ¬ isGoodCodegPair G ε₀ U V W u v
  have hV_bad : ∀ u ∈ U \ U_bad, ((V_bad u).card : ℝ) ≤ (V.card : ℝ) * ε₀ := by
    intro u hu
    simp only [U_bad, mem_sdiff, mem_union, not_or, lowDegVertices, highDegVertices,
      mem_filter, not_and, not_lt] at hu
    let W_u := W.filter (G.Adj u)
    have hlow : ((G.edgeDensity U W : ℝ) - ε₀) * (W.card : ℝ) ≤ (W_u.card : ℝ) := hu.2.1 hu.1
    have hhigh : (W_u.card : ℝ) ≤ ((G.edgeDensity U W : ℝ) + ε₀) * (W.card : ℝ) := hu.2.2 hu.1
    have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
    have hWu_ge : (W.card : ℝ) * ε₀ ≤ (W_u.card : ℝ) := by nlinarith
    by_contra! hVgt
    have hWupos : (0 : ℝ) < (W_u.card : ℝ) := lt_of_lt_of_le (mul_pos hWpos hε0) hWu_ge
    have hVbpos : (0 : ℝ) < ((V_bad u).card : ℝ) := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hε0.le) hVgt
    have hVWnn : (0 : ℝ) ≤ (G.edgeDensity V W : ℝ) := mod_cast G.edgeDensity_nonneg V W
    have hprod_le : ((G.edgeDensity V W : ℝ) + ε₀) * (W_u.card : ℝ) ≤
        ((G.edgeDensity U W : ℝ) * (G.edgeDensity V W : ℝ) + 3 * ε₀) * (W.card : ℝ) := by
      have h1 : ((G.edgeDensity V W : ℝ) + ε₀) * (W_u.card : ℝ) ≤
          (((G.edgeDensity V W : ℝ) + ε₀) * ((G.edgeDensity U W : ℝ) + ε₀)) * (W.card : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hhigh (by linarith : 0 ≤ (G.edgeDensity V W : ℝ) + ε₀)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) hWpos.le)
    have hsum : ((V_bad u).card : ℝ) * (((G.edgeDensity V W : ℝ) + ε₀) * (W_u.card : ℝ)) ≤
        ((G.interedges (V_bad u) W_u).card : ℝ) := by
      rw [card_interedges_eq_sum, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hnot : ¬ isGoodCodegPair G ε₀ U V W u v := (mem_filter.mp hv).2
      unfold isGoodCodegPair at hnot; rw [not_le] at hnot
      rw [show W_u.filter (G.Adj v) = W.filter (fun w ↦ G.Adj u w ∧ G.Adj v w) by ext w; simp [W_u, and_assoc]]
      exact hprod_le.trans hnot.le
    have hdens : (G.edgeDensity V W : ℝ) + ε₀ ≤ (G.edgeDensity (V_bad u) W_u : ℝ) := by
      rw [G.edgeDensity_def (V_bad u) W_u]; push_cast; rw [le_div_iff₀ (mul_pos hVbpos hWupos)]; linarith
    have hub := huVW (filter_subset _ V) (filter_subset _ W) hVgt.le hWu_ge
    dsimp only [V_bad, W_u] at hdens
    rw [abs_sub_lt_iff] at hub; linarith
  have hsub : badCodegPairs G ε₀ U V W ⊆
      (U_bad ×ˢ V) ∪ (U \ U_bad).biUnion (fun u ↦ ({u} : Finset α) ×ˢ V_bad u) := by
    rintro ⟨u, v⟩ huv
    simp only [badCodegPairs, mem_filter, mem_product] at huv
    simp only [mem_union, mem_product, mem_biUnion, mem_singleton]
    exact if hub : u ∈ U_bad then Or.inl ⟨hub, huv.1.2⟩
      else Or.inr ⟨u, mem_sdiff.mpr ⟨huv.1.1, hub⟩, rfl, mem_filter.mpr ⟨huv.1.2, huv.2⟩⟩
  have hcard1 : ((badCodegPairs G ε₀ U V W).card : ℝ) ≤ (U_bad.card : ℝ) * (V.card : ℝ) +
      (((U \ U_bad).biUnion (fun u ↦ ({u} : Finset α) ×ˢ V_bad u)).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_product] at h1; exact_mod_cast h1
  have hcard2 : (((U \ U_bad).biUnion (fun u ↦ ({u} : Finset α) ×ˢ V_bad u)).card : ℝ) ≤
      (U.card : ℝ) * ((V.card : ℝ) * ε₀) := by
    have hbi : (((U \ U_bad).biUnion (fun u ↦ ({u} : Finset α) ×ˢ V_bad u)).card : ℝ) ≤
        ∑ u ∈ U \ U_bad, ((({u} : Finset α) ×ˢ V_bad u).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ?_
    simp only [Finset.card_product, Finset.card_singleton, one_mul]
    refine (Finset.sum_le_sum hV_bad).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsub_card : ((U \ U_bad).card : ℝ) ≤ (U.card : ℝ) := by
      exact_mod_cast Finset.card_le_card sdiff_subset
    exact mul_le_mul_of_nonneg_right hsub_card (mul_nonneg (Nat.cast_nonneg _) hε0.le)
  have hVnn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Quantitative Triangle Counting Lemma retaining actual edge densities `(d_{UV} - ε₀)` etc. -/
theorem quantitative_triangle_counting_triples {ε₀ : ℝ} {U V W : Finset α}
    (hdUV : 2 * ε₀ ≤ (G.edgeDensity U V : ℝ)) (huUV : G.IsUniform ε₀ U V)
    (hdUW : 2 * ε₀ ≤ (G.edgeDensity U W : ℝ)) (huUW : G.IsUniform ε₀ U W)
    (hdVW : 2 * ε₀ ≤ (G.edgeDensity V W : ℝ)) (huVW : G.IsUniform ε₀ V W) :
    (1 - 2 * ε₀) * ((G.edgeDensity U V : ℝ) - ε₀) * ((G.edgeDensity U W : ℝ) - ε₀) *
        ((G.edgeDensity V W : ℝ) - ε₀) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) ≤
      (((U ×ˢ V ×ˢ W).filter fun (a, b, c) ↦ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c).card : ℝ) := by
  have hε0 : 0 < ε₀ := huUV.pos
  obtain ⟨_, hVne, _⟩ := nonempty_of_two_mul_le_edgeDensity G huUV.pos hdUV
  obtain ⟨_, hWne, _⟩ := nonempty_of_two_mul_le_edgeDensity G huUW.pos hdUW
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVne.card_pos
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
  let U_good := U \ (lowDegVertices G ε₀ U V ∪ lowDegVertices G ε₀ U W)
  have hU_good_card : (1 - 2 * ε₀) * (U.card : ℝ) ≤ (U_good.card : ℝ) := by
    have hsub : lowDegVertices G ε₀ U V ∪ lowDegVertices G ε₀ U W ⊆ U :=
      union_subset (filter_subset _ U) (filter_subset _ U)
    have hun : ((lowDegVertices G ε₀ U V ∪ lowDegVertices G ε₀ U W).card : ℝ) ≤
        ((lowDegVertices G ε₀ U V).card : ℝ) + ((lowDegVertices G ε₀ U W).card : ℝ) :=
      mod_cast Finset.card_union_le _ _
    linarith [card_lowDegVertices_le G hdUV huUV, card_lowDegVertices_le G hdUW huUW,
      Finset.cast_card_sdiff (R := ℝ) hsub]
  let fib : α → Finset (α × α × α) := fun a ↦
    (G.interedges (V.filter (G.Adj a)) (W.filter (G.Adj a))).image (fun yz ↦ (a, yz))
  have hsub_tri : U_good.biUnion fib ⊆
      (U ×ˢ V ×ˢ W).filter fun (a, b, c) ↦ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
    rintro ⟨a, b, c⟩ hmem
    simp only [fib, mem_biUnion, mem_image, Prod.exists, SimpleGraph.mem_interedges_iff,
      mem_filter, mem_product] at hmem ⊢
    obtain ⟨a', ha', b', c', ⟨⟨hbV, hab⟩, ⟨hcW, hac⟩, hbc⟩, heq⟩ := hmem
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    exact ⟨⟨(mem_sdiff.mp ha').1, hbV, hcW⟩, hab, hac, hbc⟩
  have hdisj : (U_good : Set α).PairwiseDisjoint fib := fun a₁ _ a₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁; obtain ⟨_, _, heq⟩ := mem_image.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm
  let K := ((G.edgeDensity U V : ℝ) - ε₀) * ((G.edgeDensity U W : ℝ) - ε₀) *
    ((G.edgeDensity V W : ℝ) - ε₀) * (V.card : ℝ) * (W.card : ℝ)
  have hfib_ge : ∀ a ∈ U_good, K ≤ ((fib a).card : ℝ) := by
    intro a ha
    simp only [U_good, mem_sdiff, mem_union, not_or, lowDegVertices, mem_filter, not_and, not_lt] at ha
    let V_a := V.filter (G.Adj a); let W_a := W.filter (G.Adj a)
    have hVa : ((G.edgeDensity U V : ℝ) - ε₀) * (V.card : ℝ) ≤ (V_a.card : ℝ) := ha.2.1 ha.1
    have hWa : ((G.edgeDensity U W : ℝ) - ε₀) * (W.card : ℝ) ≤ (W_a.card : ℝ) := ha.2.2 ha.1
    have hVa_eps : (V.card : ℝ) * ε₀ ≤ (V_a.card : ℝ) := by nlinarith
    have hWa_eps : (W.card : ℝ) * ε₀ ≤ (W_a.card : ℝ) := by nlinarith
    have hVapos : (0 : ℝ) < (V_a.card : ℝ) := lt_of_lt_of_le (mul_pos hVpos hε0) hVa_eps
    have hWapos : (0 : ℝ) < (W_a.card : ℝ) := lt_of_lt_of_le (mul_pos hWpos hε0) hWa_eps
    have hdens : (G.edgeDensity V W : ℝ) - ε₀ ≤ (G.edgeDensity V_a W_a : ℝ) := by
      have hub := huVW (filter_subset _ V) (filter_subset _ W) hVa_eps hWa_eps
      rw [abs_sub_lt_iff] at hub; linarith
    rw [G.edgeDensity_def V_a W_a] at hdens; push_cast at hdens
    rw [le_div_iff₀ (mul_pos hVapos hWapos)] at hdens
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective a)]
    calc K = ((G.edgeDensity V W : ℝ) - ε₀) * (((G.edgeDensity U V : ℝ) - ε₀) * (V.card : ℝ) *
              (((G.edgeDensity U W : ℝ) - ε₀) * (W.card : ℝ))) := by dsimp only [K]; ring
      _ ≤ ((G.edgeDensity V W : ℝ) - ε₀) * ((V_a.card : ℝ) * (W_a.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hVa hWa (by nlinarith) hVapos.le) (by linarith)
      _ ≤ ((G.interedges V_a W_a).card : ℝ) := hdens
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card hsub_tri))
  rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) hVpos.le) hWpos.le <;> linarith
  calc
    (1 - 2 * ε₀) * ((G.edgeDensity U V : ℝ) - ε₀) * ((G.edgeDensity U W : ℝ) - ε₀) *
        ((G.edgeDensity V W : ℝ) - ε₀) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)
      = ((1 - 2 * ε₀) * (U.card : ℝ)) * K := by dsimp only [K]; ring
    _ ≤ (U_good.card : ℝ) * K := mul_le_mul_of_nonneg_right hU_good_card hK_nn
    _ = ∑ _a ∈ U_good, K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ U_good, ((fib a).card : ℝ) := Finset.sum_le_sum hfib_ge

noncomputable def goodRegOrderedTriples (ε₀ : ℝ) (U V W : Finset α) : Finset (α × α × α) :=
  (U ×ˢ V ×ˢ W).filter fun (a, b, c) ↦
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
    isGoodCodegPair G ε₀ U V W a b ∧
    isGoodCodegPair G ε₀ U W V a c ∧
    isGoodCodegPair G ε₀ V W U b c

omit [DecidableEq α] in
lemma card_biUnion_image_le {β γ : Type*} [DecidableEq γ]
    (S : Finset β) (Z : Finset α) (f : β → α → γ) :
    ((S.biUnion fun p ↦ Z.image (f p)).card : ℝ) ≤ (S.card : ℝ) * (Z.card : ℝ) := by
  have hbi : ((S.biUnion fun p ↦ Z.image (f p)).card : ℝ) ≤
      ∑ p ∈ S, ((Z.image (f p)).card : ℝ) := mod_cast Finset.card_biUnion_le
  refine hbi.trans ?_
  calc
    ∑ p ∈ S, ((Z.image (f p)).card : ℝ)
      ≤ ∑ _p ∈ S, (Z.card : ℝ) := Finset.sum_le_sum fun _ _ ↦ mod_cast Finset.card_image_le
    _ = (S.card : ℝ) * (Z.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Lower bound `(d_{UV} d_{UW} d_{VW} - 14 ε₀) |U| |V| |W|` on codegree-regular ordered triangles. -/
theorem card_goodRegOrderedTriples_ge {ε₀ : ℝ} {U V W : Finset α}
    (hdUV : 2 * ε₀ ≤ (G.edgeDensity U V : ℝ)) (huUV : G.IsUniform ε₀ U V)
    (hdUW : 2 * ε₀ ≤ (G.edgeDensity U W : ℝ)) (huUW : G.IsUniform ε₀ U W)
    (hdVW : 2 * ε₀ ≤ (G.edgeDensity V W : ℝ)) (huVW : G.IsUniform ε₀ V W) :
    ((G.edgeDensity U V : ℝ) * (G.edgeDensity U W : ℝ) * (G.edgeDensity V W : ℝ) - 14 * ε₀) *
        (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) ≤
      ((goodRegOrderedTriples G ε₀ U V W).card : ℝ) := by
  let AllT := (U ×ˢ V ×ˢ W).filter fun (a, b, c) ↦ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  let B₁ := (badCodegPairs G ε₀ U V W).biUnion fun p ↦ W.image (fun c ↦ (p.1, p.2, c))
  let B₂ := (badCodegPairs G ε₀ U W V).biUnion fun p ↦ V.image (fun b ↦ (p.1, b, p.2))
  let B₃ := (badCodegPairs G ε₀ V W U).biUnion fun p ↦ U.image (fun a ↦ (a, p.1, p.2))
  have hcov : AllT ⊆ goodRegOrderedTriples G ε₀ U V W ∪ (B₁ ∪ B₂ ∪ B₃) := by
    rintro ⟨a, b, c⟩ hmem
    simp only [AllT, mem_filter, mem_product] at hmem
    by_cases h1 : isGoodCodegPair G ε₀ U V W a b
    · by_cases h2 : isGoodCodegPair G ε₀ U W V a c
      · by_cases h3 : isGoodCodegPair G ε₀ V W U b c
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hmem.1.1,
            mem_product.mpr ⟨hmem.1.2.1, hmem.1.2.2⟩⟩, hmem.2.1, hmem.2.2.1, hmem.2.2.2, h1, h2, h3⟩)
        · exact mem_union_right _ (mem_union_right _ (by
            simp only [B₃, mem_biUnion, mem_image, Prod.exists, badCodegPairs, mem_filter, mem_product]
            exact ⟨b, c, ⟨⟨hmem.1.2.1, hmem.1.2.2⟩, h3⟩, a, hmem.1.1, rfl⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (by
          simp only [B₂, mem_biUnion, mem_image, Prod.exists, badCodegPairs, mem_filter, mem_product]
          exact ⟨a, c, ⟨⟨hmem.1.1, hmem.1.2.2⟩, h2⟩, b, hmem.1.2.1, rfl⟩)))
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (by
        simp only [B₁, mem_biUnion, mem_image, Prod.exists, badCodegPairs, mem_filter, mem_product]
        exact ⟨a, b, ⟨⟨hmem.1.1, hmem.1.2.1⟩, h1⟩, c, hmem.1.2.2, rfl⟩)))
  have hB1 : (B₁.card : ℝ) ≤ 3 * ε₀ * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) :=
    (card_biUnion_image_le (badCodegPairs G ε₀ U V W) W (fun p c ↦ (p.1, p.2, c))).trans
      (mul_le_mul_of_nonneg_right (card_badCodegPairs_le G hdUW huUW hdVW huVW) (Nat.cast_nonneg _))
  have hdWV : 2 * ε₀ ≤ (G.edgeDensity W V : ℝ) := by rwa [G.edgeDensity_comm]
  have hdVU : 2 * ε₀ ≤ (G.edgeDensity V U : ℝ) := by rwa [G.edgeDensity_comm]
  have hdWU : 2 * ε₀ ≤ (G.edgeDensity W U : ℝ) := by rwa [G.edgeDensity_comm]
  have hB2 : (B₂.card : ℝ) ≤ 3 * ε₀ * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by
    have h0 := (card_biUnion_image_le (badCodegPairs G ε₀ U W V) V (fun p b ↦ (p.1, b, p.2))).trans
      (mul_le_mul_of_nonneg_right (card_badCodegPairs_le G hdUV huUV hdWV huVW.symm) (Nat.cast_nonneg _))
    linarith [h0, show 3 * ε₀ * (U.card : ℝ) * (W.card : ℝ) * (V.card : ℝ) =
      3 * ε₀ * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) by ring]
  have hB3 : (B₃.card : ℝ) ≤ 3 * ε₀ * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by
    have h0 := (card_biUnion_image_le (badCodegPairs G ε₀ V W U) U (fun p a ↦ (a, p.1, p.2))).trans
      (mul_le_mul_of_nonneg_right (card_badCodegPairs_le G hdVU huUV.symm hdWU huUW.symm) (Nat.cast_nonneg _))
    linarith [h0, show 3 * ε₀ * (V.card : ℝ) * (W.card : ℝ) * (U.card : ℝ) =
      3 * ε₀ * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) by ring]
  have hAll_le : (AllT.card : ℝ) ≤ ((goodRegOrderedTriples G ε₀ U V W).card : ℝ) +
      (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) := by
    have hnat : AllT.card ≤ (goodRegOrderedTriples G ε₀ U V W).card + ((B₁.card + B₂.card) + B₃.card) :=
      ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le B₁ B₂) _)) _)
    have hc : (AllT.card : ℝ) ≤ (((goodRegOrderedTriples G ε₀ U V W).card + ((B₁.card + B₂.card) + B₃.card) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hc; linarith
  have hAll_ge := quantitative_triangle_counting_triples G hdUV huUV hdUW huUW hdVW huVW
  have hε0 : 0 < ε₀ := huUV.pos
  have hd1 : (G.edgeDensity U V : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one U V
  have hd2 : (G.edgeDensity U W : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one U W
  have hd3 : (G.edgeDensity V W : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one V W
  have hpoly : (G.edgeDensity U V : ℝ) * (G.edgeDensity U W : ℝ) * (G.edgeDensity V W : ℝ) -
      5 * ε₀ ≤ (1 - 2 * ε₀) * ((G.edgeDensity U V : ℝ) - ε₀) *
        ((G.edgeDensity U W : ℝ) - ε₀) * ((G.edgeDensity V W : ℝ) - ε₀) := by
    set a := (G.edgeDensity U V : ℝ); set b := (G.edgeDensity U W : ℝ); set c := (G.edgeDensity V W : ℝ)
    have hab : a * b - 2 * ε₀ ≤ (a - ε₀) * (b - ε₀) := by nlinarith
    have hab1 : (a - ε₀) * (b - ε₀) ≤ 1 ∧ 0 ≤ (a - ε₀) * (b - ε₀) := ⟨by nlinarith, by nlinarith⟩
    have habc : a * b * c - 3 * ε₀ ≤ (a - ε₀) * (b - ε₀) * (c - ε₀) := by
      have : (a * b - 2 * ε₀) * c - ε₀ ≤ (a - ε₀) * (b - ε₀) * (c - ε₀) := by nlinarith
      nlinarith
    have : (a - ε₀) * (b - ε₀) * (c - ε₀) ≤ 1 ∧ 0 ≤ (a - ε₀) * (b - ε₀) * (c - ε₀) :=
      ⟨by nlinarith, by nlinarith⟩
    nlinarith
  dsimp only [AllT] at hAll_le
  have hprod_nn : (0 : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hpoly hprod_nn
  linarith [h1, hAll_ge, hAll_le, hB1, hB2, hB3,
    show ((1 - 2 * ε₀) * ((G.edgeDensity U V : ℝ) - ε₀) *
      ((G.edgeDensity U W : ℝ) - ε₀) * ((G.edgeDensity V W : ℝ) - ε₀)) *
        ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) =
      (1 - 2 * ε₀) * ((G.edgeDensity U V : ℝ) - ε₀) * ((G.edgeDensity U W : ℝ) - ε₀) *
        ((G.edgeDensity V W : ℝ) - ε₀) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) by ring,
    show ((G.edgeDensity U V : ℝ) * (G.edgeDensity U W : ℝ) * (G.edgeDensity V W : ℝ) -
      5 * ε₀) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) =
      ((G.edgeDensity U V : ℝ) * (G.edgeDensity U W : ℝ) * (G.edgeDensity V W : ℝ) - 5 * ε₀) *
      (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) by ring]

end QuantitativeRegularTriples

end Erdos76
