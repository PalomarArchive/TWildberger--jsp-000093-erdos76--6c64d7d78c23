module

public import Erdos76.HR1_RationalSlicing
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Pillar A.2 (`HR2_RegularityClusterPacking.lean`): Deterministic Szemerédi Regularity Spread

Constructs `spreadPacking` from an arbitrary fractional triangle packing `w` and a Szemerédi
equipartition `P`, proving `exists_small_weight_fractionalPacking` unconditionally.
-/

@[expose] public noncomputable section

open Finset SimpleGraph SzemerediRegularity
open scoped NNReal BigOperators Classical

namespace Erdos76

section ClusterSpreadHelpers

lemma two_mul_card_edgeFinset_le_sq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    2 * (H.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : 2 * H.edgeFinset.card ≤ n ^ 2 := by
    rw [two_mul_card_edgeFinset]; exact (Finset.card_filter_le _ _).trans (by simp [sq])
  exact_mod_cast h
lemma eq_insert_of_card_three_two_mem {β : Type*} [DecidableEq β] {S : Finset β} {a b : β}
    (hS : S.card = 3) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ c ∈ S, a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  have hsub : ({a, b} : Finset β) ⊆ S := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  obtain ⟨c, hc_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hsub, hS, card_pair hab])
  obtain ⟨hcS, hcnot⟩ := mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)
  refine ⟨c, hcS, fun h ↦ hcnot (by simp [h]), fun h ↦ hcnot (by simp [h]), ?_⟩
  have hu := sdiff_union_of_subset hsub; rw [hc_eq] at hu; ext x; rw [← hu]; simp [or_comm]
lemma card_image_triple_le_two_of_eq {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (a b c : β) (h : f c = f a ∨ f c = f b ∨ f a = f b) :
    (({a, b, c} : Finset β).image f).card ≤ 2 := by
  rcases h with h1 | h1 | h1
  · exact (Finset.card_le_card (t := {f a, f b}) fun _ hy ↦ by aesop).trans (card_insert_le _ _)
  · exact (Finset.card_le_card (t := {f a, f b}) fun _ hy ↦ by aesop).trans (card_insert_le _ _)
  · exact (Finset.card_le_card (t := {f a, f c}) fun _ hy ↦ by aesop).trans (card_insert_le _ _)
lemma triple_injOn_of_disjoint {α : Type*} [DecidableEq α] {U V W : Finset α}
    (hUV : Disjoint U V) (hUW : Disjoint U W) (hVW : Disjoint V W) :
    Set.InjOn (fun (abc : α × α × α) ↦ ({abc.1, abc.2.1, abc.2.2} : Finset α))
      (((U ×ˢ V ×ˢ W : Finset (α × α × α)) : Set (α × α × α))) := by
  rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ hEq
  simp only [mem_coe, mem_product] at h₁ h₂
  rcases h₁ with ⟨ha₁, hb₁, hc₁⟩; rcases h₂ with ⟨ha₂, hb₂, hc₂⟩
  have hEq' : ({a₁, b₁, c₁} : Finset α) = {a₂, b₂, c₂} := hEq
  have mem3 : ∀ {x}, x ∈ ({a₁, b₁, c₁} : Finset α) → x = a₂ ∨ x = b₂ ∨ x = c₂ := fun hx ↦ by
    rw [hEq', mem_insert, mem_insert, mem_singleton] at hx; exact hx
  have ha : a₁ = a₂ := (mem3 (by simp)).elim id fun h ↦ h.elim
    (fun h ↦ (Finset.disjoint_left.mp hUV ha₁ (h ▸ hb₂)).elim)
    (fun h ↦ (Finset.disjoint_left.mp hUW ha₁ (h ▸ hc₂)).elim)
  have hb : b₁ = b₂ := (mem3 (by simp)).elim
    (fun h ↦ (Finset.disjoint_left.mp hUV ha₂ (h ▸ hb₁)).elim) fun h ↦ h.elim id
    (fun h ↦ (Finset.disjoint_left.mp hVW hb₁ (h ▸ hc₂)).elim)
  have hc : c₁ = c₂ := (mem3 (by simp)).elim
    (fun h ↦ (Finset.disjoint_left.mp hUW ha₂ (h ▸ hc₁)).elim) fun h ↦ h.elim
    (fun h ↦ (Finset.disjoint_left.mp hVW hb₂ (h ▸ hc₁)).elim) id
  simp [ha, hb, hc]
lemma sum_triple_permutations {β : Type*} [DecidableEq β] {U V W : β}
    (hUV : U ≠ V) (hUW : U ≠ W) (hVW : V ≠ W) (g : β → β → β → ℝ) :
    (∑ A ∈ ({U, V, W} : Finset β), ∑ B ∈ ({U, V, W} : Finset β).erase A,
      ∑ C ∈ (({U, V, W} : Finset β).erase A).erase B, g A B C) =
      g U V W + g U W V + g V U W + g V W U + g W U V + g W V U := by
  have heU : ({U, V, W} : Finset β).erase U = {V, W} := by ext; simp; aesop
  have heV : ({U, V, W} : Finset β).erase V = {U, W} := by ext; simp; aesop
  have heW : ({U, V, W} : Finset β).erase W = {U, V} := by ext; simp; aesop
  have hp1 : ∀ {X Y : β}, X ≠ Y → ({X, Y} : Finset β).erase X = {Y} := fun _ ↦ by ext; simp; aesop
  have hp2 : ∀ {X Y : β}, X ≠ Y → ({X, Y} : Finset β).erase Y = {X} := fun _ ↦ by ext; simp; aesop
  simp only [Finset.sum_insert (by simp [hUV, hUW] : U ∉ ({V, W} : Finset β)),
    Finset.sum_insert (by simp [hVW] : V ∉ ({W} : Finset β)), Finset.sum_singleton, heU, heV, heW]
  simp only [Finset.sum_insert (by simp [hUW] : U ∉ ({W} : Finset β)),
    Finset.sum_insert (by simp [hUV] : U ∉ ({V} : Finset β)),
    Finset.sum_singleton, hp1 hVW, hp2 hVW, hp1 hUW, hp2 hUW, hp1 hUV, hp2 hUV]
  ring
def clusterTriple {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (T : Finset (Fin n)) : Finset (Finset (Fin n)) := T.image P.part
lemma clusterTriple_triple {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    {U V W : Finset (Fin n)} (hU : U ∈ P.parts) (hV : V ∈ P.parts) (hW : W ∈ P.parts)
    {a b c : Fin n} (ha : a ∈ U) (hb : b ∈ V) (hc : c ∈ W) : clusterTriple P {a, b, c} = {U, V, W} := by
  simp [clusterTriple, P.part_eq_of_mem hU ha, P.part_eq_of_mem hV hb, P.part_eq_of_mem hW hc]
noncomputable def cleanTriples {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ε₀ d_min : ℝ) : Finset (Finset (Finset (Fin n))) :=
  (P.parts.powersetCard 3).filter fun τ ↦
    ∀ A ∈ τ, ∀ B ∈ τ, A ≠ B → H.IsUniform ε₀ A B ∧ d_min ≤ (H.edgeDensity A B : ℝ)

lemma cleanTriples_decomp {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {ε₀ d_min : ℝ} (hd : 0 < d_min)
    {τ : Finset (Finset (Fin n))} (hτ : τ ∈ cleanTriples P H ε₀ d_min) :
    ∃ U V W : Finset (Fin n), U ∈ P.parts ∧ V ∈ P.parts ∧ W ∈ P.parts ∧
      U ≠ V ∧ U ≠ W ∧ V ≠ W ∧ τ = {U, V, W} ∧
      d_min ^ 3 ≤ (H.edgeDensity U V : ℝ) * (H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ) ∧
      0 < (U.card : ℝ) ∧ 0 < (V.card : ℝ) ∧ 0 < (W.card : ℝ) := by
  obtain ⟨hτ_sub, hτ3⟩ := mem_powersetCard.mp (mem_filter.mp hτ).1
  obtain ⟨U, V, W, hUV, hUW, hVW, rfl⟩ := card_eq_three.mp hτ3
  have hU : U ∈ P.parts := hτ_sub (by simp); have hV : V ∈ P.parts := hτ_sub (by simp)
  have hW : W ∈ P.parts := hτ_sub (by simp); have hcl := (mem_filter.mp hτ).2
  have hdUV := (hcl U (by simp) V (by simp) hUV).2; have hdUW := (hcl U (by simp) W (by simp) hUW).2
  have hdVW := (hcl V (by simp) W (by simp) hVW).2
  have h12 := mul_le_mul hdUV hdUW hd.le (hd.le.trans hdUV)
  have hD3 : d_min ^ 3 ≤ (H.edgeDensity U V : ℝ) * (H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ) := by
    linarith [mul_le_mul h12 hdVW hd.le (mul_nonneg (hd.le.trans hdUV) (hd.le.trans hdUW)),
      show d_min * d_min * d_min = d_min ^ 3 by ring]
  exact ⟨U, V, W, hU, hV, hW, hUV, hUW, hVW, rfl, hD3,
    Nat.cast_pos.mpr (P.nonempty_of_mem_parts hU).card_pos,
    Nat.cast_pos.mpr (P.nonempty_of_mem_parts hV).card_pos,
    Nat.cast_pos.mpr (P.nonempty_of_mem_parts hW).card_pos⟩

lemma clusterTriple_mem_cleanTriples {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {ε₀ d_min : ℝ}
    {T : Finset (Fin n)} (hT : T ∈ (H.regularityReduced P ε₀ d_min).cliqueFinset 3) :
    clusterTriple P T ∈ cleanTriples P H ε₀ d_min := by
  rw [mem_cliqueFinset_iff, is3Clique_iff] at hT; obtain ⟨a, b, c, habR, hacR, hbcR, rfl⟩ := hT
  obtain ⟨_, U, hU, V, hV, haU, hbV, hUV, huUV, hdUV⟩ := habR
  obtain ⟨_, U', hU', W, hW, haU', hcW, hUW, huUW, hdUW⟩ := hacR
  obtain ⟨_, V', hV', W', hW', hbV', hcW', hVW, huVW, hdVW⟩ := hbcR
  have hUU' : U' = U := P.eq_of_mem_parts hU' hU haU' haU; subst U'
  have hVV' : V' = V := P.eq_of_mem_parts hV' hV hbV' hbV; subst V'
  have hWW' : W' = W := P.eq_of_mem_parts hW' hW hcW' hcW; subst W'
  rw [clusterTriple_triple P hU hV hW haU hbV hcW]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun X hX ↦ ?_, ?_⟩, fun A hA B hB hAB ↦ ?_⟩
  · simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hUV, hUW]), card_insert_of_notMem (by simp [hVW]), card_singleton]
  · have huVU := huUV.symm; have hdVU : d_min ≤ (H.edgeDensity V U : ℝ) := by rwa [H.edgeDensity_comm]
    have huWU := huUW.symm; have hdWU : d_min ≤ (H.edgeDensity W U : ℝ) := by rwa [H.edgeDensity_comm]
    have huWV := huVW.symm; have hdWV : d_min ≤ (H.edgeDensity W V : ℝ) := by rwa [H.edgeDensity_comm]
    simp only [mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> simp_all

noncomputable def tauDensityProd {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (τ : Finset (Finset (Fin n))) : ℝ := (1 / 6 : ℝ) * ∑ A ∈ τ, ∑ B ∈ τ.erase A, ∑ C ∈ (τ.erase A).erase B,
  (H.edgeDensity A B : ℝ) * (H.edgeDensity A C : ℝ) * (H.edgeDensity B C : ℝ)
noncomputable def tauDenom {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (ε₀ : ℝ) (τ : Finset (Finset (Fin n))) : ℝ := (tauDensityProd H τ + 3 * ε₀) * ∏ A ∈ τ, (A.card : ℝ)
lemma tauDenom_triple {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ε₀ : ℝ)
    {U V W : Finset (Fin n)} (hUV : U ≠ V) (hUW : U ≠ W) (hVW : V ≠ W) : tauDenom H ε₀ {U, V, W} =
      ((H.edgeDensity U V : ℝ) * (H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ) + 3 * ε₀) *
        ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) := by
  unfold tauDenom tauDensityProd
  rw [sum_triple_permutations hUV hUW hVW, Finset.prod_insert (by simp [hUV, hUW]),
    Finset.prod_insert (by simp [hVW]), Finset.prod_singleton]
  simp only [H.edgeDensity_comm V U, H.edgeDensity_comm W U, H.edgeDensity_comm W V]; ring
noncomputable def regTriangles {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ε₀ : ℝ) (τ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (H.cliqueFinset 3).filter fun T ↦ clusterTriple P T = τ ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
    ∀ Z ∈ τ, Z ≠ P.part x → Z ≠ P.part y → isGoodCodegPair H ε₀ (P.part x) (P.part y) Z x y

lemma card_regTriangles_ge {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {ε₀ : ℝ}
    {U V W : Finset (Fin n)} (hU : U ∈ P.parts) (hV : V ∈ P.parts) (hW : W ∈ P.parts)
    (hUV : U ≠ V) (hUW : U ≠ W) (hVW : V ≠ W)
    (hdUV : 2 * ε₀ ≤ (H.edgeDensity U V : ℝ)) (huUV : H.IsUniform ε₀ U V)
    (hdUW : 2 * ε₀ ≤ (H.edgeDensity U W : ℝ)) (huUW : H.IsUniform ε₀ U W)
    (hdVW : 2 * ε₀ ≤ (H.edgeDensity V W : ℝ)) (huVW : H.IsUniform ε₀ V W) :
    ((H.edgeDensity U V : ℝ) * (H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ) - 14 * ε₀) *
        ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) ≤ ((regTriangles P H ε₀ {U, V, W}).card : ℝ) := by
  have hle : (goodRegOrderedTriples H ε₀ U V W).card ≤ (regTriangles P H ε₀ {U, V, W}).card := by
    refine Finset.card_le_card_of_injOn
      (fun (abc : Fin n × Fin n × Fin n) ↦ ({abc.1, abc.2.1, abc.2.2} : Finset (Fin n))) ?_
      ((triple_injOn_of_disjoint (P.disjoint hU hV hUV) (P.disjoint hU hW hUW)
        (P.disjoint hV hW hVW)).mono fun _ hp ↦ (mem_filter.mp (mem_coe.mp hp)).1)
    rintro ⟨a, b, c⟩ hmem; simp only [mem_coe, goodRegOrderedTriples, mem_filter, mem_product] at hmem
    rcases hmem with ⟨⟨haU, hbV, hcW⟩, hab, hac, hbc, h1, h2, h3⟩
    have hpa := P.part_eq_of_mem hU haU; have hpb := P.part_eq_of_mem hV hbV; have hpc := P.part_eq_of_mem hW hcW
    have h1' := isGoodCodegPair_symm H h1; have h2' := isGoodCodegPair_symm H h2; have h3' := isGoodCodegPair_symm H h3
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩),
      clusterTriple_triple P hU hV hW haU hbV hcW, fun x hx y hy hxy Z hZ hZx hZy ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hx hy hZ
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hZ with rfl | rfl | rfl <;> simp_all
  linarith [card_goodRegOrderedTriples_ge H hdUV huUV hdUW huUW hdVW huVW,
    (Nat.cast_le.mpr hle : ((goodRegOrderedTriples H ε₀ U V W).card : ℝ) ≤ _)]

noncomputable def tauWeight {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ε₀ d_min : ℝ)
    (w : Finset (Fin n) → ℝ≥0) (τ : Finset (Finset (Fin n))) : ℝ :=
  ∑ T ∈ ((H.regularityReduced P ε₀ d_min).cliqueFinset 3).filter (fun T ↦ clusterTriple P T = τ), (w T : ℝ)
lemma tauWeight_nonneg {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ε₀ d_min : ℝ)
    (w : Finset (Fin n) → ℝ≥0) (τ : Finset (Finset (Fin n))) : 0 ≤ tauWeight P H ε₀ d_min w τ :=
  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
lemma sum_tauWeight_containing_pair_le {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ε₀ d_min : ℝ)
    {w : Finset (Fin n) → ℝ≥0} (hw : IsFractionalTrianglePacking H w)
    {U V : Finset (Fin n)} (hU : U ∈ P.parts) (hV : V ∈ P.parts) (hUV : U ≠ V)
    (Cand : Finset (Finset (Finset (Fin n)))) (hCand : ∀ τ ∈ Cand, U ∈ τ ∧ V ∈ τ) :
    ∑ τ ∈ Cand, tauWeight P H ε₀ d_min w τ ≤ (H.edgeDensity U V : ℝ) * (U.card : ℝ) * (V.card : ℝ) := by
  let S_cand := ((H.regularityReduced P ε₀ d_min).cliqueFinset 3).filter (fun T ↦ clusterTriple P T ∈ Cand)
  rw [show ∑ τ ∈ Cand, tauWeight P H ε₀ d_min w τ = ∑ T ∈ S_cand, (w T : ℝ) by
    unfold tauWeight
    rw [← Finset.sum_fiberwise_of_maps_to (s := S_cand) (t := Cand)
      (g := clusterTriple P) (fun T hT ↦ (mem_filter.mp hT).2) (fun T ↦ (w T : ℝ))]
    refine Finset.sum_congr rfl fun τ hτ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext T
    simp only [S_cand, mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hτ⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
  have hterm : ∀ T ∈ S_cand, (w T : ℝ) ≤ ∑ uv ∈ H.interedges U V,
      (if s(uv.1, uv.2) ∈ triangleEdges T then (w T : ℝ) else 0) := fun T hT ↦ by
    obtain ⟨hclR, hτCand⟩ := mem_filter.mp hT
    have hclH : H.IsNClique 3 T := (mem_cliqueFinset_iff.mp hclR).mono regularityReduced_le
    obtain ⟨u, huT, hpu⟩ := mem_image.mp (hCand _ hτCand).1; obtain ⟨v, hvT, hpv⟩ := mem_image.mp (hCand _ hτCand).2
    have huv : u ≠ v := fun heq ↦ hUV (by rw [← hpu, ← hpv, heq])
    have huv_mem : (u, v) ∈ H.interedges U V := by
      rw [SimpleGraph.mem_interedges_iff]
      exact ⟨hpu ▸ P.mem_part (mem_univ u), hpv ▸ P.mem_part (mem_univ v), hclH.isClique huT hvT huv⟩
    simpa [mem_triangleEdges_iff.mpr ⟨huv, huT, hvT⟩] using Finset.single_le_sum
      (f := fun uv : Fin n × Fin n ↦ if s(uv.1, uv.2) ∈ triangleEdges T then (w T : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> positivity) huv_mem
  calc
    ∑ T ∈ S_cand, (w T : ℝ)
      ≤ ∑ T ∈ S_cand, ∑ uv ∈ H.interedges U V,
          (if s(uv.1, uv.2) ∈ triangleEdges T then (w T : ℝ) else 0) := Finset.sum_le_sum hterm
    _ = ∑ uv ∈ H.interedges U V, ∑ T ∈ S_cand,
          (if s(uv.1, uv.2) ∈ triangleEdges T then (w T : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ uv ∈ H.interedges U V, (edgeLoad w s(uv.1, uv.2) : ℝ) := Finset.sum_le_sum fun uv _ ↦ by
        unfold edgeLoad; rw [NNReal.coe_sum]
        rw [show (∑ T ∈ Finset.univ.filter (fun T ↦ s(uv.1, uv.2) ∈ triangleEdges T), (w T : ℝ)) =
          ∑ T : Finset (Fin n), (if s(uv.1, uv.2) ∈ triangleEdges T then (w T : ℝ) else 0) from
          Finset.sum_filter _ _]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun T ↦ if s(uv.1, uv.2) ∈ triangleEdges T then (w T : ℝ) else 0)
          (subset_univ S_cand) fun T _ _ ↦ by split_ifs <;> positivity
    _ ≤ ∑ _uv ∈ H.interedges U V, (1 : ℝ) :=
        Finset.sum_le_sum fun uv _ ↦ NNReal.coe_le_coe.mpr (hw.2 s(uv.1, uv.2))
    _ = (H.edgeDensity U V : ℝ) * (U.card : ℝ) * (V.card : ℝ) := by
        have : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hU).card_pos
        have : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hV).card_pos
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rw [H.edgeDensity_def U V]; push_cast; field_simp
noncomputable def spreadPacking {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ε₀ d_min : ℝ) (w : Finset (Fin n) → ℝ≥0) (T : Finset (Fin n)) : ℝ≥0 :=
  Real.toNNReal (let τ := clusterTriple P T
    if τ ∈ cleanTriples P H ε₀ d_min ∧ T ∈ regTriangles P H ε₀ τ then
      tauWeight P H ε₀ d_min w τ / tauDenom H ε₀ τ else 0)
lemma coe_spreadPacking {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] {ε₀ d_min : ℝ} (hε₀ : 0 < ε₀)
    (w : Finset (Fin n) → ℝ≥0) (T : Finset (Fin n)) : (spreadPacking P H ε₀ d_min w T : ℝ) =
      if clusterTriple P T ∈ cleanTriples P H ε₀ d_min ∧ T ∈ regTriangles P H ε₀ (clusterTriple P T) then
        tauWeight P H ε₀ d_min w (clusterTriple P T) / tauDenom H ε₀ (clusterTriple P T) else 0 := by
  dsimp only [spreadPacking]; refine Real.coe_toNNReal _ ?_; split_ifs with h
  · refine div_nonneg (tauWeight_nonneg P H ε₀ d_min w _) ?_; unfold tauDenom tauDensityProd
    refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hd_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (Finset.sum_nonneg (s := clusterTriple P T) fun A _ ↦
      Finset.sum_nonneg (s := (clusterTriple P T).erase A) fun B _ ↦
        Finset.sum_nonneg (s := ((clusterTriple P T).erase A).erase B) fun C _ ↦
          mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (H.edgeDensity_nonneg A B))
            (Rat.cast_nonneg.mpr (H.edgeDensity_nonneg A C)))
            (Rat.cast_nonneg.mpr (H.edgeDensity_nonneg B C)))
    linarith
  · exact le_rfl

lemma isFractionalTrianglePacking_spreadPacking {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {ε₀ d_min : ℝ} (hε₀ : 0 < ε₀) (hd : 0 < d_min)
    {w : Finset (Fin n) → ℝ≥0} (hw : IsFractionalTrianglePacking H w) :
    IsFractionalTrianglePacking H (spreadPacking P H ε₀ d_min w) := by
  refine ⟨fun T hne ↦ ?_, fun e ↦ ?_⟩
  · have hcoe : (spreadPacking P H ε₀ d_min w T : ℝ) ≠ 0 := fun h0 ↦ hne (NNReal.eq h0)
    rw [coe_spreadPacking P H hε₀ w T] at hcoe; split_ifs at hcoe with h
    · exact mem_cliqueFinset_iff.mp (mem_filter.mp h.2).1
    · exact (hcoe rfl).elim
  · rw [← NNReal.coe_le_coe, NNReal.coe_one]; unfold edgeLoad; rw [NNReal.coe_sum]
    induction e using Sym2.ind with
    | _ u v =>
      let U := P.part u; let V := P.part v
      by_cases huv_clean : H.Adj u v ∧ U ≠ V ∧ H.IsUniform ε₀ U V ∧ d_min ≤ (H.edgeDensity U V : ℝ)
      · rcases huv_clean with ⟨hadj, hUV, _, hdUV⟩
        have hU : U ∈ P.parts := P.part_mem.mpr (mem_univ u)
        have hV : V ∈ P.parts := P.part_mem.mpr (mem_univ v)
        let S_uv := (Finset.univ : Finset (Finset (Fin n))).filter fun T ↦ s(u, v) ∈ triangleEdges T ∧
          (clusterTriple P T ∈ cleanTriples P H ε₀ d_min ∧ T ∈ regTriangles P H ε₀ (clusterTriple P T))
        rw [show (∑ T ∈ Finset.univ.filter (fun T ↦ s(u, v) ∈ triangleEdges T),
            (spreadPacking P H ε₀ d_min w T : ℝ)) =
            ∑ T ∈ S_uv, (tauWeight P H ε₀ d_min w (clusterTriple P T) /
              tauDenom H ε₀ (clusterTriple P T)) by
          simp_rw [coe_spreadPacking P H hε₀ w]; rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext T; simp [S_uv, and_assoc]) fun _ _ ↦ rfl]
        let Cand := (cleanTriples P H ε₀ d_min).filter fun τ ↦ U ∈ τ ∧ V ∈ τ
        have hmaps : ∀ T ∈ S_uv, clusterTriple P T ∈ Cand := fun T hT ↦ by
          obtain ⟨_, he_tri, hcl, _⟩ := mem_filter.mp hT
          obtain ⟨_, huT, hvT⟩ := mem_triangleEdges_iff.mp he_tri
          exact mem_filter.mpr ⟨hcl, mem_image.mpr ⟨u, huT, rfl⟩, mem_image.mpr ⟨v, hvT, rfl⟩⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hden_uv_pos : 0 < (H.edgeDensity U V : ℝ) * (U.card : ℝ) * (V.card : ℝ) :=
          mul_pos (mul_pos (lt_of_lt_of_le hd hdUV)
            (Nat.cast_pos.mpr (P.nonempty_of_mem_parts hU).card_pos))
            (Nat.cast_pos.mpr (P.nonempty_of_mem_parts hV).card_pos)
        have hfib_le : ∀ τ ∈ Cand,
            (∑ T ∈ S_uv.filter (fun T ↦ clusterTriple P T = τ),
              (tauWeight P H ε₀ d_min w (clusterTriple P T) / tauDenom H ε₀ (clusterTriple P T))) ≤
              tauWeight P H ε₀ d_min w τ / ((H.edgeDensity U V : ℝ) * (U.card : ℝ) * (V.card : ℝ)) := by
          intro τ hτ; obtain ⟨hτ_clean, hUτ, hVτ⟩ := mem_filter.mp hτ
          obtain ⟨hτ_sub, hτ_card⟩ := mem_powersetCard.mp (mem_filter.mp hτ_clean).1
          obtain ⟨W, hWτ, hUW, hVW, hτ_eq⟩ := eq_insert_of_card_three_two_mem hτ_card hUτ hVτ hUV
          have hW : W ∈ P.parts := hτ_sub hWτ
          let F_τ := S_uv.filter (fun T ↦ clusterTriple P T = τ)
          rw [Finset.sum_congr rfl fun T hT ↦ by rw [(mem_filter.mp hT).2], Finset.sum_const, nsmul_eq_mul]
          change (F_τ.card : ℝ) * (tauWeight P H ε₀ d_min w τ / tauDenom H ε₀ τ) ≤
            tauWeight P H ε₀ d_min w τ / ((H.edgeDensity U V : ℝ) * (U.card : ℝ) * (V.card : ℝ))
          by_cases hFempty : F_τ = ∅
          · rw [hFempty, Finset.card_empty, Nat.cast_zero, zero_mul]
            exact div_nonneg (tauWeight_nonneg P H ε₀ d_min w τ) hden_uv_pos.le
          · obtain ⟨T₀, hT₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
            obtain ⟨hT₀_S, hT₀_τ⟩ := mem_filter.mp hT₀; obtain ⟨_, he₀, _, hT₀_reg⟩ := mem_filter.mp hT₀_S
            obtain ⟨huv_ne, huT₀, hvT₀⟩ := mem_triangleEdges_iff.mp he₀
            have hgood : isGoodCodegPair H ε₀ U V W u v :=
              (mem_filter.mp hT₀_reg).2.2 u huT₀ v hvT₀ huv_ne W (hT₀_τ ▸ hWτ) hUW.symm hVW.symm
            have hF_sub : F_τ ⊆ (W.filter (fun z ↦ H.Adj u z ∧ H.Adj v z)).image
                (fun z ↦ ({u, v, z} : Finset _)) := fun T hT ↦ by
              obtain ⟨hTS, hTτ⟩ := mem_filter.mp hT; obtain ⟨_, heT, _, hTreg⟩ := mem_filter.mp hTS
              obtain ⟨huv', huT, hvT⟩ := mem_triangleEdges_iff.mp heT
              have hcl := mem_cliqueFinset_iff.mp (mem_filter.mp hTreg).1
              obtain ⟨z, hzT, huz, hvz, hTeq⟩ := eq_insert_of_card_three_two_mem hcl.card_eq huT hvT huv'
              have hpz : P.part z = W := by
                have hm : P.part z ∈ ({U, V, W} : Finset _) := hτ_eq ▸ hTτ ▸ mem_image_of_mem P.part hzT
                simp only [mem_insert, mem_singleton] at hm; rcases hm with hpU | hpV | hpW
                · have hle2 : (clusterTriple P {u, v, z}).card ≤ 2 :=
                    card_image_triple_le_two_of_eq P.part u v z (Or.inl hpU)
                  rw [← hTeq, hTτ, hτ_card] at hle2; omega
                · have hle2 : (clusterTriple P {u, v, z}).card ≤ 2 :=
                    card_image_triple_le_two_of_eq P.part u v z (Or.inr (Or.inl hpV))
                  rw [← hTeq, hTτ, hτ_card] at hle2; omega
                · exact hpW
              exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hpz ▸ P.mem_part (mem_univ z),
                hcl.isClique huT hzT huz, hcl.isClique hvT hzT hvz⟩, hTeq.symm⟩
            have hF_card : (F_τ.card : ℝ) ≤
                ((H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ) + 3 * ε₀) * (W.card : ℝ) :=
              (Nat.cast_le.mpr ((Finset.card_le_card hF_sub).trans Finset.card_image_le)).trans hgood
            rw [hτ_eq, tauDenom_triple H ε₀ hUV hUW hVW, ← hτ_eq]
            have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hU).card_pos
            have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hV).card_pos
            have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hW).card_pos
            have hdUV1 : (H.edgeDensity U V : ℝ) ≤ 1 := mod_cast H.edgeDensity_le_one U V
            have hdUW0 : (0 : ℝ) ≤ (H.edgeDensity U W : ℝ) := mod_cast H.edgeDensity_nonneg U W
            have hdVW0 : (0 : ℝ) ≤ (H.edgeDensity V W : ℝ) := mod_cast H.edgeDensity_nonneg V W
            have hden_pos : 0 < ((H.edgeDensity U V : ℝ) * (H.edgeDensity U W : ℝ) *
                (H.edgeDensity V W : ℝ) + 3 * ε₀) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) :=
              mul_pos (add_pos_of_nonneg_of_pos
                (mul_nonneg (mul_nonneg (hd.le.trans hdUV) hdUW0) hdVW0) (by linarith))
                (mul_pos (mul_pos hUpos hVpos) hWpos)
            refine (mul_le_mul_of_nonneg_right hF_card
              (div_nonneg (tauWeight_nonneg P H ε₀ d_min w τ) hden_pos.le)).trans ?_
            rw [mul_div_assoc', div_le_div_iff₀ hden_pos hden_uv_pos]
            nlinarith [mul_nonneg (by positivity : 0 ≤ (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))
              (tauWeight_nonneg P H ε₀ d_min w τ), show ((H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ) + 3 * ε₀) *
                (H.edgeDensity U V : ℝ) ≤ (H.edgeDensity U V : ℝ) * (H.edgeDensity U W : ℝ) *
                  (H.edgeDensity V W : ℝ) + 3 * ε₀ by nlinarith]
        refine (Finset.sum_le_sum hfib_le).trans ?_
        rw [← Finset.sum_div, div_le_one hden_uv_pos]
        exact sum_tauWeight_containing_pair_le P H ε₀ d_min hw hU hV hUV Cand fun _ hτ ↦ (mem_filter.mp hτ).2
      · refine le_of_eq_of_le (Finset.sum_eq_zero fun T hT ↦ ?_) zero_le_one
        obtain ⟨huv_ne, huT, hvT⟩ := mem_triangleEdges_iff.mp (mem_filter.mp hT).2
        rw [coe_spreadPacking P H hε₀ w T]; split_ifs with h
        · exfalso; refine huv_clean ?_
          have hcl := mem_cliqueFinset_iff.mp (mem_filter.mp h.2).1
          have hτ3 := (mem_powersetCard.mp (mem_filter.mp h.1).1).2; have hclean := (mem_filter.mp h.1).2
          obtain ⟨z, _, _, _, hTeq⟩ := eq_insert_of_card_three_two_mem hcl.card_eq huT hvT huv_ne
          have hUV : U ≠ V := fun hEq ↦ by
            have hle2 : (clusterTriple P {u, v, z}).card ≤ 2 :=
              card_image_triple_le_two_of_eq P.part u v z (Or.inr (Or.inr hEq))
            rw [← hTeq, hτ3] at hle2; omega
          have hUτ : U ∈ clusterTriple P T := mem_image.mpr ⟨u, huT, rfl⟩
          have hVτ : V ∈ clusterTriple P T := mem_image.mpr ⟨v, hvT, rfl⟩
          exact ⟨hcl.isClique huT hvT huv_ne, hUV, (hclean U hUτ V hVτ hUV).1, (hclean U hUτ V hVτ hUV).2⟩
        · rfl

theorem exists_small_weight_fractionalPacking {ε μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hμ : 0 < μ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
      (w : Finset (Fin n) → ℝ≥0), IsFractionalTrianglePacking H w →
      ∃ w_spread : Finset (Fin n) → ℝ≥0, IsFractionalTrianglePacking H w_spread ∧
        (∀ T : Finset (Fin n), (w_spread T : ℝ) ≤ μ) ∧
        fractionalWeight w - (ε / 2) * (n : ℝ) ^ 2 ≤ fractionalWeight w_spread := by
  let d_min : ℝ := ε / 16; have hd_pos : 0 < d_min := by positivity
  let ε₀ : ℝ := ε * d_min ^ 3 / 68; have hε₀_pos : 0 < ε₀ := by positivity
  have hd_le1 : d_min ≤ 1 := by dsimp only [d_min]; linarith
  have hd3_le_d : d_min ^ 3 ≤ d_min := by
    have hd2_le1 : d_min ^ 2 ≤ 1 := pow_le_one₀ hd_pos.le hd_le1
    have := mul_le_of_le_one_right hd_pos.le hd2_le1
    linarith [show d_min * d_min ^ 2 = d_min ^ 3 by ring]
  have h2ε₀_le_d : 2 * ε₀ ≤ d_min := by
    dsimp only [ε₀]
    nlinarith [hd_pos, hε0, hε1, hd3_le_d]
  let L : ℕ := ⌈4 / d_min⌉₊; let M : ℕ := SzemerediRegularity.bound ε₀ L
  let K_part : ℕ := ⌈1 / (d_min ^ 3 * μ)⌉₊ + 1; let N₀ : ℕ := max 1 (max L (M * K_part))
  refine ⟨N₀, le_max_left _ _, fun n hn H _ w hw ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)⟩⟩
  have hnL : L ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnMK : M * K_part ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨P, hP_eq, hP_low, hP_high, hP_unif⟩ := szemeredi_regularity H hε₀_pos hnL
  refine ⟨spreadPacking P H ε₀ d_min w,
    isFractionalTrianglePacking_spreadPacking P H hε₀_pos hd_pos hw, fun T ↦ ?_, ?_⟩
  · rw [coe_spreadPacking P H hε₀_pos w T]; split_ifs with h
    · obtain ⟨U, V, W, hU, hV, hW, hUV, hUW, hVW, hτ_eq, hD3, hUpos, hVpos, hWpos⟩ :=
        cleanTriples_decomp P H hd_pos h.1
      have hW_wt : tauWeight P H ε₀ d_min w (clusterTriple P T) ≤ (U.card : ℝ) * (V.card : ℝ) := by
        have h1 := sum_tauWeight_containing_pair_le P H ε₀ d_min hw hU hV hUV {clusterTriple P T}
          fun τ' hτ' ↦ by rw [mem_singleton.mp hτ', hτ_eq]; simp
        rw [Finset.sum_singleton] at h1
        have hd1 : (H.edgeDensity U V : ℝ) ≤ 1 := mod_cast H.edgeDensity_le_one U V
        nlinarith [mul_pos hUpos hVpos]
      have hW_card_ge : K_part ≤ W.card := by
        have hav := hP_eq.average_le_card_part hW; rw [Finset.card_univ, Fintype.card_fin] at hav
        exact ((Nat.le_div_iff_mul_le (Finset.card_pos.mpr ⟨W, hW⟩)).mpr
          ((Nat.mul_le_mul_left K_part hP_high).trans (by rwa [mul_comm]))).trans hav
      have hW_real : 1 / (d_min ^ 3 * μ) ≤ (W.card : ℝ) :=
        (Nat.le_ceil _).trans ((show (⌈1 / (d_min ^ 3 * μ)⌉₊ : ℝ) ≤ K_part by
          dsimp only [K_part]; push_cast; linarith).trans (Nat.cast_le.mpr hW_card_ge))
      rw [hτ_eq, tauDenom_triple H ε₀ hUV hUW hVW, ← hτ_eq]
      calc tauWeight P H ε₀ d_min w (clusterTriple P T) / (((H.edgeDensity U V : ℝ) *
              (H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ) + 3 * ε₀) *
                ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)))
        _ ≤ ((U.card : ℝ) * (V.card : ℝ)) / (d_min ^ 3 * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))) :=
            div_le_div₀ (mul_nonneg hUpos.le hVpos.le) hW_wt
              (mul_pos (pow_pos hd_pos 3) (mul_pos (mul_pos hUpos hVpos) hWpos))
              (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hUpos.le hVpos.le) hWpos.le))
        _ = 1 / (d_min ^ 3 * (W.card : ℝ)) := by field_simp
        _ ≤ μ := by
            rw [div_le_iff₀ (by positivity)]; have hw1 := (div_le_iff₀ (by positivity)).mp hW_real
            linarith [show μ * (d_min ^ 3 * (W.card : ℝ)) = (W.card : ℝ) * (d_min ^ 3 * μ) by ring]
    · exact hμ.le
  · let H_red := H.regularityReduced P ε₀ d_min
    have hsdiff := card_sdiff_regularityReduced_le H P hP_eq hε₀_pos hd_pos hP_unif
      ((Nat.le_ceil (4 / d_min)).trans (Nat.cast_le.mpr hP_low))
    rw [Fintype.card_fin] at hsdiff
    have hloss1 : fractionalWeight w - (∑ T ∈ H_red.cliqueFinset 3, (w T : ℝ)) ≤ (ε / 4) * (n : ℝ) ^ 2 := by
      refine (fractionalWeight_sub_subgraph_le hw).trans (hsdiff.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
      have hd3_le1 : d_min ^ 3 ≤ 1 := pow_le_one₀ hd_pos.le hd_le1
      dsimp only [ε₀]; dsimp only [d_min] at hd3_le1 ⊢
      nlinarith [hd3_le1, hε0]
    have hclean_sum : (∑ T ∈ H_red.cliqueFinset 3, (w T : ℝ)) =
        ∑ τ ∈ cleanTriples P H ε₀ d_min, tauWeight P H ε₀ d_min w τ := by
      unfold tauWeight
      exact (Finset.sum_fiberwise_of_maps_to (fun _ hT ↦ clusterTriple_mem_cleanTriples P H hT) _).symm
    have hspread_ge : (1 - ε / 4) * (∑ τ ∈ cleanTriples P H ε₀ d_min, tauWeight P H ε₀ d_min w τ) ≤
        fractionalWeight (spreadPacking P H ε₀ d_min w) := by
      unfold fractionalWeight; simp_rw [coe_spreadPacking P H hε₀_pos w]; rw [← Finset.sum_filter]
      have hdisj : (cleanTriples P H ε₀ d_min : Set _).PairwiseDisjoint (regTriangles P H ε₀) :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      rw [show (Finset.univ : Finset (Finset (Fin n))).filter
          (fun T ↦ clusterTriple P T ∈ cleanTriples P H ε₀ d_min ∧
            T ∈ regTriangles P H ε₀ (clusterTriple P T)) =
          (cleanTriples P H ε₀ d_min).biUnion (regTriangles P H ε₀) by
        ext T; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨clusterTriple P T, h1, h2⟩,
          fun ⟨_, h1, h2⟩ ↦ ⟨(mem_filter.mp h2).2.1 ▸ h1, (mem_filter.mp h2).2.1 ▸ h2⟩⟩,
        Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_le_sum fun τ hτ ↦ ?_
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2.1], Finset.sum_const, nsmul_eq_mul]
      obtain ⟨U, V, W, hU, hV, hW, hUV, hUW, hVW, rfl, hD3_ge, hUpos, hVpos, hWpos⟩ :=
        cleanTriples_decomp P H hd_pos hτ
      have hcl := (mem_filter.mp hτ).2
      have hcard_reg := card_regTriangles_ge P H hU hV hW hUV hUW hVW
        (h2ε₀_le_d.trans (hcl U (by simp) V (by simp) hUV).2) (hcl U (by simp) V (by simp) hUV).1
        (h2ε₀_le_d.trans (hcl U (by simp) W (by simp) hUW).2) (hcl U (by simp) W (by simp) hUW).1
        (h2ε₀_le_d.trans (hcl V (by simp) W (by simp) hVW).2) (hcl V (by simp) W (by simp) hVW).1
      rw [tauDenom_triple H ε₀ hUV hUW hVW]
      set D3 := (H.edgeDensity U V : ℝ) * (H.edgeDensity U W : ℝ) * (H.edgeDensity V W : ℝ)
      have hden_pos : 0 < (D3 + 3 * ε₀) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) :=
        mul_pos (by linarith [show 0 < d_min ^ 3 by positivity]) (by positivity)
      have hratio : 1 - ε / 4 ≤ (D3 - 14 * ε₀) / (D3 + 3 * ε₀) := by
        rw [le_div_iff₀ (by linarith [show 0 < d_min ^ 3 by positivity])]
        have h17 : 17 * ε₀ = (ε / 4) * d_min ^ 3 := by dsimp only [ε₀]; ring
        nlinarith
      have hW_nn := tauWeight_nonneg P H ε₀ d_min w {U, V, W}
      refine (mul_le_mul_of_nonneg_right hratio hW_nn).trans ?_
      rw [show ((D3 - 14 * ε₀) / (D3 + 3 * ε₀)) * tauWeight P H ε₀ d_min w {U, V, W} =
        ((D3 - 14 * ε₀) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))) *
          (tauWeight P H ε₀ d_min w {U, V, W} / ((D3 + 3 * ε₀) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))))
        by field_simp]
      exact mul_le_mul_of_nonneg_right hcard_reg (div_nonneg hW_nn hden_pos.le)
    rw [← hclean_sum] at hspread_ge
    have hclean_le_n2 : (∑ T ∈ H_red.cliqueFinset 3, (w T : ℝ)) ≤ (n : ℝ) ^ 2 := by
      have hle_fw : (∑ T ∈ H_red.cliqueFinset 3, (w T : ℝ)) ≤ fractionalWeight w :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun T ↦ (w T : ℝ)) (subset_univ _)
          fun _ _ _ ↦ NNReal.coe_nonneg _
      linarith [hw.three_mul_weight_le_card_edgeFinset, two_mul_card_edgeFinset_le_sq H]
    nlinarith

end ClusterSpreadHelpers

end Erdos76
