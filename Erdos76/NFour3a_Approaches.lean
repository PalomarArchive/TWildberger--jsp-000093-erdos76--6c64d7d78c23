module

public import Erdos76.NFour2c_TwinSymState

/-!
# Companion Paper Formalization (`arXiv:2008.05313` §4.3–§4.4): Template Packings & Large-`Z` Averaging

Defines the reusable 3-family `Z`-symmetric triangle template packing `twinTemplatePacking` shared
by both Approach A and Approach B in Cases 3 and 4, proves its exact edge-load formulas on
`E(G[U])`, `E(U, Z)`, and `E(G[Z])`, and proves the unified large-`Z` averaging theorem
`twinSymmetric_approach_large_Z` (`n-four.tex` L679–L735 & L758–L763), including full heavy-triangle
verification (`ω T ≤ 1 / 2`) across all 4 clique intersection types.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section TwinTemplateAndLargeZ

/-- Reusable 3-family triangle template packing `ω'` on `G` determined by:
* `fUVZ s(u, v)` on 3-cliques `{u, v, z}` with `u, v ∈ U` and `z ∈ Z`,
* `fUZZ u` on 3-cliques `{u, z₁, z₂}` with `u ∈ U` and `z₁, z₂ ∈ Z`,
* `fZZZ` on 3-cliques `{z₁, z₂, z₃}` with `z₁, z₂, z₃ ∈ Z`,
* `0` on 3-cliques contained in `U` (and on non-3-cliques). -/
noncomputable def twinTemplatePacking {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ) (T : Finset (Fin n)) : ℝ≥0 :=
  let Z := (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)
  if G.IsNClique 3 T then
    if (T ∩ Z).card = 1 then
      Real.toNNReal (∑ u ∈ T \ Z, ∑ v ∈ (T \ Z).erase u, (1 / 2 : ℝ) * fUVZ s(u, v))
    else if (T ∩ Z).card = 2 then
      Real.toNNReal (∑ u ∈ T \ Z, fUZZ u)
    else if (T ∩ Z).card = 3 then
      Real.toNNReal fZZZ
    else 0
  else 0

lemma adj_of_codeg_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {z v : Fin n} (hz : codeg G z = 0) (hne : z ≠ v) : G.Adj z v := by
  by_contra hnot
  have hm : v ∈ Gᶜ.neighborFinset z := (Gᶜ.mem_neighborFinset _ _).mpr ⟨hne, hnot⟩
  have hpos : 0 < codeg G z := Finset.card_pos.mpr ⟨v, hm⟩
  omega

lemma twinTemplatePacking_support {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    {T : Finset (Fin n)} (h : twinTemplatePacking G fUVZ fUZZ fZZZ T ≠ 0) :
    G.IsNClique 3 T := by
  dsimp [twinTemplatePacking] at h
  by_contra hnot
  simp [hnot] at h

lemma twinTemplatePacking_eq_zero_of_disjoint_Z {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    {T : Finset (Fin n)}
    (h0 : (T ∩ (Finset.univ : Finset (Fin n)).filter (fun u ↦ codeg G u = 0)).card = 0) :
    twinTemplatePacking G fUVZ fUZZ fZZZ T = 0 := by
  dsimp [twinTemplatePacking]
  simp [h0]

lemma twinTemplatePacking_UVZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    {u v z : Fin n} (hu : 0 < codeg G u) (hv : 0 < codeg G v) (hz : codeg G z = 0)
    (huv : G.Adj u v) (hnn : 0 ≤ fUVZ s(u, v)) :
    (twinTemplatePacking G fUVZ fUZZ fZZZ {u, v, z} : ℝ) = fUVZ s(u, v) := by
  let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
  have huZ : u ∉ Z := fun h ↦ by have := (mem_filter.mp h).2; omega
  have hvZ : v ∉ Z := fun h ↦ by have := (mem_filter.mp h).2; omega
  have hzZ : z ∈ Z := mem_filter.mpr ⟨mem_univ _, hz⟩
  have huz : u ≠ z := fun h ↦ huZ (h ▸ hzZ)
  have hvz : v ≠ z := fun h ↦ hvZ (h ▸ hzZ)
  have hcl : G.IsNClique 3 ({u, v, z} : Finset (Fin n)) := by
    rw [is3Clique_iff]
    exact ⟨u, v, z, huv, (adj_of_codeg_zero G hz huz.symm).symm,
      (adj_of_codeg_zero G hz hvz.symm).symm, rfl⟩
  have hInter : ({u, v, z} : Finset (Fin n)) ∩ Z = {z} := by
    ext w; simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hwZ⟩
      · exact (huZ hwZ).elim
      · exact (hvZ hwZ).elim
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hzZ⟩
  have hDiff : ({u, v, z} : Finset (Fin n)) \ Z = {u, v} := by
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hwZ⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hwZ hzZ).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, huZ⟩
      · exact ⟨Or.inr (Or.inl rfl), hvZ⟩
  dsimp only [twinTemplatePacking]
  change ((if G.IsNClique 3 ({u, v, z} : Finset (Fin n)) then
    if (({u, v, z} : Finset (Fin n)) ∩ Z).card = 1 then
      Real.toNNReal (∑ x ∈ ({u, v, z} : Finset (Fin n)) \ Z,
        ∑ y ∈ (({u, v, z} : Finset (Fin n)) \ Z).erase x, (1 / 2 : ℝ) * fUVZ s(x, y))
    else if (({u, v, z} : Finset (Fin n)) ∩ Z).card = 2 then
      Real.toNNReal (∑ x ∈ ({u, v, z} : Finset (Fin n)) \ Z, fUZZ x)
    else if (({u, v, z} : Finset (Fin n)) ∩ Z).card = 3 then
      Real.toNNReal fZZZ
    else 0 else 0 : ℝ≥0) : ℝ) = fUVZ s(u, v)
  rw [hInter, hDiff]
  simp only [hcl, card_singleton, ↓reduceIte]
  have hsum : ∑ x ∈ ({u, v} : Finset (Fin n)),
      ∑ y ∈ ({u, v} : Finset (Fin n)).erase x, (1 / 2 : ℝ) * fUVZ s(x, y) = fUVZ s(u, v) := by
    have hp : ({v, u} : Finset (Fin n)) = {u, v} := Finset.pair_comm v u
    rw [sum_pair huv.ne, erase_insert (by simp [huv.ne]), sum_singleton]
    have her2 : ({u, v} : Finset (Fin n)).erase v = {u} := by
      rw [← hp, erase_insert (by simp [huv.ne.symm])]
    rw [her2, sum_singleton, Sym2.eq_swap]
    ring
  rw [hsum, Real.coe_toNNReal _ hnn]

lemma twinTemplatePacking_UZZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    {u z₁ z₂ : Fin n} (hu : 0 < codeg G u) (hz₁ : codeg G z₁ = 0) (hz₂ : codeg G z₂ = 0)
    (hz12 : z₁ ≠ z₂) (hnn : 0 ≤ fUZZ u) :
    (twinTemplatePacking G fUVZ fUZZ fZZZ {u, z₁, z₂} : ℝ) = fUZZ u := by
  let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
  have huZ : u ∉ Z := fun h ↦ by have := (mem_filter.mp h).2; omega
  have hz1Z : z₁ ∈ Z := mem_filter.mpr ⟨mem_univ _, hz₁⟩
  have hz2Z : z₂ ∈ Z := mem_filter.mpr ⟨mem_univ _, hz₂⟩
  have huz1 : u ≠ z₁ := fun h ↦ huZ (h ▸ hz1Z)
  have huz2 : u ≠ z₂ := fun h ↦ huZ (h ▸ hz2Z)
  have hcl : G.IsNClique 3 ({u, z₁, z₂} : Finset (Fin n)) := by
    rw [is3Clique_iff]
    exact ⟨u, z₁, z₂, (adj_of_codeg_zero G hz₁ huz1.symm).symm,
      (adj_of_codeg_zero G hz₂ huz2.symm).symm, adj_of_codeg_zero G hz₁ hz12, rfl⟩
  have hInter : ({u, z₁, z₂} : Finset (Fin n)) ∩ Z = {z₁, z₂} := by
    ext w; simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hwZ⟩
      · exact (huZ hwZ).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hz1Z⟩
      · exact ⟨Or.inr (Or.inr rfl), hz2Z⟩
  have hDiff : ({u, z₁, z₂} : Finset (Fin n)) \ Z = {u} := by
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hwZ⟩
      · rfl
      · exact (hwZ hz1Z).elim
      · exact (hwZ hz2Z).elim
    · rintro rfl; exact ⟨Or.inl rfl, huZ⟩
  dsimp only [twinTemplatePacking]
  change ((if G.IsNClique 3 ({u, z₁, z₂} : Finset (Fin n)) then
    if (({u, z₁, z₂} : Finset (Fin n)) ∩ Z).card = 1 then
      Real.toNNReal (∑ x ∈ ({u, z₁, z₂} : Finset (Fin n)) \ Z,
        ∑ y ∈ (({u, z₁, z₂} : Finset (Fin n)) \ Z).erase x, (1 / 2 : ℝ) * fUVZ s(x, y))
    else if (({u, z₁, z₂} : Finset (Fin n)) ∩ Z).card = 2 then
      Real.toNNReal (∑ x ∈ ({u, z₁, z₂} : Finset (Fin n)) \ Z, fUZZ x)
    else if (({u, z₁, z₂} : Finset (Fin n)) ∩ Z).card = 3 then
      Real.toNNReal fZZZ
    else 0 else 0 : ℝ≥0) : ℝ) = fUZZ u
  rw [hInter, hDiff, card_pair hz12]
  simp only [hcl, Nat.reduceEqDiff, ↓reduceIte, sum_singleton]
  exact Real.coe_toNNReal _ hnn

lemma twinTemplatePacking_ZZZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    {z₁ z₂ z₃ : Fin n} (hz₁ : codeg G z₁ = 0) (hz₂ : codeg G z₂ = 0) (hz₃ : codeg G z₃ = 0)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) (hnn : 0 ≤ fZZZ) :
    (twinTemplatePacking G fUVZ fUZZ fZZZ {z₁, z₂, z₃} : ℝ) = fZZZ := by
  let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
  have hz1Z : z₁ ∈ Z := mem_filter.mpr ⟨mem_univ _, hz₁⟩
  have hz2Z : z₂ ∈ Z := mem_filter.mpr ⟨mem_univ _, hz₂⟩
  have hz3Z : z₃ ∈ Z := mem_filter.mpr ⟨mem_univ _, hz₃⟩
  have hcl : G.IsNClique 3 ({z₁, z₂, z₃} : Finset (Fin n)) := by
    rw [is3Clique_iff]
    exact ⟨z₁, z₂, z₃, adj_of_codeg_zero G hz₁ h12, adj_of_codeg_zero G hz₁ h13,
      adj_of_codeg_zero G hz₂ h23, rfl⟩
  have hInter : ({z₁, z₂, z₃} : Finset (Fin n)) ∩ Z = {z₁, z₂, z₃} :=
    inter_eq_left.mpr (by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption)
  dsimp only [twinTemplatePacking]
  change ((if G.IsNClique 3 ({z₁, z₂, z₃} : Finset (Fin n)) then
    if (({z₁, z₂, z₃} : Finset (Fin n)) ∩ Z).card = 1 then
      Real.toNNReal (∑ x ∈ ({z₁, z₂, z₃} : Finset (Fin n)) \ Z,
        ∑ y ∈ (({z₁, z₂, z₃} : Finset (Fin n)) \ Z).erase x, (1 / 2 : ℝ) * fUVZ s(x, y))
    else if (({z₁, z₂, z₃} : Finset (Fin n)) ∩ Z).card = 2 then
      Real.toNNReal (∑ x ∈ ({z₁, z₂, z₃} : Finset (Fin n)) \ Z, fUZZ x)
    else if (({z₁, z₂, z₃} : Finset (Fin n)) ∩ Z).card = 3 then
      Real.toNNReal fZZZ
    else 0 else 0 : ℝ≥0) : ℝ) = fZZZ
  rw [hInter, hcl.card_eq]
  simp only [hcl, Nat.reduceEqDiff, ↓reduceIte]
  exact Real.coe_toNNReal _ hnn

/-- Exact edge-load of `twinTemplatePacking` on an internal `U`-edge `s(u, v)` (`u, v ∈ U`, `G.Adj u v`). -/
lemma edgeLoad_twinTemplatePacking_UU {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    {u v : Fin n} (hu : 0 < codeg G u) (hv : 0 < codeg G v) (huv : G.Adj u v)
    (hnn : 0 ≤ fUVZ s(u, v)) :
    (edgeLoad (twinTemplatePacking G fUVZ fUZZ fZZZ) s(u, v) : ℝ) =
      (((Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)).card : ℝ) * fUVZ s(u, v) := by
  let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
  have huZ : u ∉ Z := fun h ↦ by have := (mem_filter.mp h).2; omega
  have hvZ : v ∉ Z := fun h ↦ by have := (mem_filter.mp h).2; omega
  unfold edgeLoad
  rw [NNReal.coe_sum]
  let S_Z := Z.image (fun z ↦ ({u, v, z} : Finset (Fin n)))
  have hsub : S_Z ⊆ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun T ↦ s(u, v) ∈ triangleEdges T) := by
    intro T hT
    obtain ⟨z, _, rfl⟩ := mem_image.mp hT
    exact mem_filter.mpr ⟨mem_univ _, mem_triangleEdges_iff.mpr ⟨huv.ne, by simp, by simp⟩⟩
  have hEq : ∑ T : Finset (Fin n) with s(u, v) ∈ triangleEdges T,
      (twinTemplatePacking G fUVZ fUZZ fZZZ T : ℝ) =
      ∑ T ∈ S_Z, (twinTemplatePacking G fUVZ fUZZ fZZZ T : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun T hT hnot ↦ ?_
    rw [mem_filter, mem_triangleEdges_iff] at hT
    by_contra hne
    have hne' : twinTemplatePacking G fUVZ fUZZ fZZZ T ≠ 0 := NNReal.coe_ne_zero.mp hne
    have hcl := twinTemplatePacking_support G fUVZ fUZZ fZZZ hne'
    have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hT.2.2.1; exact hT.2.2.2]
    have hrem1 : (T \ {u, v}).card = 1 := by
      rw [card_sdiff_of_subset hpair_sub, hcl.card_eq, card_pair huv.ne]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem1
    have hw_in : w ∈ T \ {u, v} := by rw [hw_eq]; simp
    have hT_eq : T = {u, v, w} := by
      ext x
      have hx_split : x ∈ T ↔ x ∈ T \ {u, v} ∨ x ∈ ({u, v} : Finset (Fin n)) := by
        simp only [mem_sdiff]
        refine ⟨fun h ↦ if hx2 : x ∈ ({u, v} : Finset (Fin n)) then Or.inr hx2 else Or.inl ⟨h, hx2⟩, ?_⟩
        rintro (⟨h, _⟩ | hx2)
        · exact h
        · exact hpair_sub hx2
      rw [hx_split, hw_eq]
      simp [or_comm, or_left_comm]
    by_cases hwZ : w ∈ Z
    · exact hnot (mem_image.mpr ⟨w, hwZ, hT_eq.symm⟩)
    · have hdisj0 : (T ∩ Z).card = 0 := by
        rw [Finset.card_eq_zero, hT_eq]
        ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) <;> assumption
      exact hne' (twinTemplatePacking_eq_zero_of_disjoint_Z G fUVZ fUZZ fZZZ hdisj0)
  rw [hEq]
  have hinj : Set.InjOn (fun z ↦ ({u, v, z} : Finset (Fin n))) Z := by
    intro z₁ hz₁ z₂ hz₂ hEqT
    dsimp only at hEqT
    have hz2_mem : z₂ ∈ ({u, v, z₁} : Finset (Fin n)) := by rw [hEqT]; simp
    simp only [mem_insert, mem_singleton] at hz2_mem
    rcases hz2_mem with rfl | rfl | rfl
    · exact (huZ hz₂).elim
    · exact (hvZ hz₂).elim
    · rfl
  rw [Finset.sum_image hinj]
  trans ∑ _z ∈ Z, fUVZ s(u, v)
  · refine Finset.sum_congr rfl fun z hz ↦
      twinTemplatePacking_UVZ G fUVZ fUZZ fZZZ hu hv (mem_filter.mp hz).2 huv hnn
  · simp [Z, nsmul_eq_mul]

/-- Exact edge-load of `twinTemplatePacking` on a `U–Z` cross-edge `s(u, z)` (`u ∈ U`, `z ∈ Z`). -/
lemma edgeLoad_twinTemplatePacking_UZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    (hfUVZ_nn : ∀ e, 0 ≤ fUVZ e)
    (hfUVZ_supp : ∀ x y, fUVZ s(x, y) ≠ 0 → G.Adj x y)
    {u z : Fin n} (hu : 0 < codeg G u) (hz : codeg G z = 0)
    (hfUZZ_u : 0 ≤ fUZZ u) :
    let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
    let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
    (edgeLoad (twinTemplatePacking G fUVZ fUZZ fZZZ) s(u, z) : ℝ) =
      (∑ w ∈ U, fUVZ s(u, w)) + ((Z.card - 1 : ℕ) : ℝ) * fUZZ u := by
  intro Z U
  have huZ : u ∉ Z := fun h ↦ by have := (mem_filter.mp h).2; omega
  have hzZ : z ∈ Z := mem_filter.mpr ⟨mem_univ _, hz⟩
  have huz : u ≠ z := fun h ↦ huZ (h ▸ hzZ)
  -- Partition triangles containing s(u, z) of card 3 by their third vertex w ∈ univ \ {u, z}:
  -- either w ∈ U \ {u} with G.Adj u w (contributing fUVZ s(u, w)), or w ∈ Z \ {z} (contributing fUZZ u)!
  let NU := U.filter (fun w ↦ G.Adj u w)
  let Z' := Z.erase z
  let S₁ := NU.image (fun w ↦ ({u, w, z} : Finset (Fin n)))
  let S₂ := Z'.image (fun z' ↦ ({u, z, z'} : Finset (Fin n)))
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
    obtain ⟨z', hz', hEq⟩ := mem_image.mp h2
    have hwU : w ∈ U := (mem_filter.mp hw).1
    have hw_notZ : w ∉ Z := fun h ↦ by
      have c0 := (mem_filter.mp h).2; have cp := (mem_filter.mp hwU).2; omega
    have hmem : w ∈ ({u, z, z'} : Finset (Fin n)) := by rw [hEq]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact (mem_filter.mp hw).2.ne rfl
    · exact hw_notZ hzZ
    · exact hw_notZ (mem_of_mem_erase hz')
  have hsub12 : S₁ ∪ S₂ ⊆ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun T ↦ s(u, z) ∈ triangleEdges T) := by
    intro T hT
    rw [mem_union] at hT
    rcases hT with h1 | h2
    · obtain ⟨w, _, rfl⟩ := mem_image.mp h1
      exact mem_filter.mpr ⟨mem_univ _, mem_triangleEdges_iff.mpr ⟨huz, by simp, by simp⟩⟩
    · obtain ⟨z', _, rfl⟩ := mem_image.mp h2
      exact mem_filter.mpr ⟨mem_univ _, mem_triangleEdges_iff.mpr ⟨huz, by simp, by simp⟩⟩
  unfold edgeLoad
  rw [NNReal.coe_sum]
  have hEq : ∑ T : Finset (Fin n) with s(u, z) ∈ triangleEdges T,
      (twinTemplatePacking G fUVZ fUZZ fZZZ T : ℝ) =
      ∑ T ∈ S₁ ∪ S₂, (twinTemplatePacking G fUVZ fUZZ fZZZ T : ℝ) := by
    symm
    refine Finset.sum_subset hsub12 fun T hT hnot ↦ ?_
    rw [mem_filter, mem_triangleEdges_iff] at hT
    by_contra hne
    have hne' : twinTemplatePacking G fUVZ fUZZ fZZZ T ≠ 0 := NNReal.coe_ne_zero.mp hne
    have hcl := twinTemplatePacking_support G fUVZ fUZZ fZZZ hne'
    have hpair_sub : ({u, z} : Finset (Fin n)) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hT.2.2.1; exact hT.2.2.2]
    have hrem1 : (T \ {u, z}).card = 1 := by
      rw [card_sdiff_of_subset hpair_sub, hcl.card_eq, card_pair huz]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem1
    have hw_in : w ∈ T \ {u, z} := by rw [hw_eq]; simp
    have hw_ne : w ≠ u ∧ w ≠ z := by
      have := (mem_sdiff.mp hw_in).2; simpa [not_or] using this
    have hT_eq1 : T = {u, w, z} := by
      ext x
      have hx_split : x ∈ T ↔ x ∈ T \ {u, z} ∨ x ∈ ({u, z} : Finset (Fin n)) := by
        simp only [mem_sdiff]
        refine ⟨fun h ↦ if h2 : x ∈ ({u, z} : Finset (Fin n)) then Or.inr h2 else Or.inl ⟨h, h2⟩, ?_⟩
        rintro (⟨h, _⟩ | h2)
        · exact h
        · exact hpair_sub h2
      rw [hx_split, hw_eq]; simp [or_comm, or_left_comm]
    by_cases hw0 : codeg G w = 0
    · apply hnot; rw [mem_union]; right
      refine mem_image.mpr ⟨w, mem_erase.mpr ⟨hw_ne.2, mem_filter.mpr ⟨mem_univ _, hw0⟩⟩, ?_⟩
      rw [hT_eq1]; ext x; simp [or_comm]
    · apply hnot; rw [mem_union]; left
      have hadj_uw : G.Adj u w := hcl.isClique hT.2.2.1 (mem_sdiff.mp hw_in).1 hw_ne.1.symm
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hw0⟩, hadj_uw⟩, hT_eq1.symm⟩
  rw [hEq, Finset.sum_union hdisj12]
  have hinj1 : Set.InjOn (fun w ↦ ({u, w, z} : Finset (Fin n))) NU := by
    intro w₁ hw₁ w₂ hw₂ hEqT
    dsimp only at hEqT
    have hw2_mem : w₂ ∈ ({u, w₁, z} : Finset (Fin n)) := by rw [hEqT]; simp
    simp only [mem_insert, mem_singleton] at hw2_mem
    rcases hw2_mem with rfl | rfl | rfl
    · exact ((mem_filter.mp hw₂).2.ne rfl).elim
    · rfl
    · have cp := (mem_filter.mp (mem_filter.mp hw₂).1).2; omega
  have hinj2 : Set.InjOn (fun z' ↦ ({u, z, z'} : Finset (Fin n))) Z' := by
    intro z₁' hz₁' z₂' hz₂' hEqT
    dsimp only at hEqT
    have hz2_mem : z₂' ∈ ({u, z, z₁'} : Finset (Fin n)) := by rw [hEqT]; simp
    simp only [mem_insert, mem_singleton] at hz2_mem
    rcases hz2_mem with rfl | rfl | rfl
    · exact (huZ (mem_of_mem_erase hz₂')).elim
    · exact ((mem_erase.mp hz₂').1 rfl).elim
    · rfl
  rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
  congr 1
  · trans ∑ w ∈ NU, fUVZ s(u, w)
    · refine Finset.sum_congr rfl fun w hw ↦
        twinTemplatePacking_UVZ G fUVZ fUZZ fZZZ hu (mem_filter.mp (mem_filter.mp hw).1).2 hz
          (mem_filter.mp hw).2 (hfUVZ_nn _)
    · refine Finset.sum_subset (filter_subset _ _) fun w _ hnot ↦ ?_
      rw [mem_filter] at hnot
      by_contra hne
      exact hnot ⟨‹_›, hfUVZ_supp u w hne⟩
  · trans ∑ _z' ∈ Z', fUZZ u
    · refine Finset.sum_congr rfl fun z' hz' ↦
        twinTemplatePacking_UZZ G fUVZ fUZZ fZZZ hu hz
          (mem_filter.mp (mem_of_mem_erase hz')).2 (Ne.symm (mem_erase.mp hz').1) hfUZZ_u
    · rw [Finset.sum_const, card_erase_of_mem hzZ, nsmul_eq_mul]

/-- Exact edge-load of `twinTemplatePacking` on an internal `Z`-edge `s(z₁, z₂)` (`z₁ ≠ z₂ ∈ Z`). -/
lemma edgeLoad_twinTemplatePacking_ZZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fUVZ : Sym2 (Fin n) → ℝ) (fUZZ : Fin n → ℝ) (fZZZ : ℝ)
    (hfUZZ_nn : ∀ u, 0 < codeg G u → 0 ≤ fUZZ u) (hfZZZ_nn : 0 ≤ fZZZ)
    {z₁ z₂ : Fin n} (hz₁ : codeg G z₁ = 0) (hz₂ : codeg G z₂ = 0) (hz12 : z₁ ≠ z₂) :
    let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
    let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
    (edgeLoad (twinTemplatePacking G fUVZ fUZZ fZZZ) s(z₁, z₂) : ℝ) =
      (∑ u ∈ U, fUZZ u) + ((Z.card - 2 : ℕ) : ℝ) * fZZZ := by
  intro Z U
  have hz1Z : z₁ ∈ Z := mem_filter.mpr ⟨mem_univ _, hz₁⟩
  have hz2Z : z₂ ∈ Z := mem_filter.mpr ⟨mem_univ _, hz₂⟩
  let Z'' := (Z.erase z₁).erase z₂
  let S₁ := U.image (fun u ↦ ({u, z₁, z₂} : Finset (Fin n)))
  let S₂ := Z''.image (fun z₃ ↦ ({z₁, z₂, z₃} : Finset (Fin n)))
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
    obtain ⟨z₃, hz₃, hEq⟩ := mem_image.mp h2
    have hu_notZ : u ∉ Z := fun h ↦ by
      have c0 := (mem_filter.mp h).2; have cp := (mem_filter.mp hu).2; omega
    have hmem : u ∈ ({z₁, z₂, z₃} : Finset (Fin n)) := by rw [hEq]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hu_notZ hz1Z
    · exact hu_notZ hz2Z
    · exact hu_notZ (mem_of_mem_erase (mem_of_mem_erase hz₃))
  have hsub12 : S₁ ∪ S₂ ⊆ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun T ↦ s(z₁, z₂) ∈ triangleEdges T) := by
    intro T hT
    rw [mem_union] at hT
    rcases hT with h1 | h2
    · obtain ⟨u, _, rfl⟩ := mem_image.mp h1
      exact mem_filter.mpr ⟨mem_univ _, mem_triangleEdges_iff.mpr ⟨hz12, by simp, by simp⟩⟩
    · obtain ⟨z₃, _, rfl⟩ := mem_image.mp h2
      exact mem_filter.mpr ⟨mem_univ _, mem_triangleEdges_iff.mpr ⟨hz12, by simp, by simp⟩⟩
  unfold edgeLoad
  rw [NNReal.coe_sum]
  have hEq : ∑ T : Finset (Fin n) with s(z₁, z₂) ∈ triangleEdges T,
      (twinTemplatePacking G fUVZ fUZZ fZZZ T : ℝ) =
      ∑ T ∈ S₁ ∪ S₂, (twinTemplatePacking G fUVZ fUZZ fZZZ T : ℝ) := by
    symm
    refine Finset.sum_subset hsub12 fun T hT hnot ↦ ?_
    rw [mem_filter, mem_triangleEdges_iff] at hT
    by_contra hne
    have hne' : twinTemplatePacking G fUVZ fUZZ fZZZ T ≠ 0 := NNReal.coe_ne_zero.mp hne
    have hcl := twinTemplatePacking_support G fUVZ fUZZ fZZZ hne'
    have hpair_sub : ({z₁, z₂} : Finset (Fin n)) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hT.2.2.1; exact hT.2.2.2]
    have hrem1 : (T \ {z₁, z₂}).card = 1 := by
      rw [card_sdiff_of_subset hpair_sub, hcl.card_eq, card_pair hz12]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem1
    have hw_in : w ∈ T \ {z₁, z₂} := by rw [hw_eq]; simp
    have hw_ne : w ≠ z₁ ∧ w ≠ z₂ := by
      have := (mem_sdiff.mp hw_in).2; simpa [not_or] using this
    have hT_eq1 : T = {w, z₁, z₂} := by
      ext x
      have hx_split : x ∈ T ↔ x ∈ T \ {z₁, z₂} ∨ x ∈ ({z₁, z₂} : Finset (Fin n)) := by
        simp only [mem_sdiff]
        refine ⟨fun h ↦ if h2 : x ∈ ({z₁, z₂} : Finset (Fin n)) then Or.inr h2 else Or.inl ⟨h, h2⟩, ?_⟩
        rintro (⟨h, _⟩ | h2)
        · exact h
        · exact hpair_sub h2
      rw [hx_split, hw_eq]; simp
    by_cases hw0 : codeg G w = 0
    · apply hnot; rw [mem_union]; right
      refine mem_image.mpr ⟨w, mem_erase.mpr ⟨hw_ne.2, mem_erase.mpr ⟨hw_ne.1, mem_filter.mpr ⟨mem_univ _, hw0⟩⟩⟩, ?_⟩
      rw [hT_eq1]; ext x; simp [or_comm, or_left_comm]
    · apply hnot; rw [mem_union]; left
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hw0⟩, hT_eq1.symm⟩
  rw [hEq, Finset.sum_union hdisj12]
  have hinj1 : Set.InjOn (fun u ↦ ({u, z₁, z₂} : Finset (Fin n))) U := by
    intro u₁ hu₁ u₂ hu₂ hEqT
    dsimp only at hEqT
    have hu2_mem : u₂ ∈ ({u₁, z₁, z₂} : Finset (Fin n)) := by rw [hEqT]; simp
    simp only [mem_insert, mem_singleton] at hu2_mem
    have cp := (mem_filter.mp hu₂).2
    rcases hu2_mem with rfl | rfl | rfl <;> [rfl; omega; omega]
  have hinj2 : Set.InjOn (fun z₃ ↦ ({z₁, z₂, z₃} : Finset (Fin n))) Z'' := by
    intro z₃ hz₃ z₄ hz₄ hEqT
    dsimp only at hEqT
    have hz4_mem : z₄ ∈ ({z₁, z₂, z₃} : Finset (Fin n)) := by rw [hEqT]; simp
    simp only [mem_insert, mem_singleton] at hz4_mem
    rcases hz4_mem with rfl | rfl | rfl
    · exact ((mem_erase.mp (mem_of_mem_erase hz₄)).1 rfl).elim
    · exact ((mem_erase.mp hz₄).1 rfl).elim
    · rfl
  rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦
      twinTemplatePacking_UZZ G fUVZ fUZZ fZZZ (mem_filter.mp hu).2 hz₁ hz₂ hz12
        (hfUZZ_nn u (mem_filter.mp hu).2)
  · trans ∑ _z₃ ∈ Z'', fZZZ
    · refine Finset.sum_congr rfl fun z₃ hz₃ ↦
        twinTemplatePacking_ZZZ G fUVZ fUZZ fZZZ hz₁ hz₂
          (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hz₃))).2
          hz12 (Ne.symm (mem_erase.mp (mem_of_mem_erase hz₃)).1)
          (Ne.symm (mem_erase.mp hz₃).1) hfZZZ_nn
    · have hcardZ'' : Z''.card = Z.card - 2 := by
        dsimp [Z'']
        rw [card_erase_of_mem (mem_erase.mpr ⟨hz12.symm, hz2Z⟩), card_erase_of_mem hz1Z]
        omega
      rw [Finset.sum_const, hcardZ'', nsmul_eq_mul]

/-- Double-counting handshaking identity on `U ×ˢ U` for any `Sym2`-weight `f` supported on `E(G[U])`. -/
lemma sum_UU_sym2_eq_two_mul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Sym2 (Fin n) → ℝ)
    (hsupp : ∀ e, f e ≠ 0 → e ∈ G.edgeFinset ∧
      ∀ z ∈ (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0), z ∉ e) :
    let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
    let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
    ∑ u ∈ U, ∑ v ∈ U, f s(u, v) =
      2 * ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e), f e := by
  intro Z U
  let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
  let P_act := (U ×ˢ U).filter (fun p ↦ s(p.1, p.2) ∈ E_UU)
  rw [← Finset.sum_product']
  have hact : ∑ p ∈ U ×ˢ U, f s(p.1, p.2) = ∑ p ∈ P_act, f s(p.1, p.2) := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
    rw [mem_filter] at hnot
    by_contra hne
    have hs := hsupp s(p.1, p.2) hne
    exact hnot ⟨hp, mem_filter.mpr hs⟩
  rw [hact]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := P_act) (t := E_UU) (g := fun p ↦ s(p.1, p.2))
    (fun p hp ↦ (mem_filter.mp hp).2)
    (fun p ↦ f s(p.1, p.2))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcongr : ∑ p ∈ P_act.filter (fun p ↦ s(p.1, p.2) = e), f s(p.1, p.2) =
      ∑ _p ∈ P_act.filter (fun p ↦ s(p.1, p.2) = e), f e :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨heG, hnoZ⟩ := mem_filter.mp he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy := mem_edgeFinset.mp heG
    have hxU : x ∈ U := by
      have hnz : x ∉ Z := fun hZ ↦ hnoZ x hZ (by simp)
      simp only [Z, mem_filter, mem_univ, true_and] at hnz
      exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hnz⟩
    have hyU : y ∈ U := by
      have hnz : y ∉ Z := fun hZ ↦ hnoZ y hZ (by simp)
      simp only [Z, mem_filter, mem_univ, true_and] at hnz
      exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hnz⟩
    have hEqP : P_act.filter (fun p ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [P_act, mem_filter, mem_product, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      refine ⟨fun h ↦ h.2, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨⟨hxU, hyU⟩, he⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨⟨hyU, hxU⟩, by rwa [Sym2.eq_swap]⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hEqP, card_pair (fun h ↦ hxy.ne (Prod.mk.inj h).1)]
    norm_num

/-- **Unified Large-`Z` Averaging Engine (Approach B, `n-four.tex` L679–L735 & L758–L763)**:
Given a `TwinSymmetricState G a` with `n ≥ 14`, `m = |Z| ≥ 4`, and
`0 ≤ 2 (m - 1) - (n - m) - α + 2 β`, averaging `ω = (1 / m) (∑_{z ∈ Z} ω_z + ω')` produces a
valid `IsBoundedUncoveredPacking G (1 / 2) a ω` (with full heavy-triangle bounds across all 4
clique types, including the formal `min(1 / 2, 1 - β_{uv})` repair on `{u, v, z}`). -/
theorem twinSymmetric_approach_large_Z {n a : ℕ} (hn : 14 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : TwinSymmetricState G a)
    (hm4 : 4 ≤ ((Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)).card)
    (hZZZ_nn :
      let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
      let U := (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w)
      let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
      0 ≤ 2 * ((Z.card - 1 : ℕ) : ℝ) - ((n - Z.card : ℕ) : ℝ) -
        ((Z.card - 1 : ℕ) : ℝ) * (∑ u ∈ U, S.α_u u) + 2 * (∑ e ∈ E_UU, S.β_e e))
    (hα_half : ∀ u ∈ (Finset.univ : Finset (Fin n)).filter (fun w ↦ 0 < codeg G w),
      S.α_u u ≤ 1 / 2)
    (hγβ_le2 :
      let Z := (Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)
      let E_UU := G.edgeFinset.filter (fun e ↦ ∀ z ∈ Z, z ∉ e)
      ((Z.card - 1).choose 2 : ℝ) * S.γ + (∑ e ∈ E_UU, S.β_e e) ≤ 2)
    (hγ_m4 : ((Finset.univ : Finset (Fin n)).filter (fun w ↦ codeg G w = 0)).card = 4 →
      S.γ = 0) :
    ∃ ω : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) ω := by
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
  have hm2R_pos : 0 < m2R := Nat.cast_pos.mpr (by omega)
  have hm1_eq : m1R = mR - 1 := by dsimp [m1R, mR]; rw [Nat.cast_sub (by omega)]; norm_num
  have hm2_eq : m2R = mR - 2 := by dsimp [m2R, mR]; rw [Nat.cast_sub (by omega)]; norm_num
  let α_tot : ℝ := m1R * ∑ u ∈ U, S.α_u u
  let β_tot : ℝ := ∑ e ∈ E_UU, S.β_e e
  have hα_tot_nn : 0 ≤ α_tot := mul_nonneg hm1R_pos.le (Finset.sum_nonneg fun u _ ↦ S.hα_nn u)
  have hβ_tot_nn : 0 ≤ β_tot := Finset.sum_nonneg fun e _ ↦ S.hβ_nn e
  let fUZZ : Fin n → ℝ := fun u ↦
    (1 / m1R) * (1 + m1R * S.α_u u - ∑ w ∈ U, S.β_e s(u, w))
  let fZZZ : ℝ :=
    (1 / m2R) * (2 + m2R * S.γ - (((n - Z.card : ℕ) : ℝ) + α_tot - 2 * β_tot) / m1R)
  have hfUZZ_nn : ∀ u ∈ U, 0 ≤ fUZZ u := by
    intro u hu
    dsimp [fUZZ]
    refine mul_nonneg (one_div_nonneg.mpr hm1R_pos.le) ?_
    have hdeg := S.hβ_deg_le1 u hu
    have hα0 := mul_nonneg hm1R_pos.le (S.hα_nn u)
    linarith
  have hfZZZ_nn : 0 ≤ fZZZ := by
    dsimp [fZZZ]
    refine mul_nonneg (one_div_nonneg.mpr hm2R_pos.le) ?_
    have h1 : 0 ≤ 2 * m1R - ((n - Z.card : ℕ) : ℝ) - α_tot + 2 * β_tot := hZZZ_nn
    have h2 : 0 ≤ m2R * S.γ := mul_nonneg hm2R_pos.le S.hγ_nn
    have hdiv : 0 ≤ 2 - (((n - Z.card : ℕ) : ℝ) + α_tot - 2 * β_tot) / m1R := by
      rw [le_sub_iff_add_le, zero_add, div_le_iff₀ hm1R_pos]
      linarith
    linarith
  let ω' := twinTemplatePacking G S.β_e fUZZ fZZZ
  let W : Finset (Fin n) → ℝ≥0 := fun T ↦ (∑ z ∈ Z, S.ω_z z T) + ω' T
  -- Core exact edge-conservation identity on every edge e ∈ G.edgeFinset:
  -- (edgeLoad W e : ℝ) + ∑_{z ∈ Z with z ∉ e} S.ψ_z z e = mR!
  have hEdge_eq : ∀ e ∈ G.edgeFinset,
      (edgeLoad W e : ℝ) + (∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e) = mR := by
    intro e heG
    have hloadW : (edgeLoad W e : ℝ) =
        (∑ z ∈ Z.filter (fun z ↦ z ∉ e), (edgeLoad (S.ω_z z) e : ℝ)) + (edgeLoad ω' e : ℝ) := by
      unfold edgeLoad W
      simp_rw [NNReal.coe_sum, NNReal.coe_add]
      rw [Finset.sum_add_distrib]
      congr 1
      simp_rw [NNReal.coe_sum]
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_subset (filter_subset _ _) fun z hz hnot ↦ ?_
      rw [mem_filter] at hnot
      have hzin : z ∈ e := Classical.not_not.mp fun h ↦ hnot ⟨hz, h⟩
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      by_contra hne
      have hz_out := (S.hω_supp z hz T (NNReal.coe_ne_zero.mp hne)).2
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_filter, mem_triangleEdges_iff] at hT
        rw [Sym2.mem_iff] at hzin
        rcases hzin with rfl | rfl
        · exact hz_out hT.2.2.1
        · exact hz_out hT.2.2.2
    rw [hloadW, add_right_comm, ← Finset.sum_add_distrib]
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := mem_edgeFinset.mp heG
      by_cases cx : codeg G x = 0 <;> by_cases cy : codeg G y = 0
      · -- Case ZZ: both x, y ∈ Z
        have hxZ : x ∈ Z := mem_filter.mpr ⟨mem_univ _, cx⟩
        have hyZ : y ∈ Z := mem_filter.mpr ⟨mem_univ _, cy⟩
        have hZ_filt : Z.filter (fun z ↦ z ∉ s(x, y)) = (Z.erase x).erase y := by
          ext z; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hz, h1, h2⟩ ↦ ⟨h2, h1, hz⟩, fun ⟨h2, h1, hz⟩ ↦ ⟨hz, h1, h2⟩⟩
        have hcard_filt : (Z.filter (fun z ↦ z ∉ s(x, y))).card = Z.card - 2 := by
          rw [hZ_filt, card_erase_of_mem (mem_erase.mpr ⟨hxy.ne.symm, hyZ⟩), card_erase_of_mem hxZ]
          omega
        have hpart_sum : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = m2R * (1 - S.γ) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.γ)
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hcard_filt, nsmul_eq_mul]
        have hω'_ZZ : (edgeLoad ω' s(x, y) : ℝ) = (∑ u ∈ U, fUZZ u) + m2R * fZZZ :=
          edgeLoad_twinTemplatePacking_ZZ G S.β_e fUZZ fZZZ
            (fun u hu ↦ hfUZZ_nn u (mem_filter.mpr ⟨mem_univ _, hu⟩)) hfZZZ_nn cx cy hxy.ne
        have hsum_fUZZ : ∑ u ∈ U, fUZZ u =
            (((n - Z.card : ℕ) : ℝ) + α_tot - 2 * β_tot) / m1R := by
          dsimp only [fUZZ]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          have hdouble : ∑ u ∈ U, ∑ w ∈ U, S.β_e s(u, w) = 2 * β_tot :=
            sum_UU_sym2_eq_two_mul G S.β_e S.hβ_supp
          have hUc : (U.card : ℝ) = ((n - Z.card : ℕ) : ℝ) := by
            have : U.card = n - Z.card := by omega
            rw [this]
          have hα_def : m1R * ∑ u ∈ U, S.α_u u = α_tot := rfl
          rw [hdouble, hUc, hα_def]
          ring
        rw [hpart_sum, hω'_ZZ, hsum_fUZZ]
        dsimp only [fZZZ]
        have hne1 : m1R ≠ 0 := hm1R_pos.ne'
        have hne2 : m2R ≠ 0 := hm2R_pos.ne'
        field_simp [hne1, hne2]
        rw [hm2_eq]
        ring
      · -- Case ZU: x ∈ Z, y ∈ U (swap to UZ via Sym2.eq_swap!)
        have hxZ : x ∈ Z := mem_filter.mpr ⟨mem_univ _, cx⟩
        have hy_pos : 0 < codeg G y := Nat.pos_of_ne_zero cy
        have hyU : y ∈ U := mem_filter.mpr ⟨mem_univ _, hy_pos⟩
        have hy_notZ : y ∉ Z := fun h ↦ cy (mem_filter.mp h).2
        have hZ_filt : Z.filter (fun z ↦ z ∉ s(x, y)) = Z.erase x := by
          ext z; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
          exact ⟨fun ⟨hz, hzx, _⟩ ↦ ⟨hzx, hz⟩,
                 fun ⟨hzx, hz⟩ ↦ ⟨hz, hzx, fun hzy ↦ hy_notZ (hzy ▸ hz)⟩⟩
        have hpart_sum : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = m1R * (1 - S.α_u y) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.α_u y)
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hZ_filt, card_erase_of_mem hxZ, nsmul_eq_mul]
        have hω'_UZ : (edgeLoad ω' s(y, x) : ℝ) = (∑ w ∈ U, S.β_e s(y, w)) + m1R * fUZZ y :=
          edgeLoad_twinTemplatePacking_UZ G S.β_e fUZZ fZZZ S.hβ_nn
            (fun a b hne ↦ mem_edgeFinset.mp (S.hβ_supp s(a, b) hne).1)
            hy_pos cx (hfUZZ_nn y hyU)
        rw [hpart_sum, Sym2.eq_swap (a := x) (b := y), hω'_UZ]
        dsimp only [fUZZ]
        have hne1 : m1R ≠ 0 := hm1R_pos.ne'
        field_simp [hne1]
        rw [hm1_eq]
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
        have hpart_sum : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = m1R * (1 - S.α_u x) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.α_u x)
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hZ_filt, card_erase_of_mem hyZ, nsmul_eq_mul]
        have hω'_UZ : (edgeLoad ω' s(x, y) : ℝ) = (∑ w ∈ U, S.β_e s(x, w)) + m1R * fUZZ x :=
          edgeLoad_twinTemplatePacking_UZ G S.β_e fUZZ fZZZ S.hβ_nn
            (fun a b hne ↦ mem_edgeFinset.mp (S.hβ_supp s(a, b) hne).1)
            hx_pos cy (hfUZZ_nn x hxU)
        rw [hpart_sum, hω'_UZ]
        dsimp only [fUZZ]
        have hne1 : m1R ≠ 0 := hm1R_pos.ne'
        field_simp [hne1]
        rw [hm1_eq]
        ring
      · -- Case UU: both x, y ∈ U
        have hx_pos : 0 < codeg G x := Nat.pos_of_ne_zero cx
        have hy_pos : 0 < codeg G y := Nat.pos_of_ne_zero cy
        have hx_notZ : x ∉ Z := fun h ↦ cx (mem_filter.mp h).2
        have hy_notZ : y ∉ Z := fun h ↦ cy (mem_filter.mp h).2
        have hZ_filt : Z.filter (fun z ↦ z ∉ s(x, y)) = Z :=
          filter_eq_self.mpr fun z hz hmem ↦ by
            rw [Sym2.mem_iff] at hmem
            rcases hmem with rfl | rfl <;> [exact hx_notZ hz; exact hy_notZ hz]
        have hpart_sum : ∑ z ∈ Z.filter (fun z ↦ z ∉ s(x, y)),
            ((edgeLoad (S.ω_z z) s(x, y) : ℝ) + S.ψ_z z s(x, y)) = mR * (1 - S.β_e s(x, y)) := by
          trans ∑ _z ∈ Z.filter (fun z ↦ z ∉ s(x, y)), (1 - S.β_e s(x, y))
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            obtain ⟨hzZ, hzn⟩ := mem_filter.mp hz
            simp only [Sym2.mem_iff, not_or] at hzn
            have hp := S.hpart z hzZ x y hxy (Ne.symm hzn.1) (Ne.symm hzn.2)
            split_ifs at hp <;> first | omega | linarith
          · rw [Finset.sum_const, hZ_filt, nsmul_eq_mul]
        have hω'_UU : (edgeLoad ω' s(x, y) : ℝ) = mR * S.β_e s(x, y) :=
          edgeLoad_twinTemplatePacking_UU G S.β_e fUZZ fZZZ hx_pos hy_pos hxy (S.hβ_nn _)
        rw [hpart_sum, hω'_UU]
        ring
  -- Assemble IsBoundedUncoveredPacking G (1 / 2) a via isBoundedUncoveredPacking_of_scaled_sum!
  have hW_supp : ∀ T, W T ≠ 0 → G.IsNClique 3 T := by
    intro T hne
    dsimp [W] at hne
    by_cases hω'0 : ω' T = 0
    · rw [hω'0, add_zero] at hne
      obtain ⟨z, hz, hzne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact (S.hω_supp z hz T hzne).1
    · exact twinTemplatePacking_support G S.β_e fUZZ fZZZ hω'0
  refine ⟨fun T ↦ Real.toNNReal (1 / mR) * W T,
    isBoundedUncoveredPacking_of_scaled_sum G hmR_pos W hW_supp ?_ ?_ ?_⟩
  · -- Heavy-triangle verification (W T ≤ mR * (1 / 2)) across all 4 intersection sizes |(T ∩ Z)| ∈ {0, 1, 2, 3}!
    intro T
    by_cases hW0 : W T = 0
    · rw [hW0, NNReal.coe_zero]; positivity
    have hclT := hW_supp T hW0
    dsimp only [W]
    rw [NNReal.coe_add, NNReal.coe_sum]
    -- At most Z.card - (T ∩ Z).card vertices z ∈ Z can have ω_z z T ≠ 0 (since z ∈ T => ω_z z T = 0)!
    have hTZ_sub : T ∩ Z ⊆ Z := inter_subset_right
    have hTZ_le3 : (T ∩ Z).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [hclT.card_eq])
    have hsum_active : ∑ z ∈ Z, (S.ω_z z T : ℝ) = ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) := by
      symm
      refine Finset.sum_subset sdiff_subset fun z hz hnot ↦ ?_
      rw [mem_sdiff, mem_inter] at hnot
      have hzT : z ∈ T := Classical.not_not.mp fun h ↦ hnot ⟨hz, fun ⟨h1, _⟩ ↦ h h1⟩
      by_contra hne
      exact (S.hω_supp z hz T (NNReal.coe_ne_zero.mp hne)).2 hzT
    rw [hsum_active]
    have hcard_out : (Z \ (T ∩ Z)).card = Z.card - (T ∩ Z).card := card_sdiff_of_subset hTZ_sub
    have hsum_half : ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ ((Z.card - (T ∩ Z).card : ℕ) : ℝ) * (1 / 2) := by
      calc
        ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ ∑ _z ∈ Z \ (T ∩ Z), (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun z hz ↦ S.hω_heavy z (mem_sdiff.mp hz).1 T
        _ = ((Z.card - (T ∩ Z).card : ℕ) : ℝ) * (1 / 2) := by rw [Finset.sum_const, hcard_out, nsmul_eq_mul]
    rcases (show (T ∩ Z).card = 0 ∨ (T ∩ Z).card = 1 ∨ (T ∩ Z).card = 2 ∨ (T ∩ Z).card = 3 by omega) with
      hc0 | hc1 | hc2 | hc3
    · have h0 : ω' T = 0 := twinTemplatePacking_eq_zero_of_disjoint_Z G S.β_e fUZZ fZZZ hc0
      rw [h0, NNReal.coe_zero, add_zero]; rw [hc0, Nat.sub_zero] at hsum_half; exact hsum_half
    · -- |(T ∩ Z)| = 1: T = {u, v, z₀} with u, v ∈ U, z₀ ∈ Z!
      -- Every z ∈ Z \ {z₀} satisfies S.ω_z z T ≤ min(1/2, 1 - β_{uv}), and ω' T = β_{uv}!
      obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hc1
      have hz₀_mem : z₀ ∈ T ∩ Z := by rw [hz₀_eq]; simp
      have hTU_card : (T \ Z).card = 2 := by
        have := Finset.card_sdiff_add_card_inter T Z
        rw [hclT.card_eq, hc1] at this; omega
      obtain ⟨u, v, huv_ne, hTU_eq⟩ := Finset.card_eq_two.mp hTU_card
      have hu_in : u ∈ T \ Z := by rw [hTU_eq]; simp
      have hv_in : v ∈ T \ Z := by rw [hTU_eq]; simp
      have hu_pos : 0 < codeg G u := by
        have h := (mem_sdiff.mp hu_in).2; simp only [Z, mem_filter, mem_univ, true_and] at h
        exact Nat.pos_of_ne_zero h
      have hv_pos : 0 < codeg G v := by
        have h := (mem_sdiff.mp hv_in).2; simp only [Z, mem_filter, mem_univ, true_and] at h
        exact Nat.pos_of_ne_zero h
      have huv_adj : G.Adj u v := hclT.isClique (mem_sdiff.mp hu_in).1 (mem_sdiff.mp hv_in).1 huv_ne
      have hT_eq : T = {u, v, z₀} := by
        ext x
        have : x ∈ T ↔ x ∈ T \ Z ∨ x ∈ T ∩ Z := by
          simp only [mem_sdiff, mem_inter]
          exact ⟨fun h ↦ if hZ : x ∈ Z then Or.inr ⟨h, hZ⟩ else Or.inl ⟨h, hZ⟩,
                 fun h ↦ h.elim And.left And.left⟩
        rw [this, hTU_eq, hz₀_eq]; simp [or_assoc]
      have hω'_val : (ω' T : ℝ) = S.β_e s(u, v) := by
        rw [hT_eq]
        exact twinTemplatePacking_UVZ G S.β_e fUZZ fZZZ hu_pos hv_pos
          (mem_filter.mp (mem_inter.mp hz₀_mem).2).2 huv_adj (S.hβ_nn _)
      rw [hω'_val]
      by_cases hβ_half : S.β_e s(u, v) ≤ 1 / 2
      · rw [hc1] at hsum_half
        have hm_sub : ((Z.card - 1 : ℕ) : ℝ) = mR - 1 := hm1_eq
        rw [hm_sub] at hsum_half
        linarith
      · push Not at hβ_half
        -- Each z ∈ Z \ (T ∩ Z) has S.ω_z z T ≤ edgeLoad (S.ω_z z) s(u, v) ≤ 1 - S.β_e s(u, v)!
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
        have hsum_1sub : ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤
            (mR - 1) * (1 - S.β_e s(u, v)) := by
          calc
            ∑ z ∈ Z \ (T ∩ Z), (S.ω_z z T : ℝ) ≤ ∑ _z ∈ Z \ (T ∩ Z), (1 - S.β_e s(u, v)) :=
              Finset.sum_le_sum hle_1sub
            _ = (mR - 1) * (1 - S.β_e s(u, v)) := by
              rw [Finset.sum_const, hcard_out, hc1, nsmul_eq_mul, ← hm1_eq]
        -- (mR - 1) * (1 - β) + β = mR - 1 - (mR - 2) * β ≤ mR - 1 - (mR - 2) * (1 / 2) = mR * (1 / 2)!
        have hmR_ge4 : (4 : ℝ) ≤ mR := Nat.cast_le.mpr hZ4
        nlinarith
    · -- |(T ∩ Z)| = 2: (m - 2) * (1 / 2) + ω' T ≤ (m - 2) / 2 + 1 = m / 2!
      have hTU_card : (T \ Z).card = 1 := by
        have := Finset.card_sdiff_add_card_inter T Z
        rw [hclT.card_eq, hc2] at this; omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hTU_card
      have hu_in : u ∈ T \ Z := by rw [hu_eq]; simp
      have huU : u ∈ U := by
        have h := (mem_sdiff.mp hu_in).2; simp only [Z, mem_filter, mem_univ, true_and] at h
        exact mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h⟩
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
      have hω'_val : (ω' T : ℝ) = fUZZ u := by
        rw [hT_eq]
        exact twinTemplatePacking_UZZ G S.β_e fUZZ fZZZ (mem_filter.mp huU).2
          (mem_filter.mp (mem_inter.mp hz1_in).2).2
          (mem_filter.mp (mem_inter.mp hz2_in).2).2 hz12 (hfUZZ_nn u huU)
      have hfUZZ_le1 : fUZZ u ≤ 1 := by
        dsimp [fUZZ]
        rw [one_div_mul_eq_div, div_le_one hm1R_pos]
        have hβ0 : 0 ≤ ∑ w ∈ U, S.β_e s(u, w) := Finset.sum_nonneg fun _ _ ↦ S.hβ_nn _
        have hαh : S.α_u u ≤ 1 / 2 := hα_half u huU
        have hm1_ge3 : (3 : ℝ) ≤ m1R := Nat.cast_le.mpr (by omega : 3 ≤ Z.card - 1)
        nlinarith
      rw [hc2] at hsum_half
      have hsub2 : ((Z.card - 2 : ℕ) : ℝ) = mR - 2 := hm2_eq
      rw [hsub2] at hsum_half
      linarith [hω'_val, hfUZZ_le1, hsum_half]
    · -- |(T ∩ Z)| = 3: (m - 3) * (1 / 2) + fZZZ ≤ (m - 3) / 2 + 3 / 2 = m / 2!
      obtain ⟨z₁, z₂, z₃, h12, h13, h23, hTZ_eq⟩ := Finset.card_eq_three.mp hc3
      have hT_eq : T = {z₁, z₂, z₃} := by
        rw [← hTZ_eq]
        exact (Finset.eq_of_subset_of_card_le inter_subset_left (by rw [hclT.card_eq, hc3])).symm
      have hz1Z : z₁ ∈ Z := (mem_inter.mp (by rw [hTZ_eq]; simp)).2
      have hz2Z : z₂ ∈ Z := (mem_inter.mp (by rw [hTZ_eq]; simp)).2
      have hz3Z : z₃ ∈ Z := (mem_inter.mp (by rw [hTZ_eq]; simp)).2
      have hω'_val : (ω' T : ℝ) = fZZZ := by
        rw [hT_eq]
        exact twinTemplatePacking_ZZZ G S.β_e fUZZ fZZZ (mem_filter.mp hz1Z).2
          (mem_filter.mp hz2Z).2 (mem_filter.mp hz3Z).2 h12 h13 h23 hfZZZ_nn
      have hfZZZ_le : fZZZ ≤ 3 / 2 := by
        dsimp [fZZZ]
        rw [one_div_mul_eq_div, div_le_iff₀ hm2R_pos]
        by_cases hm_eq4 : Z.card = 4
        · have hγ0 : S.γ = 0 := hγ_m4 hm_eq4
          have hβ2 : β_tot ≤ 2 := by
            have := hγβ_le2; dsimp [Z, E_UU] at this; rw [hγ0, mul_zero, zero_add] at this; exact this
          have hnm10 : (10 : ℝ) ≤ ((n - Z.card : ℕ) : ℝ) := by
            exact_mod_cast (show 10 ≤ n - Z.card by omega)
          have hm1_3 : m1R = 3 := by dsimp [m1R]; rw [hm_eq4]; norm_num
          have hm2_2 : m2R = 2 := by dsimp [m2R]; rw [hm_eq4]; norm_num
          rw [hγ0, hm1_3, hm2_2]
          linarith
        · have hm5 : 5 ≤ Z.card := by omega
          have hch : (((Z.card - 1).choose 2 : ℕ) : ℝ) = m1R * m2R / 2 := by
            rw [Nat.cast_choose_two]
            have : (((Z.card - 1 : ℕ) : ℝ) - 1) = m2R := by
              dsimp [m2R]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
            dsimp [m1R]; rw [this]
          have hbud := hγβ_le2
          dsimp [Z, E_UU] at hbud
          rw [hch] at hbud
          -- From (m1R * m2R / 2) * S.γ + β_tot ≤ 2, dividing by m1R / 2 ≥ 2 gives m2R * S.γ + 2 * β_tot / m1R ≤ 4 / m1R ≤ 1!
          have hγβ_comb : m2R * S.γ + 2 * β_tot / m1R ≤ 1 := by
            have hm1_ge4 : (4 : ℝ) ≤ m1R := Nat.cast_le.mpr (by omega : 4 ≤ Z.card - 1)
            have hmul2 : m2R * S.γ * m1R + 2 * β_tot ≤ 4 := by linarith
            have hdiv : (m2R * S.γ * m1R + 2 * β_tot) / m1R ≤ 1 := by
              rw [div_le_one hm1R_pos]; linarith
            have hsplit : m2R * S.γ + 2 * β_tot / m1R = (m2R * S.γ * m1R + 2 * β_tot) / m1R := by
              field_simp [hm1R_pos.ne']
            linarith
          have hnonneg_nm : 0 ≤ (((n - Z.card : ℕ) : ℝ) + α_tot) / m1R :=
            div_nonneg (add_nonneg (Nat.cast_nonneg _) hα_tot_nn) hm1R_pos.le
          have hm2_ge3 : (3 : ℝ) ≤ m2R := Nat.cast_le.mpr (by omega : 3 ≤ Z.card - 2)
          have hrew : 2 + m2R * S.γ - (((n - Z.card : ℕ) : ℝ) + α_tot - 2 * β_tot) / m1R =
              2 + (m2R * S.γ + 2 * β_tot / m1R) - (((n - Z.card : ℕ) : ℝ) + α_tot) / m1R := by
            field_simp [hm1R_pos.ne']; ring
          linarith
      rw [hc3] at hsum_half
      have hsub3 : ((Z.card - 3 : ℕ) : ℝ) = mR - 3 := by dsimp [mR]; rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub3] at hsum_half
      linarith [hω'_val, hfZZZ_le, hsum_half]
  · -- Edge-load bound: edgeLoad W e ≤ mR!
    intro e
    by_cases heG : e ∈ G.edgeFinset
    · have heq := hEdge_eq e heG
      have hψ0 : 0 ≤ ∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e :=
        Finset.sum_nonneg fun z _ ↦ S.hψ_nn z e
      linarith
    · have h0 : edgeLoad W e = 0 :=
        edgeLoad_eq_zero_of_not_mem_edgeSet hW_supp (by rwa [mem_edgeFinset] at heG)
      rw [h0, NNReal.coe_zero]; exact hmR_pos.le
  · -- Uncovered weight bound: ∑_{e ∈ E(G)} (mR - edgeLoad W e) ≤ mR * a!
    have hcongr : ∑ e ∈ G.edgeFinset, (mR - (edgeLoad W e : ℝ)) =
        ∑ e ∈ G.edgeFinset, ∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e :=
      Finset.sum_congr rfl fun e heG ↦ by linarith [hEdge_eq e heG]
    rw [hcongr]
    have hswap : ∑ e ∈ G.edgeFinset, ∑ z ∈ Z.filter (fun z ↦ z ∉ e), S.ψ_z z e =
        ∑ z ∈ Z, ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e), S.ψ_z z e := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    calc
      ∑ z ∈ Z, ∑ e ∈ G.edgeFinset.filter (fun e ↦ z ∉ e), S.ψ_z z e
        ≤ ∑ _z ∈ Z, (a : ℝ) := Finset.sum_le_sum fun z hz ↦ S.hψ_sum z hz
      _ = mR * (a : ℝ) := by simp [mR, nsmul_eq_mul]

end TwinTemplateAndLargeZ

end Erdos76
