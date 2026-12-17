module

public import Erdos76.Definitions
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Goodman's Theorem (1959) on Total Monochromatic Triangles

Proves A. W. Goodman's exact degree-sum formula (`Amer. Math. Monthly` **66** (1959), 778–783) for
the total number of monochromatic triangles in any 2-edge-coloring `(G, Gᶜ)` of $K_V$, together
with both the universal lower bound $\ge \frac{n(n-1)(n-5)}{24}$, the sharper even-$n$ lower bound
$\ge \frac{n(n-2)(n-4)}{24}$, and the induced uniform fractional monochromatic triangle packing
of weight $\ge \frac{n(n-1)(n-5)}{24(n-2)}$.

All theorems in this module are proved unconditionally with **0 `sorry`s**.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section GoodmanGeneral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered bichromatic wedges `(v, x, y)` where `v x` is red (`G.Adj v x`) and `v y` is blue
(`Gᶜ.Adj v y`). -/
def bichromaticWedges (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V × V) :=
  Finset.univ.biUnion fun v ↦
    (G.neighborFinset v ×ˢ Gᶜ.neighborFinset v).map
      ⟨fun p ↦ (v, p.1, p.2), fun p₁ p₂ h ↦ by
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at h
        ext <;> simp [h]⟩

@[simp]
lemma mem_bichromaticWedges_iff (G : SimpleGraph V) [DecidableRel G.Adj] {v x y : V} :
    (v, x, y) ∈ bichromaticWedges G ↔ G.Adj v x ∧ Gᶜ.Adj v y := by
  simp [bichromaticWedges]

lemma card_bichromaticWedges (G : SimpleGraph V) [DecidableRel G.Adj] :
    (bichromaticWedges G).card =
      ∑ v : V, G.degree v * (Fintype.card V - 1 - G.degree v) := by
  unfold bichromaticWedges
  rw [card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [card_map, card_product, G.card_neighborFinset_eq_degree,
      Gᶜ.card_neighborFinset_eq_degree, degree_compl]
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [mem_map, mem_product, Prod.exists] at hw₁ hw₂
    obtain ⟨a₁, b₁, _, rfl⟩ := hw₁
    obtain ⟨a₂, b₂, _, heq⟩ := hw₂
    exact huv (Prod.mk.inj heq).1.symm

/-- Underlying 3-element vertex subset of an ordered triple. -/
def wedgeSupport (w : V × V × V) : Finset V :=
  {w.1, w.2.1, w.2.2}

lemma wedgeSupport_mem_nonMono (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V × V × V} (hw : w ∈ bichromaticWedges G) :
    wedgeSupport w ∈ (Finset.univ : Finset V).powersetCard 3 \ monoTriangles G := by
  rcases w with ⟨v, x, y⟩
  rw [mem_bichromaticWedges_iff] at hw
  rcases hw with ⟨hvx, hvy⟩
  have hvx_ne : v ≠ x := G.ne_of_adj hvx
  have hvy_ne : v ≠ y := Gᶜ.ne_of_adj hvy
  have hxy_ne : x ≠ y := by
    intro h
    subst h
    exact (compl_adj G v x |>.mp hvy).2 hvx
  rw [mem_sdiff, mem_powersetCard]
  refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
  · exact card_eq_three.mpr ⟨v, x, y, hvx_ne, hvy_ne, hxy_ne, rfl⟩
  · rw [mem_monoTriangles_iff]
    rintro (hR | hB)
    · have hadj : G.Adj v y := hR.isClique (by simp [wedgeSupport]) (by simp [wedgeSupport]) hvy_ne
      exact (compl_adj G v y |>.mp hvy).2 hadj
    · have hcadj : Gᶜ.Adj v x := hB.isClique (by simp [wedgeSupport]) (by simp [wedgeSupport]) hvx_ne
      exact (compl_adj G v x |>.mp hcadj).2 hvx

/-- Each non-monochromatic 3-vertex subset supports **exact** cardinality 2 in `bichromaticWedges G`. -/
lemma card_bichromaticWedges_fiber (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset V}
    (hT : T ∈ (Finset.univ : Finset V).powersetCard 3 \ monoTriangles G) :
    ((bichromaticWedges G).filter (fun w ↦ wedgeSupport w = T)).card = 2 := by
  rw [mem_sdiff, mem_powersetCard, mem_monoTriangles_iff] at hT
  obtain ⟨⟨_, hcard⟩, hnotMono⟩ := hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
  have hnotR : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    intro h
    exact hnotMono (Or.inl (is3Clique_triple_iff.mpr h))
  have hnotB : ¬ (¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c) := by
    intro h
    apply hnotMono
    right
    rw [is3Clique_triple_iff]
    exact ⟨⟨hab, h.1⟩, ⟨hac, h.2.1⟩, ⟨hbc, h.2.2⟩⟩
  have hmem_sub : ∀ {v x y : V},
      ({v, x, y} : Finset V) = {a, b, c} → v ∈ ({a, b, c} : Finset V) ∧
        x ∈ ({a, b, c} : Finset V) ∧ y ∈ ({a, b, c} : Finset V) := by
    intro v x y heq
    rw [← heq]
    simp
  -- Helper showing a filtered fiber equals an explicit 2-element set when 2 edges have one color
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
  · exact False.elim (hnotR ⟨h1, h2, h3⟩)
  · -- Red: ab, ac; Blue: bc -> wedges are (b, a, c) and (c, a, b)
    have hEq : (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = {a, b, c}) =
        {(b, a, c), (c, a, b)} := by
      rw [Finset.ext_iff]
      intro w
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases w with ⟨v, x, y⟩
      rw [mem_bichromaticWedges_iff, compl_adj]
      dsimp only [wedgeSupport]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hvx, hvy_ne, hnvy⟩, hset⟩
        have ⟨hv, hx, hy⟩ := hmem_sub hset
        simp only [mem_insert, mem_singleton] at hv hx hy
        rcases hv with rfl | rfl | rfl <;>
          rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl
        all_goals
          try exact False.elim (G.ne_of_adj hvx rfl)
          try exact False.elim (hvy_ne rfl)
          try exact False.elim (hnvy h1)
          try exact False.elim (hnvy h2)
          try exact False.elim (hnvy h1.symm)
          try exact False.elim (hnvy h2.symm)
          try exact False.elim (h3 hvx)
          try exact False.elim (h3 hvx.symm)
        · left; exact ⟨rfl, rfl, rfl⟩
        · right; exact ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨⟨h1.symm, hbc, h3⟩, ?_⟩
          ext z; simp [or_left_comm]
        · refine ⟨⟨h2.symm, hbc.symm, fun h ↦ h3 h.symm⟩, ?_⟩
          ext z; simp [or_comm, or_left_comm]
    rw [hEq, card_pair]
    simp [hbc]
  · -- Red: ab, bc; Blue: ac -> wedges are (a, b, c) and (c, b, a)
    have hEq : (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = {a, b, c}) =
        {(a, b, c), (c, b, a)} := by
      rw [Finset.ext_iff]
      intro w
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases w with ⟨v, x, y⟩
      rw [mem_bichromaticWedges_iff, compl_adj]
      dsimp only [wedgeSupport]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hvx, hvy_ne, hnvy⟩, hset⟩
        have ⟨hv, hx, hy⟩ := hmem_sub hset
        simp only [mem_insert, mem_singleton] at hv hx hy
        rcases hv with rfl | rfl | rfl <;>
          rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl
        all_goals
          try exact False.elim (G.ne_of_adj hvx rfl)
          try exact False.elim (hvy_ne rfl)
          try exact False.elim (hnvy h1)
          try exact False.elim (hnvy h3)
          try exact False.elim (hnvy h1.symm)
          try exact False.elim (hnvy h3.symm)
          try exact False.elim (h2 hvx)
          try exact False.elim (h2 hvx.symm)
        · left; exact ⟨rfl, rfl, rfl⟩
        · right; exact ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨h1, hac, h2⟩, rfl⟩
        · refine ⟨⟨h3.symm, hac.symm, fun h ↦ h2 h.symm⟩, ?_⟩
          ext z; simp [or_comm, or_left_comm]
    rw [hEq, card_pair]
    simp [hac]
  · -- Red: ab; Blue: ac, bc -> wedges are (a, b, c) and (b, a, c)
    have hEq : (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = {a, b, c}) =
        {(a, b, c), (b, a, c)} := by
      rw [Finset.ext_iff]
      intro w
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases w with ⟨v, x, y⟩
      rw [mem_bichromaticWedges_iff, compl_adj]
      dsimp only [wedgeSupport]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hvx, hvy_ne, hnvy⟩, hset⟩
        have ⟨hv, hx, hy⟩ := hmem_sub hset
        simp only [mem_insert, mem_singleton] at hv hx hy
        rcases hv with rfl | rfl | rfl <;>
          rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl
        all_goals
          try exact False.elim (G.ne_of_adj hvx rfl)
          try exact False.elim (hvy_ne rfl)
          try exact False.elim (hnvy h1)
          try exact False.elim (hnvy h1.symm)
          try exact False.elim (h2 hvx)
          try exact False.elim (h2 hvx.symm)
          try exact False.elim (h3 hvx)
          try exact False.elim (h3 hvx.symm)
        · left; exact ⟨rfl, rfl, rfl⟩
        · right; exact ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨h1, hac, h2⟩, rfl⟩
        · refine ⟨⟨h1.symm, hbc, h3⟩, ?_⟩
          ext z; simp [or_left_comm]
    rw [hEq, card_pair]
    simp [hab]
  · -- Red: ac, bc; Blue: ab -> wedges are (a, c, b) and (b, c, a)
    have hEq : (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = {a, b, c}) =
        {(a, c, b), (b, c, a)} := by
      rw [Finset.ext_iff]
      intro w
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases w with ⟨v, x, y⟩
      rw [mem_bichromaticWedges_iff, compl_adj]
      dsimp only [wedgeSupport]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hvx, hvy_ne, hnvy⟩, hset⟩
        have ⟨hv, hx, hy⟩ := hmem_sub hset
        simp only [mem_insert, mem_singleton] at hv hx hy
        rcases hv with rfl | rfl | rfl <;>
          rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl
        all_goals
          try exact False.elim (G.ne_of_adj hvx rfl)
          try exact False.elim (hvy_ne rfl)
          try exact False.elim (hnvy h2)
          try exact False.elim (hnvy h3)
          try exact False.elim (hnvy h2.symm)
          try exact False.elim (hnvy h3.symm)
          try exact False.elim (h1 hvx)
          try exact False.elim (h1 hvx.symm)
        · left; exact ⟨rfl, rfl, rfl⟩
        · right; exact ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨⟨h2, hab, h1⟩, ?_⟩
          ext z; simp [or_comm]
        · refine ⟨⟨h3, hab.symm, fun h ↦ h1 h.symm⟩, ?_⟩
          ext z; simp [or_comm, or_left_comm]
    rw [hEq, card_pair]
    simp [hab]
  · -- Red: ac; Blue: ab, bc -> wedges are (a, c, b) and (c, a, b)
    have hEq : (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = {a, b, c}) =
        {(a, c, b), (c, a, b)} := by
      rw [Finset.ext_iff]
      intro w
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases w with ⟨v, x, y⟩
      rw [mem_bichromaticWedges_iff, compl_adj]
      dsimp only [wedgeSupport]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hvx, hvy_ne, hnvy⟩, hset⟩
        have ⟨hv, hx, hy⟩ := hmem_sub hset
        simp only [mem_insert, mem_singleton] at hv hx hy
        rcases hv with rfl | rfl | rfl <;>
          rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl
        all_goals
          try exact False.elim (G.ne_of_adj hvx rfl)
          try exact False.elim (hvy_ne rfl)
          try exact False.elim (hnvy h2)
          try exact False.elim (hnvy h2.symm)
          try exact False.elim (h1 hvx)
          try exact False.elim (h1 hvx.symm)
          try exact False.elim (h3 hvx)
          try exact False.elim (h3 hvx.symm)
        · left; exact ⟨rfl, rfl, rfl⟩
        · right; exact ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨⟨h2, hab, h1⟩, ?_⟩
          ext z; simp [or_comm]
        · refine ⟨⟨h2.symm, hbc.symm, fun h ↦ h3 h.symm⟩, ?_⟩
          ext z; simp [or_comm, or_left_comm]
    rw [hEq, card_pair]
    simp [hac]
  · -- Red: bc; Blue: ab, ac -> wedges are (b, c, a) and (c, b, a)
    have hEq : (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = {a, b, c}) =
        {(b, c, a), (c, b, a)} := by
      rw [Finset.ext_iff]
      intro w
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases w with ⟨v, x, y⟩
      rw [mem_bichromaticWedges_iff, compl_adj]
      dsimp only [wedgeSupport]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hvx, hvy_ne, hnvy⟩, hset⟩
        have ⟨hv, hx, hy⟩ := hmem_sub hset
        simp only [mem_insert, mem_singleton] at hv hx hy
        rcases hv with rfl | rfl | rfl <;>
          rcases hx with rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl
        all_goals
          try exact False.elim (G.ne_of_adj hvx rfl)
          try exact False.elim (hvy_ne rfl)
          try exact False.elim (hnvy h3)
          try exact False.elim (hnvy h3.symm)
          try exact False.elim (h1 hvx)
          try exact False.elim (h1 hvx.symm)
          try exact False.elim (h2 hvx)
          try exact False.elim (h2 hvx.symm)
        · left; exact ⟨rfl, rfl, rfl⟩
        · right; exact ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨⟨h3, hab.symm, fun h ↦ h1 h.symm⟩, ?_⟩
          ext z; simp [or_comm, or_left_comm]
        · refine ⟨⟨h3.symm, hac.symm, fun h ↦ h2 h.symm⟩, ?_⟩
          ext z; simp [or_comm, or_left_comm]
    rw [hEq, card_pair]
    simp [hbc]
  · exact False.elim (hnotB ⟨h1, h2, h3⟩)

lemma monoTriangles_subset_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj] :
    monoTriangles G ⊆ (Finset.univ : Finset V).powersetCard 3 := by
  intro T hT
  rw [mem_monoTriangles_iff] at hT
  rw [mem_powersetCard]
  exact ⟨subset_univ T, hT.card_eq⟩

/-- **Goodman's Exact Degree Identity (1959)**:
In any 2-coloring `(G, Gᶜ)` of $K_V$, twice the number of monochromatic triangles plus the sum of
bichromatic vertex-wedge products equals twice $\binom{|V|}{3}$. -/
theorem goodman_exact_identity (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (monoTriangles G).card +
        ∑ v : V, G.degree v * (Fintype.card V - 1 - G.degree v) =
      2 * (Fintype.card V).choose 3 := by
  let nonMono := (Finset.univ : Finset V).powersetCard 3 \ monoTriangles G
  have hpart : bichromaticWedges G =
      nonMono.biUnion (fun T ↦ (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = T)) := by
    ext w
    simp only [mem_biUnion, mem_filter]
    constructor
    · intro hw
      exact ⟨wedgeSupport w, wedgeSupport_mem_nonMono G hw, hw, rfl⟩
    · rintro ⟨_, _, hw, _⟩
      exact hw
  have hdisj : (nonMono : Set (Finset V)).PairwiseDisjoint
      (fun T ↦ (bichromaticWedges G).filter (fun w ↦ wedgeSupport w = T)) := by
    intro T₁ _ T₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.symm.trans hw₂.2)
  have hwedges : (bichromaticWedges G).card = 2 * nonMono.card := by
    rw [hpart, card_biUnion hdisj]
    calc
      ∑ T ∈ nonMono, ((bichromaticWedges G).filter (fun w ↦ wedgeSupport w = T)).card
        = ∑ _T ∈ nonMono, 2 := Finset.sum_congr rfl fun T hT ↦ card_bichromaticWedges_fiber G hT
      _ = nonMono.card * 2 := by simp
      _ = 2 * nonMono.card := Nat.mul_comm _ _
  rw [← card_bichromaticWedges G, hwedges]
  have hsub := monoTriangles_subset_powersetCard G
  have hsum : nonMono.card + (monoTriangles G).card = (Fintype.card V).choose 3 := by
    dsimp only [nonMono]
    rw [card_sdiff_add_card_eq_card hsub, card_powersetCard, card_univ]
  omega

end GoodmanGeneral

/-! ### Goodman's Lower Bounds on `Fin n` and Uniform Fractional Packing -/

section GoodmanBounds

private lemma six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  rcases n with _ | _ | _ | m
  · decide
  · decide
  · decide
  · have hdesc : (m + 3).descFactorial 3 = (m + 3) * (m + 2) * (m + 1) := by
      simp [Nat.descFactorial_succ]
      ring
    have hdf := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hfac, hdesc] at hdf
    simpa [Nat.add_sub_cancel] using hdf.symm

/-- **Goodman's Universal Lower Bound (`ℕ` form)**:
For every $n \in \mathbb{N}$ and every 2-coloring `G : SimpleGraph (Fin n)` of $K_n$,
$n(n - 1)(n - 5) \le 24 \, |\mathcal{T}_{\mathrm{mono}}(G)|$. -/
theorem goodman_lower_bound_nat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    n * (n - 1) * (n - 5) ≤ 24 * (monoTriangles G).card := by
  by_cases hn : n < 5
  · have h0 : n - 5 = 0 := Nat.sub_eq_zero_of_le hn.le
    simp [h0]
  · have hn5 : 5 ≤ n := Nat.le_of_not_lt hn
    have hid := goodman_exact_identity G
    rw [Fintype.card_fin] at hid
    have hdeg_le : ∀ v : Fin n, 4 * (G.degree v * (n - 1 - G.degree v)) ≤ (n - 1) ^ 2 := by
      intro v
      have hlt : G.degree v < n := by
        simpa [Fintype.card_fin] using G.degree_lt_card_verts v
      have hle : G.degree v ≤ n - 1 := Nat.le_sub_one_of_lt hlt
      zify [hle]
      nlinarith [sq_nonneg (2 * (G.degree v : ℤ) - ((n - 1 : ℕ) : ℤ))]
    have hsum_le :
        4 * ∑ v : Fin n, G.degree v * (n - 1 - G.degree v) ≤ n * (n - 1) ^ 2 := by
      rw [Finset.mul_sum]
      calc
        ∑ v : Fin n, 4 * (G.degree v * (n - 1 - G.degree v))
          ≤ ∑ _v : Fin n, (n - 1) ^ 2 := Finset.sum_le_sum fun v _ ↦ hdeg_le v
        _ = n * (n - 1) ^ 2 := by simp
    have hchoose := six_mul_choose_three n
    have h12 : 24 * (monoTriangles G).card +
        3 * (4 * ∑ v : Fin n, G.degree v * (n - 1 - G.degree v)) =
        4 * (n * (n - 1) * (n - 2)) := by
      calc
        24 * (monoTriangles G).card +
            3 * (4 * ∑ v : Fin n, G.degree v * (n - 1 - G.degree v))
          = 12 * (2 * (monoTriangles G).card +
              ∑ v : Fin n, G.degree v * (n - 1 - G.degree v)) := by ring
        _ = 12 * (2 * n.choose 3) := by rw [hid]
        _ = 4 * (6 * n.choose 3) := by ring
        _ = 4 * (n * (n - 1) * (n - 2)) := by rw [hchoose]
    zify [hn5, (by omega : 1 ≤ n), (by omega : 2 ≤ n)] at h12 hsum_le ⊢
    nlinarith

/-- **Goodman's Lower Bound (`ℝ` form)**:
For every $n \in \mathbb{N}$ and every 2-coloring `G : SimpleGraph (Fin n)`,
$\frac{n(n - 1)(n - 5)}{24} \le |\mathcal{T}_{\mathrm{mono}}(G)|$. -/
theorem goodman_lower_bound_real {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5)) / 24 ≤ ((monoTriangles G).card : ℝ) := by
  by_cases hn : 5 ≤ n
  · have hnat := goodman_lower_bound_nat G
    have hcast : ((n * (n - 1) * (n - 5) : ℕ) : ℝ) ≤ ((24 * (monoTriangles G).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hn] at hcast
    push_cast at hcast
    linarith
  · have hlt : n < 5 := Nat.lt_of_not_ge hn
    interval_cases n
    · norm_num
    · norm_num
    · have h0 : (0 : ℝ) ≤ ((monoTriangles G).card : ℝ) := Nat.cast_nonneg _
      linarith [show ((2 : ℝ) * (2 - 1) * (2 - 5)) / 24 ≤ 0 by norm_num]
    · have h0 : (0 : ℝ) ≤ ((monoTriangles G).card : ℝ) := Nat.cast_nonneg _
      linarith [show ((3 : ℝ) * (3 - 1) * (3 - 5)) / 24 ≤ 0 by norm_num]
    · have h0 : (0 : ℝ) ≤ ((monoTriangles G).card : ℝ) := Nat.cast_nonneg _
      linarith [show ((4 : ℝ) * (4 - 1) * (4 - 5)) / 24 ≤ 0 by norm_num]

/-- **Goodman's Sharper Even-$n$ Lower Bound**:
When $n = 2k$ is even, every degree product satisfies $d(2k - 1 - d) \le k(k - 1)$, giving the
tight bound $n(n - 2)(n - 4) \le 24 \, |\mathcal{T}_{\mathrm{mono}}(G)|$ (attained by $K_{k, k}$). -/
theorem goodman_even_lower_bound {k : ℕ} (G : SimpleGraph (Fin (2 * k))) [DecidableRel G.Adj] :
    (2 * k) * (2 * k - 2) * (2 * k - 4) ≤ 24 * (monoTriangles G).card := by
  by_cases hk : k < 2
  · have h0 : 2 * k - 4 = 0 := by omega
    simp [h0]
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt hk
    have hid := goodman_exact_identity G
    rw [Fintype.card_fin] at hid
    have hdeg_le : ∀ v : Fin (2 * k), G.degree v * (2 * k - 1 - G.degree v) ≤ k * (k - 1) := by
      intro v
      have hlt : G.degree v < 2 * k := by
        simpa [Fintype.card_fin] using G.degree_lt_card_verts v
      have hle : G.degree v ≤ 2 * k - 1 := Nat.le_sub_one_of_lt hlt
      by_cases hhalf : G.degree v ≤ k - 1
      · zify [hle, (by omega : 1 ≤ 2 * k), (by omega : 1 ≤ k)] at hhalf ⊢
        nlinarith
      · have hge : k ≤ G.degree v := by omega
        zify [hle, (by omega : 1 ≤ 2 * k), (by omega : 1 ≤ k)] at hge ⊢
        nlinarith
    have hsum_le :
        ∑ v : Fin (2 * k), G.degree v * (2 * k - 1 - G.degree v) ≤ (2 * k) * (k * (k - 1)) := by
      calc
        ∑ v : Fin (2 * k), G.degree v * (2 * k - 1 - G.degree v)
          ≤ ∑ _v : Fin (2 * k), k * (k - 1) := Finset.sum_le_sum fun v _ ↦ hdeg_le v
        _ = (2 * k) * (k * (k - 1)) := by simp
    have hchoose := six_mul_choose_three (2 * k)
    have h12 : 24 * (monoTriangles G).card +
        12 * ∑ v : Fin (2 * k), G.degree v * (2 * k - 1 - G.degree v) =
        4 * ((2 * k) * (2 * k - 1) * (2 * k - 2)) := by
      calc
        24 * (monoTriangles G).card +
            12 * ∑ v : Fin (2 * k), G.degree v * (2 * k - 1 - G.degree v)
          = 12 * (2 * (monoTriangles G).card +
              ∑ v : Fin (2 * k), G.degree v * (2 * k - 1 - G.degree v)) := by ring
        _ = 12 * (2 * (2 * k).choose 3) := by rw [hid]
        _ = 4 * (6 * (2 * k).choose 3) := by ring
        _ = 4 * ((2 * k) * (2 * k - 1) * (2 * k - 2)) := by rw [hchoose]
    zify [hk2, (by omega : 1 ≤ k), (by omega : 1 ≤ 2 * k), (by omega : 2 ≤ 2 * k),
      (by omega : 4 ≤ 2 * k)] at h12 hsum_le ⊢
    nlinarith

/-- Any non-loop edge `e = s(u, v)` in `Fin n` is contained in at most `n - 2` 3-element subsets. -/
lemma card_triangles_containing_edge_le {n : ℕ} {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun T ↦ T.card = 3 ∧ e ∈ triangleEdges T)).card ≤ n - 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    let S := ((Finset.univ : Finset (Fin n)).erase u).erase v
    have hcardS : S.card = n - 2 := by
      have hv : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        mem_erase.mpr ⟨huv.symm, mem_univ v⟩
      rw [card_erase_of_mem hv, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
      omega
    have hsub : (Finset.univ : Finset (Finset (Fin n))).filter
        (fun T ↦ T.card = 3 ∧ s(u, v) ∈ triangleEdges T) ⊆
        S.image (fun w ↦ ({u, v, w} : Finset (Fin n))) := by
      intro T hT
      rw [mem_filter] at hT
      obtain ⟨_, hT3, heT⟩ := hT
      rw [mem_triangleEdges_iff] at heT
      obtain ⟨_, huT, hvT⟩ := heT
      have hv_er : v ∈ T.erase u := mem_erase.mpr ⟨huv.symm, hvT⟩
      have hcard1 : ((T.erase u).erase v).card = 1 := by
        rw [card_erase_of_mem hv_er, card_erase_of_mem huT, hT3]
      obtain ⟨w, hwEq⟩ := card_eq_one.mp hcard1
      have hw_mem : w ∈ (T.erase u).erase v := by rw [hwEq]; simp
      have hw_ne_v : w ≠ v := (mem_erase.mp hw_mem).1
      have hw_ne_u : w ≠ u := (mem_erase.mp (mem_erase.mp hw_mem).2).1
      have hwS : w ∈ S :=
        mem_erase.mpr ⟨hw_ne_v, mem_erase.mpr ⟨hw_ne_u, mem_univ w⟩⟩
      rw [mem_image]
      refine ⟨w, hwS, ?_⟩
      calc
        ({u, v, w} : Finset (Fin n))
          = insert u (insert v ({w} : Finset (Fin n))) := rfl
        _ = insert u (insert v ((T.erase u).erase v)) := by rw [hwEq]
        _ = insert u (T.erase u) := by rw [insert_erase hv_er]
        _ = T := insert_erase huT
    calc
      ((Finset.univ : Finset (Finset (Fin n))).filter
          (fun T ↦ T.card = 3 ∧ s(u, v) ∈ triangleEdges T)).card
        ≤ (S.image (fun w ↦ ({u, v, w} : Finset (Fin n)))).card := card_le_card hsub
      _ ≤ S.card := card_image_le
      _ = n - 2 := hcardS

/-- Uniform fractional triangle packing on `H : SimpleGraph (Fin n)` assigning weight `1 / (n - 2)`
to every triangle of `H`. -/
noncomputable def uniformCliquePacking {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    Finset (Fin n) → ℝ≥0 :=
  fun T ↦ if T ∈ H.cliqueFinset 3 then (1 : ℝ≥0) / Nat.cast (n - 2) else 0

lemma isFractionalTrianglePacking_uniformCliquePacking {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    IsFractionalTrianglePacking H (uniformCliquePacking H) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    by_cases hmem : T ∈ H.cliqueFinset 3
    · exact (mem_cliqueFinset_iff).mp hmem
    · simp [uniformCliquePacking, hmem] at hT
  · intro e
    by_cases hdiag : e.IsDiag
    · have h0 : edgeLoad (uniformCliquePacking H) e = 0 := by
        unfold edgeLoad
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [mem_filter] at hT
        induction e using Sym2.ind with
        | _ u v =>
          have huv := Sym2.mk_isDiag_iff.mp hdiag
          subst huv
          simp at hT
      simp [h0]
    · unfold edgeLoad uniformCliquePacking
      let F := (Finset.univ : Finset (Finset (Fin n))).filter
        (fun T ↦ T.card = 3 ∧ e ∈ triangleEdges T)
      have hle_sum :
          (∑ T : Finset (Fin n) with e ∈ triangleEdges T,
            if T ∈ H.cliqueFinset 3 then (1 : ℝ≥0) / ((n - 2 : ℕ) : ℝ≥0) else 0) ≤
          ∑ _T ∈ F, (1 : ℝ≥0) / ((n - 2 : ℕ) : ℝ≥0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset fun T hT ↦ ?_
        simp only [F, mem_filter, mem_univ, true_and, mem_cliqueFinset_iff] at hT ⊢
        exact ⟨hT.2.card_eq, hT.1⟩
      refine hle_sum.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (F.card : ℝ≥0) ≤ ((n - 2 : ℕ) : ℝ≥0) := by
        exact_mod_cast card_triangles_containing_edge_le (n := n) hdiag
      have hpos : (0 : ℝ≥0) < ((n - 2 : ℕ) : ℝ≥0) := by
        exact_mod_cast (show 0 < n - 2 by omega)
      calc
        (F.card : ℝ≥0) * ((1 : ℝ≥0) / ((n - 2 : ℕ) : ℝ≥0))
          ≤ ((n - 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / ((n - 2 : ℕ) : ℝ≥0)) :=
            mul_le_mul_of_nonneg_right hcard zero_le
        _ = 1 := mul_one_div_cancel hpos.ne'

lemma fractionalWeight_uniformCliquePacking {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    fractionalWeight (uniformCliquePacking H) =
      ((H.cliqueFinset 3).card : ℝ) / (Nat.cast (n - 2) : ℝ) := by
  unfold fractionalWeight uniformCliquePacking
  have hite : ∀ T : Finset (Fin n),
      (((if T ∈ H.cliqueFinset 3 then (1 : ℝ≥0) / Nat.cast (n - 2) else 0) : ℝ≥0) : ℝ) =
      if T ∈ H.cliqueFinset 3 then (1 : ℝ) / (Nat.cast (n - 2) : ℝ) else 0 := by
    intro T
    by_cases hT : T ∈ H.cliqueFinset 3
    · simp only [hT, ↓reduceIte, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
    · simp only [hT, ↓reduceIte, NNReal.coe_zero]
  simp_rw [hite]
  rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]

/-- **Goodman's Fractional Monochromatic Packing Bound**:
Uniformly weighting every monochromatic triangle by `1 / (n - 2)` yields the elementary bound
$\operatorname{pack}(G) \ge \frac{n(n-1)(n-5)}{8(n-2)} = \frac{n^2}{8} - O(n)$ (half of the sharp
Erdős–Gruslys–Letzter bound $\frac{n^2}{4} - O(n)$). -/
theorem goodman_fpack_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5)) / (8 * ((n : ℝ) - 2)) ≤ fpack G := by
  have hR := (isFractionalTrianglePacking_uniformCliquePacking hn G).fractionalWeight_le_nuStar
  have hB := (isFractionalTrianglePacking_uniformCliquePacking hn Gᶜ).fractionalWeight_le_nuStar
  rw [fractionalWeight_uniformCliquePacking] at hR hB
  have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ n by omega)
  rw [hsub2] at hR hB
  have hpos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne : (n : ℝ) - 2 ≠ 0 := hpos.ne'
  have hmono := goodman_lower_bound_real G
  have hcards : ((monoTriangles G).card : ℝ) =
      ((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ) := by
    exact_mod_cast card_monoTriangles G
  rw [hcards] at hmono
  unfold fpack
  have hdiv : (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5)) / 24) / ((n : ℝ) - 2) ≤
      (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) / ((n : ℝ) - 2) :=
    div_le_div_of_nonneg_right hmono hpos.le
  calc
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5)) / (8 * ((n : ℝ) - 2))
      = 3 * ((((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5)) / 24) / ((n : ℝ) - 2)) := by
          field_simp
          ring
    _ ≤ 3 * ((((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) / ((n : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = 3 * (((G.cliqueFinset 3).card : ℝ) / ((n : ℝ) - 2) +
          ((Gᶜ.cliqueFinset 3).card : ℝ) / ((n : ℝ) - 2)) := by
          rw [add_div]
    _ ≤ 3 * (nuStar G + nuStar Gᶜ) := by linarith

end GoodmanBounds

end Erdos76
