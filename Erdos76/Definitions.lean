module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Erdős Problem #76 (`JSP-000093`) — Foundational Definitions & Equivalences

Formalizes the core graph-theoretic and linear-programming objects for **Erdős Problem #76**
(Erdős–Faudree–Ordman; resolved by Gruslys and Letzter, *Monochromatic triangle packings in
red-blue graphs*, `arXiv:2008.05311`, 2020):

> *How many edge-disjoint monochromatic triangles are guaranteed in a two-coloring of the edges
> of a complete graph $K_n$?*

## Design Highlights

1. **Idiomatic Mathlib Representation + Explicit 2-Coloring Bridge:**
   A 2-coloring of $E(K_V)$ is represented by a `SimpleGraph V` `G` (red edges) together with its
   complement `Gᶜ` (blue edges). We also provide `TwoEdgeColoring V := Sym2 V → Bool`,
   `graphOfColoring`, and `coloringOfGraph`, proving an exact round-trip equivalence so theorem
   statements can be read either over `SimpleGraph (Fin n)` or over `Sym2 (Fin n) → Bool`.
2. **Monochromatic Triangles & Edge-Disjointness:**
   We prove that no 3-set can be both a red and a blue triangle, that every red triangle is
   automatically edge-disjoint from every blue triangle, and that vertex-intersection `≤ 1` is
   equivalent to disjointness of non-diagonal `Sym2 V` edge sets (`triangleEdges`).
3. **Color-Splitting Identity (`maxPackingNumber_eq_add`):**
   Because red and blue edge sets are disjoint, the maximum monochromatic edge-disjoint triangle
   packing number splits additively:
   `maxPackingNumber G = maxTrianglePacking G + maxTrianglePacking Gᶜ`.
4. **Fractional Triangle Packings (`nuStar` and `fpack`):**
   Defines non-negative triangle weights `w : Finset V → ℝ≥0` with edge load `≤ 1`, proves
   boundedness and non-emptiness of the feasible weight set, defines `nuStar H` ($\nu^*(H)$) and
   Gruslys–Letzter's scaled functional `fpack G = 3 * (nuStar G + nuStar Gᶜ)` ($\operatorname{pack}(G)$),
   and introduces bipartiteness-defect and pentagon-blow-up predicates.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section TwoColoringBridge

variable {V : Type*}

/-- A 2-coloring of unordered vertex pairs (`true` = red, `false` = blue). -/
abbrev TwoEdgeColoring (V : Type*) : Type _ := Sym2 V → Bool

/-- The red `SimpleGraph V` induced by a 2-coloring `c : Sym2 V → Bool`. -/
def graphOfColoring (c : TwoEdgeColoring V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c s(u, v) = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelGraphOfColoring (c : TwoEdgeColoring V) [DecidableEq V] :
    DecidableRel (graphOfColoring c).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ c s(u, v) = true))

@[simp]
lemma graphOfColoring_adj (c : TwoEdgeColoring V) (u v : V) :
    (graphOfColoring c).Adj u v ↔ u ≠ v ∧ c s(u, v) = true :=
  Iff.rfl

@[simp]
lemma graphOfColoring_compl_adj (c : TwoEdgeColoring V) (u v : V) :
    (graphOfColoring c)ᶜ.Adj u v ↔ u ≠ v ∧ c s(u, v) = false := by
  simp only [compl_adj, graphOfColoring_adj]
  constructor
  · rintro ⟨hne, hnot⟩
    refine ⟨hne, ?_⟩
    cases hc : c s(u, v)
    · rfl
    · exact False.elim (hnot ⟨hne, hc⟩)
  · rintro ⟨hne, hfalse⟩
    refine ⟨hne, ?_⟩
    rintro ⟨_, htrue⟩
    rw [hfalse] at htrue
    cases htrue

/-- Canonical 2-coloring `Sym2 V → Bool` extracted from a decidable `SimpleGraph V`. -/
def coloringOfGraph (G : SimpleGraph V) [DecidableRel G.Adj] : TwoEdgeColoring V :=
  Sym2.lift ⟨fun u v ↦ decide (G.Adj u v), fun u v ↦ by simp [G.adj_comm]⟩

@[simp]
lemma graphOfColoring_coloringOfGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphOfColoring (coloringOfGraph G) = G := by
  ext u v
  simp only [graphOfColoring_adj, coloringOfGraph, Sym2.lift_mk, decide_eq_true_eq,
    and_iff_right_iff_imp]
  exact G.ne_of_adj

end TwoColoringBridge

/-! ### Triangle Edges and Edge-Disjointness -/

section Triangles

variable {V : Type*}

/-- The set of non-loop unordered edges `s(u, v)` spanned by a vertex subset `T : Finset V`. -/
def triangleEdges [DecidableEq V] (T : Finset V) : Finset (Sym2 V) :=
  T.sym2.filter (fun e ↦ ¬ e.IsDiag)

@[simp]
lemma mem_triangleEdges_iff [DecidableEq V] {T : Finset V} {u v : V} :
    s(u, v) ∈ triangleEdges T ↔ u ≠ v ∧ u ∈ T ∧ v ∈ T := by
  simp [triangleEdges, mem_sym2_iff, Sym2.mk_isDiag_iff, and_comm]

lemma triangleEdges_mono [DecidableEq V] {T₁ T₂ : Finset V} (h : T₁ ⊆ T₂) :
    triangleEdges T₁ ⊆ triangleEdges T₂ := by
  refine filter_subset_filter _ (sym2_mono h)

lemma triangleEdges_card_of_card_three [DecidableEq V] {T : Finset V} (hT : T.card = 3) :
    (triangleEdges T).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  have hEq : triangleEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_triangleEdges_iff, mem_insert, mem_singleton, Sym2.eq, Sym2.rel_iff']
      constructor
      · rintro ⟨hne, (rfl | rfl | rfl), (rfl | rfl | rfl)⟩ <;> aesop
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, by simp, by simp⟩
        · exact ⟨hab.symm, by simp, by simp⟩
        · exact ⟨hac, by simp, by simp⟩
        · exact ⟨hac.symm, by simp, by simp⟩
        · exact ⟨hbc, by simp, by simp⟩
        · exact ⟨hbc.symm, by simp, by simp⟩
  rw [hEq]
  refine card_eq_three.mpr ⟨s(a, b), s(a, c), s(b, c), ?_, ?_, ?_, rfl⟩
  · simp [Sym2.eq, hac, hbc, hab.symm]
  · simp [Sym2.eq, hab, hac, hbc]
  · simp [Sym2.eq, hab, hac, hbc.symm]

lemma triangleEdges_subset_edgeFinset [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {T : Finset V} (hT : H.IsClique T) :
    triangleEdges T ⊆ H.edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_triangleEdges_iff] at he
    rw [mem_edgeFinset, mem_edgeSet]
    exact hT he.2.1 he.2.2 he.1

/-- Two vertex sets share at most one vertex iff they span disjoint edge sets. -/
lemma card_inter_le_one_iff_disjoint_triangleEdges [DecidableEq V] {T₁ T₂ : Finset V} :
    (T₁ ∩ T₂).card ≤ 1 ↔ Disjoint (triangleEdges T₁) (triangleEdges T₂) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_triangleEdges_iff] at he₁ he₂
      have hu : u ∈ T₁ ∩ T₂ := mem_inter.mpr ⟨he₁.2.1, he₂.2.1⟩
      have hv : v ∈ T₁ ∩ T₂ := mem_inter.mpr ⟨he₁.2.2, he₂.2.2⟩
      have hsub : ({u, v} : Finset V) ⊆ T₁ ∩ T₂ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard := (card_pair he₁.1).symm.trans_le (card_le_card hsub)
      omega
  · intro h
    by_contra! hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
    rw [mem_inter] at hu hv
    exact h (mem_triangleEdges_iff.mpr ⟨huv, hu.1, hv.1⟩)
      (mem_triangleEdges_iff.mpr ⟨huv, hu.2, hv.2⟩)

/-- `T` is a red triangle in the 2-coloring represented by `G`. -/
abbrev IsRedTriangle (G : SimpleGraph V) (T : Finset V) : Prop :=
  G.IsNClique 3 T

/-- `T` is a blue triangle in the 2-coloring represented by `G` (a 3-clique in `Gᶜ`). -/
abbrev IsBlueTriangle (G : SimpleGraph V) (T : Finset V) : Prop :=
  Gᶜ.IsNClique 3 T

/-- `T` is a monochromatic triangle in the 2-coloring `(G, Gᶜ)` of `K_V`. -/
def IsMonochromaticTriangle (G : SimpleGraph V) (T : Finset V) : Prop :=
  G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T

lemma IsMonochromaticTriangle.card_eq {G : SimpleGraph V} {T : Finset V}
    (h : IsMonochromaticTriangle G T) : T.card = 3 := by
  rcases h with hR | hB
  · exact hR.card_eq
  · exact hB.card_eq

/-- A red clique and a blue clique share at most one vertex. -/
lemma card_inter_le_one_of_isClique_compl [DecidableEq V] {G : SimpleGraph V}
    {T₁ T₂ : Finset V} (hR : G.IsClique T₁) (hB : Gᶜ.IsClique T₂) :
    (T₁ ∩ T₂).card ≤ 1 := by
  by_contra! hgt
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
  rw [mem_inter] at hu hv
  have hadj : G.Adj u v := hR hu.1 hv.1 huv
  have hcadj : Gᶜ.Adj u v := hB hu.2 hv.2 huv
  exact (compl_adj G u v |>.mp hcadj).2 hadj

lemma disjoint_triangleEdges_of_isClique_compl [DecidableEq V] {G : SimpleGraph V}
    {T₁ T₂ : Finset V} (hR : G.IsClique T₁) (hB : Gᶜ.IsClique T₂) :
    Disjoint (triangleEdges T₁) (triangleEdges T₂) :=
  card_inter_le_one_iff_disjoint_triangleEdges.mp (card_inter_le_one_of_isClique_compl hR hB)

/-- No 3-element vertex set can simultaneously be a red triangle and a blue triangle. -/
lemma not_isRedTriangle_and_isBlueTriangle {G : SimpleGraph V} {T : Finset V} :
    ¬ (G.IsNClique 3 T ∧ Gᶜ.IsNClique 3 T) := by
  classical
  rintro ⟨hR, hB⟩
  have hle := card_inter_le_one_of_isClique_compl hR.isClique hB.isClique
  rw [inter_self, hR.card_eq] at hle
  omega

/-- Finset of all monochromatic triangles in the 2-coloring `(G, Gᶜ)`. -/
def monoTriangles [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V) :=
  G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3

lemma disjoint_red_blue_cliqueFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (G.cliqueFinset 3) (Gᶜ.cliqueFinset 3) := by
  rw [Finset.disjoint_left]
  intro T hR hB
  rw [mem_cliqueFinset_iff] at hR hB
  exact not_isRedTriangle_and_isBlueTriangle ⟨hR, hB⟩

@[simp]
lemma mem_monoTriangles_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} :
    T ∈ monoTriangles G ↔ IsMonochromaticTriangle G T := by
  simp [monoTriangles, IsMonochromaticTriangle, mem_cliqueFinset_iff]

lemma card_monoTriangles [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (monoTriangles G).card = (G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card :=
  card_union_of_disjoint (disjoint_red_blue_cliqueFinset G)

end Triangles

/-! ### Edge-Disjoint Triangle Packings & Color-Splitting Theorem -/

section Packings

variable {V : Type*}

/-- A family `P` of vertex subsets is pairwise edge-disjoint if any two distinct members share
at most one vertex. -/
def IsEdgeDisjointFamily [DecidableEq V] (P : Finset (Finset V)) : Prop :=
  (P : Set (Finset V)).Pairwise fun T₁ T₂ ↦ (T₁ ∩ T₂).card ≤ 1

instance instDecidableIsEdgeDisjointFamily [DecidableEq V] (P : Finset (Finset V)) :
    Decidable (IsEdgeDisjointFamily P) := by
  unfold IsEdgeDisjointFamily
  infer_instance

lemma isEdgeDisjointFamily_iff_disjoint_edges [DecidableEq V] {P : Finset (Finset V)} :
    IsEdgeDisjointFamily P ↔
      (P : Set (Finset V)).Pairwise (fun T₁ T₂ ↦ Disjoint (triangleEdges T₁) (triangleEdges T₂)) := by
  simp only [IsEdgeDisjointFamily, Set.Pairwise, card_inter_le_one_iff_disjoint_triangleEdges]

lemma IsEdgeDisjointFamily.subset [DecidableEq V] {P Q : Finset (Finset V)}
    (hQ : IsEdgeDisjointFamily Q) (hPQ : P ⊆ Q) : IsEdgeDisjointFamily P :=
  hQ.mono (Finset.coe_subset.mpr hPQ)

@[simp]
lemma isEdgeDisjointFamily_empty [DecidableEq V] :
    IsEdgeDisjointFamily (∅ : Finset (Finset V)) := by
  simp [IsEdgeDisjointFamily]

/-- `P` is a collection of pairwise edge-disjoint triangles in `H`. -/
def IsTrianglePacking [DecidableEq V] (H : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, H.IsNClique 3 T) ∧ IsEdgeDisjointFamily P

/-- `P` is a collection of pairwise edge-disjoint monochromatic triangles in `(G, Gᶜ)`. -/
def IsMonochromaticEdgeDisjointTrianglePacking [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, IsMonochromaticTriangle G T) ∧ IsEdgeDisjointFamily P

lemma isTrianglePacking_empty [DecidableEq V] (H : SimpleGraph V) :
    IsTrianglePacking H ∅ :=
  ⟨by simp, isEdgeDisjointFamily_empty⟩

lemma isMonoPacking_empty [DecidableEq V] (G : SimpleGraph V) :
    IsMonochromaticEdgeDisjointTrianglePacking G ∅ :=
  ⟨by simp, isEdgeDisjointFamily_empty⟩

/-- Union of a red triangle packing and a blue triangle packing is always a monochromatic
edge-disjoint triangle packing, because red and blue edges never overlap. -/
lemma IsTrianglePacking.union_compl [DecidableEq V] {G : SimpleGraph V}
    {P_R P_B : Finset (Finset V)}
    (hR : IsTrianglePacking G P_R) (hB : IsTrianglePacking Gᶜ P_B) :
    IsMonochromaticEdgeDisjointTrianglePacking G (P_R ∪ P_B) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    rw [mem_union] at hT
    rcases hT with hTR | hTB
    · exact Or.inl (hR.1 T hTR)
    · exact Or.inr (hB.1 T hTB)
  · intro T₁ hT₁ T₂ hT₂ hne
    simp only [mem_coe, mem_union] at hT₁ hT₂
    rcases hT₁ with h₁R | h₁B <;> rcases hT₂ with h₂R | h₂B
    · exact hR.2 h₁R h₂R hne
    · exact card_inter_le_one_of_isClique_compl (hR.1 T₁ h₁R).isClique (hB.1 T₂ h₂B).isClique
    · rw [inter_comm]
      exact card_inter_le_one_of_isClique_compl (hR.1 T₂ h₂R).isClique (hB.1 T₁ h₁B).isClique
    · exact hB.2 h₁B h₂B hne

lemma IsTrianglePacking.disjoint_compl [DecidableEq V] {G : SimpleGraph V}
    {P_R P_B : Finset (Finset V)}
    (hR : IsTrianglePacking G P_R) (hB : IsTrianglePacking Gᶜ P_B) :
    Disjoint P_R P_B := by
  rw [Finset.disjoint_left]
  intro T hTR hTB
  exact not_isRedTriangle_and_isBlueTriangle ⟨hR.1 T hTR, hB.1 T hTB⟩

/-- Finset of all edge-disjoint triangle packings in `H`. -/
def trianglePackings [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    Finset (Finset (Finset V)) :=
  (H.cliqueFinset 3).powerset.filter IsEdgeDisjointFamily

/-- Finset of all monochromatic edge-disjoint triangle packings in `(G, Gᶜ)`. -/
def monoTrianglePackings [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (Finset V)) :=
  (monoTriangles G).powerset.filter IsEdgeDisjointFamily

@[simp]
lemma mem_trianglePackings_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {P : Finset (Finset V)} :
    P ∈ trianglePackings H ↔ IsTrianglePacking H P := by
  simp [trianglePackings, IsTrianglePacking, subset_iff, mem_cliqueFinset_iff]

@[simp]
lemma mem_monoTrianglePackings_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : Finset (Finset V)} :
    P ∈ monoTrianglePackings G ↔ IsMonochromaticEdgeDisjointTrianglePacking G P := by
  simp [monoTrianglePackings, IsMonochromaticEdgeDisjointTrianglePacking, subset_iff]

lemma trianglePackings_nonempty [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (trianglePackings H).Nonempty :=
  ⟨∅, (mem_trianglePackings_iff H).mpr (isTrianglePacking_empty H)⟩

lemma monoTrianglePackings_nonempty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (monoTrianglePackings G).Nonempty :=
  ⟨∅, (mem_monoTrianglePackings_iff G).mpr (isMonoPacking_empty G)⟩

/-- $\nu(H)$: the maximum number of pairwise edge-disjoint triangles in `H`. -/
def maxTrianglePacking [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  (trianglePackings H).sup Finset.card

/-- $\nu_{\mathrm{mono}}(G)$: the maximum number of pairwise edge-disjoint monochromatic triangles
in the 2-coloring `(G, Gᶜ)`. -/
def maxPackingNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (monoTrianglePackings G).sup Finset.card

lemma IsTrianglePacking.card_le [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset V)}
    (hP : IsTrianglePacking H P) : P.card ≤ maxTrianglePacking H :=
  le_sup ((mem_trianglePackings_iff H).mpr hP)

lemma IsMonochromaticEdgeDisjointTrianglePacking.card_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset V)}
    (hP : IsMonochromaticEdgeDisjointTrianglePacking G P) : P.card ≤ maxPackingNumber G :=
  le_sup ((mem_monoTrianglePackings_iff G).mpr hP)

lemma exists_maxTrianglePacking [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ P : Finset (Finset V), IsTrianglePacking H P ∧ P.card = maxTrianglePacking H := by
  obtain ⟨P, hP, hmax⟩ := exists_max_image (trianglePackings H) Finset.card
    (trianglePackings_nonempty H)
  refine ⟨P, (mem_trianglePackings_iff H).mp hP, ?_⟩
  apply le_antisymm (le_sup hP)
  exact Finset.sup_le fun Q hQ ↦ hmax Q hQ

lemma exists_maxMonoPacking [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Finset (Finset V),
      IsMonochromaticEdgeDisjointTrianglePacking G P ∧ P.card = maxPackingNumber G := by
  obtain ⟨P, hP, hmax⟩ := exists_max_image (monoTrianglePackings G) Finset.card
    (monoTrianglePackings_nonempty G)
  refine ⟨P, (mem_monoTrianglePackings_iff G).mp hP, ?_⟩
  apply le_antisymm (le_sup hP)
  exact Finset.sup_le fun Q hQ ↦ hmax Q hQ

/-- **Color-Splitting Identity**: Because red triangles use only red edges and blue triangles use
only blue edges, the maximum monochromatic edge-disjoint triangle packing size equals the sum of
the maximum red triangle packing size and the maximum blue triangle packing size. -/
theorem maxPackingNumber_eq_add [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxPackingNumber G = maxTrianglePacking G + maxTrianglePacking Gᶜ := by
  apply le_antisymm
  · obtain ⟨P, hP, hcard⟩ := exists_maxMonoPacking G
    rw [← hcard]
    let P_R := P.filter (fun T ↦ G.IsNClique 3 T)
    let P_B := P.filter (fun T ↦ Gᶜ.IsNClique 3 T)
    have hPR : IsTrianglePacking G P_R :=
      ⟨fun T hT ↦ (mem_filter.mp hT).2, hP.2.subset (filter_subset _ P)⟩
    have hPB : IsTrianglePacking Gᶜ P_B :=
      ⟨fun T hT ↦ (mem_filter.mp hT).2, hP.2.subset (filter_subset _ P)⟩
    have hunion : P = P_R ∪ P_B := by
      ext T
      simp only [P_R, P_B, mem_union, mem_filter]
      refine ⟨fun hT ↦ ?_, fun hT ↦ hT.elim And.left And.left⟩
      rcases hP.1 T hT with hR | hB
      · exact Or.inl ⟨hT, hR⟩
      · exact Or.inr ⟨hT, hB⟩
    have hdisj : Disjoint P_R P_B := hPR.disjoint_compl hPB
    rw [hunion, card_union_of_disjoint hdisj]
    exact Nat.add_le_add hPR.card_le hPB.card_le
  · obtain ⟨P_R, hPR, hcardR⟩ := exists_maxTrianglePacking G
    obtain ⟨P_B, hPB, hcardB⟩ := exists_maxTrianglePacking Gᶜ
    rw [← hcardR, ← hcardB, ← card_union_of_disjoint (hPR.disjoint_compl hPB)]
    exact (hPR.union_compl hPB).card_le

/-- The Erdős–Faudree–Ordman extremal function $f(n)$: the largest number of pairwise edge-disjoint
monochromatic triangles guaranteed to exist in *every* 2-coloring of $E(K_n)$. -/
noncomputable def minMonoPackingNumber (n : ℕ) : ℕ :=
  sInf (Set.range fun G : SimpleGraph (Fin n) ↦ by
    classical exact maxPackingNumber G)

lemma minMonoPackingNumber_le (n : ℕ) (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj] :
    minMonoPackingNumber n ≤ maxPackingNumber G := by
  unfold minMonoPackingNumber
  have hEq : (@maxPackingNumber (Fin n) _ _ G (Classical.decRel G.Adj)) =
      (@maxPackingNumber (Fin n) _ _ G inst) := by
    rw [Subsingleton.elim (Classical.decRel G.Adj) inst]
  rw [← hEq]
  exact Nat.sInf_le ⟨G, rfl⟩

lemma exists_minMonoPackingNumber_graph (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      (@maxPackingNumber (Fin n) _ _ G (Classical.decRel G.Adj)) = minMonoPackingNumber n := by
  have hne : (Set.range fun G : SimpleGraph (Fin n) ↦ by
      classical exact maxPackingNumber G).Nonempty := ⟨_, ⟨⊥, rfl⟩⟩
  exact Nat.sInf_mem hne

lemma le_minMonoPackingNumber_iff (n k : ℕ) :
    k ≤ minMonoPackingNumber n ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], k ≤ maxPackingNumber G := by
  constructor
  · intro hk G _
    exact hk.trans (minMonoPackingNumber_le n G)
  · intro hall
    obtain ⟨G, hG⟩ := exists_minMonoPackingNumber_graph n
    rw [← hG]
    exact @hall G (Classical.decRel G.Adj)

end Packings

/-! ### Fractional Triangle Packings (`nuStar` and Gruslys–Letzter's `fpack`) -/

section FractionalPackings

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total weight placed on an unordered edge `e : Sym2 V` by a triangle weight function `w`. -/
def edgeLoad (w : Finset V → ℝ≥0) (e : Sym2 V) : ℝ≥0 :=
  ∑ T : Finset V with e ∈ triangleEdges T, w T

/-- Total number of weighted triangles $\sum_T w(T)$. -/
def fractionalWeight (w : Finset V → ℝ≥0) : ℝ :=
  ∑ T : Finset V, (w T : ℝ)

/-- Total edge weight $\omega(H) = \sum_{e} \omega(e)$ (Gruslys–Letzter Section 2.1). -/
def fractionalEdgeSize (w : Finset V → ℝ≥0) : ℝ :=
  ∑ e : Sym2 V, (edgeLoad w e : ℝ)

/-- `w : Finset V → ℝ≥0` is a fractional triangle packing in `H` if its support lies in the
3-cliques of `H` and every edge has total load at most `1`. -/
def IsFractionalTrianglePacking (H : SimpleGraph V) (w : Finset V → ℝ≥0) : Prop :=
  (∀ T : Finset V, w T ≠ 0 → H.IsNClique 3 T) ∧ (∀ e : Sym2 V, edgeLoad w e ≤ 1)

/-- `w : Finset V → ℝ≥0` is a fractional monochromatic triangle packing in `(G, Gᶜ)` if its
support lies in monochromatic triangles and every edge has total load at most `1`. -/
def IsFractionalMonoTrianglePacking (G : SimpleGraph V) (w : Finset V → ℝ≥0) : Prop :=
  (∀ T : Finset V, w T ≠ 0 → IsMonochromaticTriangle G T) ∧ (∀ e : Sym2 V, edgeLoad w e ≤ 1)

lemma isFractionalTrianglePacking_zero (H : SimpleGraph V) :
    IsFractionalTrianglePacking H 0 := by
  refine ⟨by simp, fun e ↦ ?_⟩
  simp [edgeLoad]

lemma isFractionalMonoTrianglePacking_zero (G : SimpleGraph V) :
    IsFractionalMonoTrianglePacking G 0 := by
  refine ⟨by simp, fun e ↦ ?_⟩
  simp [edgeLoad]

lemma edgeLoad_eq_zero_of_not_mem_edgeSet {H : SimpleGraph V} {w : Finset V → ℝ≥0}
    (hsupp : ∀ T, w T ≠ 0 → H.IsNClique 3 T) {e : Sym2 V} (he : e ∉ H.edgeSet) :
    edgeLoad w e = 0 := by
  unfold edgeLoad
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  rw [mem_filter] at hT
  by_contra hw
  have hcl := hsupp T hw
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_triangleEdges_iff] at hT
    exact he (hcl.isClique hT.2.2.1 hT.2.2.2 hT.2.1)

lemma IsFractionalTrianglePacking.weight_le_one {H : SimpleGraph V} {w : Finset V → ℝ≥0}
    (hw : IsFractionalTrianglePacking H w) (T : Finset V) : w T ≤ 1 := by
  by_cases h0 : w T = 0
  · simp [h0]
  · have hcl := hw.1 T h0
    obtain ⟨a, b, c, hab, _, _, rfl⟩ := is3Clique_iff.mp hcl
    have hmem : s(a, b) ∈ triangleEdges ({a, b, c} : Finset V) := by
      simp [hab.ne]
    have hle : w {a, b, c} ≤ edgeLoad w s(a, b) := by
      unfold edgeLoad
      exact Finset.single_le_sum (fun _ _ ↦ zero_le) (mem_filter.mpr ⟨mem_univ _, hmem⟩)
    exact hle.trans (hw.2 s(a, b))

omit [DecidableEq V] in
lemma fractionalWeight_nonneg (w : Finset V → ℝ≥0) : 0 ≤ fractionalWeight w :=
  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

lemma IsFractionalTrianglePacking.fractionalWeight_le_card_univ
    {H : SimpleGraph V} {w : Finset V → ℝ≥0} (hw : IsFractionalTrianglePacking H w) :
    fractionalWeight w ≤ ((Finset.univ : Finset (Finset V)).card : ℝ) := by
  unfold fractionalWeight
  calc
    ∑ T : Finset V, (w T : ℝ) ≤ ∑ _T : Finset V, (1 : ℝ) := by
      refine Finset.sum_le_sum fun T _ ↦ ?_
      exact_mod_cast hw.weight_le_one T
    _ = ((Finset.univ : Finset (Finset V)).card : ℝ) := by simp

lemma fractionalPackingWeights_nonempty (H : SimpleGraph V) :
    {x : ℝ | ∃ w, IsFractionalTrianglePacking H w ∧ fractionalWeight w = x}.Nonempty :=
  ⟨0, 0, isFractionalTrianglePacking_zero H, by simp [fractionalWeight]⟩

lemma fractionalPackingWeights_bddAbove (H : SimpleGraph V) :
    BddAbove {x : ℝ | ∃ w, IsFractionalTrianglePacking H w ∧ fractionalWeight w = x} := by
  refine ⟨((Finset.univ : Finset (Finset V)).card : ℝ), ?_⟩
  rintro x ⟨w, hw, rfl⟩
  exact hw.fractionalWeight_le_card_univ

/-- $\nu^*(H)$: the maximum total weight of a fractional triangle packing in `H`. -/
noncomputable def nuStar (H : SimpleGraph V) : ℝ :=
  sSup {x : ℝ | ∃ w, IsFractionalTrianglePacking H w ∧ fractionalWeight w = x}

lemma nuStar_nonneg (H : SimpleGraph V) : 0 ≤ nuStar H := by
  refine le_csSup (fractionalPackingWeights_bddAbove H) ?_
  exact ⟨0, isFractionalTrianglePacking_zero H, by simp [fractionalWeight]⟩

lemma IsFractionalTrianglePacking.fractionalWeight_le_nuStar
    {H : SimpleGraph V} {w : Finset V → ℝ≥0} (hw : IsFractionalTrianglePacking H w) :
    fractionalWeight w ≤ nuStar H :=
  le_csSup (fractionalPackingWeights_bddAbove H) ⟨w, hw, rfl⟩

/-- Gruslys–Letzter's edge-scaled monochromatic fractional packing functional:
$\operatorname{pack}(G) = 3 (\nu^*(G_R) + \nu^*(G_B))$ (Equation (1) in `arXiv:2008.05311`). -/
noncomputable def fpack (G : SimpleGraph V) : ℝ :=
  3 * (nuStar G + nuStar Gᶜ)

lemma fpack_nonneg (G : SimpleGraph V) : 0 ≤ fpack G := by
  unfold fpack
  have h1 := nuStar_nonneg G
  have h2 := nuStar_nonneg Gᶜ
  linarith

end FractionalPackings

/-! ### Structural Distance & Pentagon Blow-Up Predicates (Gruslys–Letzter Sections 2, 4, 5) -/

section StructuralPredicates

variable {V : Type*}

/-- Number of edges of `H` having both endpoints inside `X` or both outside `X`. -/
def bipartiteCutDefect [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) : ℕ :=
  (H.edgeFinset.filter (fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (u ∈ X ↔ v ∈ X), fun u v ↦ by simp [Iff.comm]⟩ e)).card

/-- A graph `H` is `k`-close to bipartite (for real threshold `k`, e.g. `n / 8`) if there exists a
vertex cut `X : Finset V` with at most `k` intra-part edges of `H`. -/
def IsCloseToBipartite [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℝ) : Prop :=
  ∃ X : Finset V, (bipartiteCutDefect H X : ℝ) ≤ k

/-- `(G, part)` is a pentagon blow-up (Gruslys–Letzter Example 2.3 & Section 5) if `part : V → Fin 5`
partitions `V` into 5 non-empty blobs $A_0, \dots, A_4$ such that edges between $A_i$ and
$A_{i+1 \pmod 5}$ are red (`G.Adj`) and edges between $A_i$ and $A_{i+2 \pmod 5}$ are blue
(`¬ G.Adj`). -/
def IsPentagonBlowup (G : SimpleGraph V) (part : V → Fin 5) : Prop :=
  Function.Surjective part ∧
  (∀ u v : V, (part v - part u = 1 ∨ part v - part u = 4) → G.Adj u v) ∧
  (∀ u v : V, (part v - part u = 2 ∨ part v - part u = 3) → ¬ G.Adj u v)

/-- `G` is one edge-flip away from a pentagon blow-up with vertex partition `part : V → Fin 5`. -/
def IsOneFlipPentagonBlowup (G : SimpleGraph V) (part : V → Fin 5) : Prop :=
  ∃ G' : SimpleGraph V, IsPentagonBlowup G' part ∧
    ∃ u₀ v₀ : V, u₀ ≠ v₀ ∧
      ∀ u v : V, (G.Adj u v ↔ G'.Adj u v) ∨ s(u, v) = s(u₀, v₀)

end StructuralPredicates

end Erdos76
