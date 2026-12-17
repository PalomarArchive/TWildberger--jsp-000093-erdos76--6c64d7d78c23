module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Erdős Problem #76 (`JSP-000093`) — Challenge Specification

Unconditional challenge statements for [Erdős Problem #76](https://www.erdosproblems.com/76)
(`JSP-000093`, Erdős–Faudree–Ordman; resolved mathematically by Gruslys and Letzter,
*Monochromatic triangle packings in red-blue graphs*, `arXiv:2008.05311`, 2020, and
*Fractional triangle packings in almost complete graphs*, `arXiv:2008.05313`, 2020):

> *How many pairwise edge-disjoint monochromatic triangles are guaranteed in every two-coloring of
> the edges of the complete graph $K_n$?*

This challenge specification imports stock Mathlib exclusively (`0` project imports, `0` `sorry`s
in definitions).
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Erdos76Challenge

/-- A 2-coloring of unordered vertex pairs (`true` = red, `false` = blue). -/
abbrev TwoEdgeColoring (V : Type*) : Type _ := Sym2 V → Bool

/-- The red `SimpleGraph V` induced by a 2-coloring `c : Sym2 V → Bool`. -/
def graphOfColoring {V : Type*} (c : TwoEdgeColoring V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c s(u, v) = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelGraphOfColoring {V : Type*} (c : TwoEdgeColoring V) [DecidableEq V] :
    DecidableRel (graphOfColoring c).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ c s(u, v) = true))

/-- `T` is a monochromatic triangle in the 2-coloring `(G, Gᶜ)` of `K_V`. -/
def IsMonochromaticTriangle {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T

/-- Finset of all monochromatic triangles in the 2-coloring `(G, Gᶜ)`. -/
def monoTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3

/-- A family `P` of vertex subsets is pairwise edge-disjoint if any two distinct members share
at most one vertex. -/
def IsEdgeDisjointFamily {V : Type*} [DecidableEq V] (P : Finset (Finset V)) : Prop :=
  (P : Set (Finset V)).Pairwise fun T₁ T₂ ↦ (T₁ ∩ T₂).card ≤ 1

instance instDecidableIsEdgeDisjointFamily {V : Type*} [DecidableEq V]
    (P : Finset (Finset V)) : Decidable (IsEdgeDisjointFamily P) := by
  unfold IsEdgeDisjointFamily
  infer_instance

/-- `P` is a collection of pairwise edge-disjoint monochromatic triangles in `(G, Gᶜ)`. -/
def IsMonochromaticEdgeDisjointTrianglePacking {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, IsMonochromaticTriangle G T) ∧ IsEdgeDisjointFamily P

/-- Finset of all monochromatic edge-disjoint triangle packings in `(G, Gᶜ)`. -/
def monoTrianglePackings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Finset V)) :=
  (monoTriangles G).powerset.filter IsEdgeDisjointFamily

/-- Maximum number of pairwise edge-disjoint monochromatic triangles in the 2-coloring `(G, Gᶜ)`. -/
def maxPackingNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (monoTrianglePackings G).sup Finset.card

/-- The Erdős–Faudree–Ordman extremal function $f(n)$: the largest number of pairwise edge-disjoint
monochromatic triangles guaranteed to exist in *every* 2-coloring of $E(K_n)$. -/
noncomputable def minMonoPackingNumber (n : ℕ) : ℕ :=
  sInf (Set.range fun G : SimpleGraph (Fin n) ↦ by
    classical exact maxPackingNumber G)

/-- **Gruslys–Letzter Asymptotic Lower Bound (`arXiv:2008.05311`, Theorem 1.2)**:
For every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and
every 2-coloring `G : SimpleGraph (Fin n)` of $E(K_n)$, there exists a collection `P` of pairwise
edge-disjoint monochromatic triangles satisfying $(1/12 - \varepsilon) n^2 \le |P|$. -/
theorem erdos_76_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking G P ∧
          ((1 / 12 : ℝ) - ε) * (n : ℝ) ^ 2 ≤ (P.card : ℝ) := by
  sorry

/-- **Erdős Problem #76 (`JSP-000093`) — Sharp Two-Sided Asymptotic Determination**:
For every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$,
every 2-coloring of $E(K_n)$ admits at least $(1/12 - \varepsilon) n^2$ pairwise edge-disjoint
monochromatic triangles, and there exists a 2-coloring in which every such packing has size at most
$(1/12 + \varepsilon) n^2$. -/
theorem erdos_76_sharp :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking G P ∧
          ((1 / 12 : ℝ) - ε) * (n : ℝ) ^ 2 ≤ (P.card : ℝ)) ∧
      (∃ (G₀ : SimpleGraph (Fin n)) (_ : DecidableRel G₀.Adj),
        ∀ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking G₀ P →
          (P.card : ℝ) ≤ ((1 / 12 : ℝ) + ε) * (n : ℝ) ^ 2) := by
  sorry

/-- **Erdős–Faudree–Ordman Extremal Limit Theorem**:
The normalized guaranteed packing number $f(n) / n^2 = \mathrm{minMonoPackingNumber}(n) / n^2$
converges to $1 / 12$ as $n \to \infty$. -/
theorem erdos_76_tendsto :
    Tendsto (fun n : ℕ ↦ (minMonoPackingNumber n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  sorry

/-- **Direct Boolean 2-Edge-Coloring Resolution (`c : Sym2 (Fin n) → Bool`)**:
Sharp two-sided resolution of Erdős Problem #76 phrased directly over arbitrary Boolean 2-colorings
`c : Sym2 (Fin n) → Bool` of the edges of $K_n$. -/
theorem erdos_76_sharp_two_coloring :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∀ c : TwoEdgeColoring (Fin n),
        ∃ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking (graphOfColoring c) P ∧
          ((1 / 12 : ℝ) - ε) * (n : ℝ) ^ 2 ≤ (P.card : ℝ)) ∧
      (∃ c₀ : TwoEdgeColoring (Fin n),
        ∀ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking (graphOfColoring c₀) P →
          (P.card : ℝ) ≤ ((1 / 12 : ℝ) + ε) * (n : ℝ) ^ 2) := by
  sorry

end Erdos76Challenge
