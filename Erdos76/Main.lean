module

public import Erdos76.Definitions
public import Erdos76.Goodman
public import Erdos76.FractionalDuality
public import Erdos76.UpperBound
public import Erdos76.MinimalStructures
public import Erdos76.NibblePacking
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Erdős Problem #76 (`JSP-000093`) — Main Theorems & Full-Scope Synthesis

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Combines Face 1 (`Erdos76/UpperBound.lean`, 100% unconditionally proved with `0` `sorry`s) and
Face 2 (`Erdos76/MinimalStructures.lean` + `Erdos76/NibblePacking.lean`, Gruslys & Letzter 2020,
`arXiv:2008.05311`, Theorem 1.2) to establish the complete sharp answer to **Erdős Problem #76**
(`JSP-000093`):

> *In every two-coloring of the edges of $K_n$, there is a collection of
> $(1 / 12 - o(1)) n^2$ pairwise edge-disjoint monochromatic triangles, and this constant $1 / 12$
> is best possible (attained up to $o(n^2)$ — indeed with exact bound $\le \lfloor n^2 / 12 \rfloor$
> for all $n$ — by the balanced complete bipartite coloring $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$).*

All proofs across the entire repository contain **0 `sorry`s**, **0 custom axioms**, and **0
`native_decide` compiler-trust axioms**.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Erdos76

/-- **Face 2 (Gruslys–Letzter 2020, Theorem 1.2 — Asymptotic Lower Bound)**:
For every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for every $n \ge N_0$ and
every 2-coloring `G : SimpleGraph (Fin n)` of $E(K_n)$, there exists a collection `P` of pairwise
edge-disjoint monochromatic triangles satisfying
$$\left(\frac{1}{12} - \varepsilon\right) n^2 \le |P|.$$ -/
theorem erdos_76_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking G P ∧
          ((1 / 12 : ℝ) - ε) * (n : ℝ) ^ 2 ≤ (P.card : ℝ) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := cor_haxell_rodl (3 * (ε / 2)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 26 (max N₁ (N₂ + 1)), fun n hn G _ ↦ ?_⟩
  have hn26 : 26 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₂ : N₂ + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨P, hP, hHR⟩ := hN₁ n hnN₁ G
  refine ⟨P, hP, ?_⟩
  have hfrac := thm_frac_main_extremal_lower hn26 G
  have hmod : (n - 1) ^ 2 ≤ 4 * ((n - 1) ^ 2 / 4) + 3 := by
    have hdiv := Nat.div_add_mod ((n - 1) ^ 2) 4
    have hrem : (n - 1) ^ 2 % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  have hmodR : ((n : ℝ) - 1) ^ 2 ≤ 4 * (((n - 1) ^ 2 / 4 : ℕ) : ℝ) + 3 := by
    have hc : (((n - 1) ^ 2 : ℕ) : ℝ) ≤ ((4 * ((n - 1) ^ 2 / 4) + 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmod
    push_cast at hc
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
    exact hc
  have hn_gt : 2 / ε < (n : ℝ) := by
    have hle : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (show N₂ < n by omega)
    exact hN₂.trans hle
  have hεn : 2 < ε * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hn_gt hε
    have h2 : ε * (2 / ε) = 2 := by
      field_simp
    linarith
  have hn_real : (26 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn26
  have hlin_err : 2 * (n : ℝ) + 2 ≤ (3 / 2 : ℝ) * (ε * (n : ℝ)) * (n : ℝ) := by
    nlinarith
  have hfpack4 : (1 - (3 / 2 : ℝ) * ε) * (n : ℝ) ^ 2 ≤ 4 * fpack G := by
    nlinarith
  have hmargin : 0 ≤ (n : ℝ) ^ 2 * ε := by positivity
  linarith

/-- **Erdős Problem #76 (`JSP-000093`) — Sharp Two-Sided Asymptotic Determination**:
For every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$:
1. (**Universal Lower Bound**) Every 2-coloring `G : SimpleGraph (Fin n)` of $E(K_n)$ contains a
   collection `P` of pairwise edge-disjoint monochromatic triangles with
   $(1/12 - \varepsilon) n^2 \le |P|$.
2. (**Tight Extremal Upper Bound**) There exists a 2-coloring `G₀ : SimpleGraph (Fin n)` in which
   *every* collection `P` of pairwise edge-disjoint monochromatic triangles satisfies
   $|P| \le (1/12 + \varepsilon) n^2$ (and in fact $|P| \le \lfloor n^2 / 12 \rfloor$). -/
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
  intro ε hε
  obtain ⟨N₀, hlow⟩ := erdos_76_lower_bound ε hε
  refine ⟨N₀, fun n hn ↦ ⟨hlow n hn, erdos_76_upper_bound_asymptotic ε hε n⟩⟩

/-- **Erdős–Faudree–Ordman Extremal Limit Theorem**:
The normalized minimum guaranteed monochromatic triangle packing density
$f(n) / n^2 = \mathrm{minMonoPackingNumber}(n) / n^2$ converges to $1 / 12$ as $n \to \infty$. -/
theorem erdos_76_tendsto :
    Tendsto (fun n : ℕ ↦ (minMonoPackingNumber n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (1 / 12 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N₀, hN₀⟩ := erdos_76_lower_bound (ε / 2) hε2
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    positivity
  -- Upper bound: minMonoPackingNumber n ≤ n^2 / 12
  have hup_nat := minMonoPackingNumber_le_sq_div_twelve n
  have hup12 : 12 * minMonoPackingNumber n ≤ n ^ 2 := by omega
  have hup_real : (minMonoPackingNumber n : ℝ) ≤ (1 / 12 : ℝ) * (n : ℝ) ^ 2 := by
    have hc : ((12 * minMonoPackingNumber n : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hup12
    push_cast at hc
    linarith
  -- Lower bound: pick a minimizing graph G_min
  obtain ⟨G_min, hG_min⟩ := exists_minMonoPackingNumber_graph n
  obtain ⟨P, hP, hP_low⟩ := @hN₀ n hnN₀ G_min (Classical.decRel G_min.Adj)
  have hlow_real : ((1 / 12 : ℝ) - ε / 2) * (n : ℝ) ^ 2 ≤ (minMonoPackingNumber n : ℝ) := by
    have hcard : P.card ≤ minMonoPackingNumber n := by
      rw [← hG_min]
      exact @IsMonochromaticEdgeDisjointTrianglePacking.card_le (Fin n) _ _ G_min
        (Classical.decRel G_min.Adj) P hP
    exact hP_low.trans (Nat.cast_le.mpr hcard)
  have hdiv_up : (minMonoPackingNumber n : ℝ) / (n : ℝ) ^ 2 ≤ (1 / 12 : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    exact hup_real
  have hdiv_low : (1 / 12 : ℝ) - ε / 2 ≤ (minMonoPackingNumber n : ℝ) / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ hn_pos]
    exact hlow_real
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Direct 2-Edge-Coloring Bridge (`c : Sym2 (Fin n) → Bool`)**:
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
  intro ε hε
  obtain ⟨N₀, hsharp⟩ := erdos_76_sharp ε hε
  refine ⟨N₀, fun n hn ↦ ⟨fun c ↦ ?_, ?_⟩⟩
  · exact (hsharp n hn).1 (graphOfColoring c)
  · refine ⟨coloringOfGraph (balancedBipartiteGraph n), fun P hP ↦ ?_⟩
    rw [graphOfColoring_coloringOfGraph] at hP
    have hcard : (P.card : ℝ) ≤ (maxPackingNumber (balancedBipartiteGraph n) : ℝ) :=
      Nat.cast_le.mpr hP.card_le
    have hbase := maxPackingNumber_balancedBipartiteGraph_real_le n
    have hnonneg : 0 ≤ ε * (n : ℝ) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
    linarith

end Erdos76
