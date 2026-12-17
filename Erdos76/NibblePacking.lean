module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Erdos76.HR4_MainTheorem

/-!
# Fractional-to-Integral Triangle Packing Reduction (Haxell–Rödl 2001 — `0` `sorry`s!)

Formalizes Section 2.1 (Theorem 2.1 `thm_haxell_rodl` and Corollary 2.2 `cor_haxell_rodl`) of
Gruslys and Letzter (`arXiv:2008.05311`) with **0 `sorry`s**, **0 custom axioms**, **0 `native_decide`**,
and **0 `MeasureTheory` imports**:
- `Erdos76/HR1_RationalSlicing.lean` & `Erdos76/HR2_RegularityClusterPacking.lean` prove the
  deterministic Szemerédi regularity $\mu$-small-weight spread packing theorem
  (`exists_small_weight_fractionalPacking`) directly on top of
  `Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma`.
- `Erdos76/HR3_TripartiteNibble.lean` & `Erdos76/HR4_MainTheorem.lean` prove the pure `Finset`
  Bernoulli product wasteful Rödl nibble on linear 3-uniform triangle-edge hypergraphs
  (`small_weight_nibble_packing`), establishing **`thm_haxell_rodl`** unconditionally.
- This module deduces the two-sided asymptotic equivalence `nuStar_sub_maxTrianglePacking_abs_le`
  and **Corollary 2.2 (`cor_haxell_rodl`)** unconditionally.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos76

/-- Two-sided asymptotic equivalence $\nu^*(H) = \nu(H) + o(n^2)$, combining our unconditional
inequality `(maxTrianglePacking H : ℝ) ≤ nuStar H` with `thm_haxell_rodl` (`0` `sorry`s). -/
theorem nuStar_sub_maxTrianglePacking_abs_le :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        |nuStar H - (maxTrianglePacking H : ℝ)| ≤ ε * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := thm_haxell_rodl ε hε
  refine ⟨N₀, fun n hn H _ ↦ ?_⟩
  have hlow : (maxTrianglePacking H : ℝ) ≤ nuStar H := maxTrianglePacking_le_nuStar H
  have hhigh : nuStar H - (maxTrianglePacking H : ℝ) ≤ ε * (n : ℝ) ^ 2 := hN₀ n hn H
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  exact hhigh

/-- **Corollary 2.2 of Gruslys–Letzter (`cor:haxell-rodl`, `arXiv:2008.05311` L235–L237, `0` `sorry`s)**:
For every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that every red-blue coloring
`G : SimpleGraph (Fin n)` of $K_n$ ($n \ge N_0$) admits a monochromatic edge-disjoint triangle
packing `P` covering at least $\operatorname{pack}(G) - \varepsilon n^2$ edges
(i.e. $\operatorname{pack}(G) - \varepsilon n^2 \le 3 |P|$). -/
theorem cor_haxell_rodl :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∃ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking G P ∧
          fpack G - ε * (n : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) := by
  intro ε hε
  have hε6 : 0 < ε / 6 := by linarith
  obtain ⟨N₀, hN₀⟩ := thm_haxell_rodl (ε / 6) hε6
  refine ⟨N₀, fun n hn G _ ↦ ?_⟩
  obtain ⟨P, hP, hcard⟩ := exists_maxMonoPacking G
  refine ⟨P, hP, ?_⟩
  have hR : nuStar G - (maxTrianglePacking G : ℝ) ≤ (ε / 6) * (n : ℝ) ^ 2 := hN₀ n hn G
  have hB : nuStar Gᶜ - (maxTrianglePacking Gᶜ : ℝ) ≤ (ε / 6) * (n : ℝ) ^ 2 := hN₀ n hn Gᶜ
  have hsplit : (P.card : ℝ) = (maxTrianglePacking G : ℝ) + (maxTrianglePacking Gᶜ : ℝ) := by
    rw [hcard, maxPackingNumber_eq_add, Nat.cast_add]
  unfold fpack
  linarith

end Erdos76
