# Erdős Problem #76 (`JSP-000093`) — Monochromatic Triangle Packings in Red-Blue Graphs

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))¹

> ¹ *This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).*

Clean-room **Lean 4.36.0** formalization of **Erdős Problem #76** (`JSP-000093`), establishing the sharp extremal bound $(1 + o(1)) n^2 / 12$ on the number of pairwise edge-disjoint monochromatic triangles guaranteed in any two-coloring of the edges of $K_n$ (Vytautas Gruslys and Shoham Letzter, *Monochromatic triangle packings in red-blue graphs*, [arXiv:2008.05311](https://arxiv.org/abs/2008.05311), and *Fractional triangle packings in almost complete graphs*, [arXiv:2008.05313](https://arxiv.org/abs/2008.05313), 2020).

## Module Layout & Verification Status

| Module | Status | Description |
| :--- | :---: | :--- |
| `Challenge.lean` | **Challenge spec** | Stock-Mathlib challenge statements (`Erdos76Challenge.erdos_76_lower_bound`, `erdos_76_sharp`, `erdos_76_tendsto`, `erdos_76_sharp_two_coloring`) for Palomar / `lake comparator`. |
| `Solution.lean` | **`0` `sorry`s** | Palomar solution module discharging all four `Challenge.lean` statements unconditionally via `Erdos76.Main` (`comparator.json`). |
| `Erdos76/Definitions.lean` | **`0` `sorry`s** | 2-colored $K_n$ via `SimpleGraph` + `TwoEdgeColoring` bijection (`Sym2 V → Bool`), monochromatic triangles, edge-disjoint packings, additive color-splitting (`maxPackingNumber_eq_add`), fractional packings (`nuStar`, `fpack`), bipartiteness defect, and pentagon blow-ups. |
| `Erdos76/Goodman.lean` | **`0` `sorry`s** | Goodman's (1959) exact degree-sum identity (`goodman_exact_identity`), universal & even-$n$ monochromatic triangle lower bounds (`goodman_lower_bound_nat`, `goodman_even_lower_bound`), and uniform fractional packing lower bound (`goodman_fpack_lower_bound`). |
| `Erdos76/FractionalDuality.lean` | **`0` `sorry`s** | Edge-load double counting (`fractionalEdgeSize_eq_three_mul_weight`), integral-to-fractional embedding, Weak LP Duality (`weak_lp_duality`), convex combinations, and Keevash–Sudakov / Gruslys–Letzter Observation 2.5 (`fpack_averaging`, `exists_deleteVertex_fpack_density_le`). |
| `Erdos76/UpperBound.lean` | **`0` `sorry`s** | **Face 1 Complete Proof:** Tight finite & asymptotic upper bounds (`erdos_76_upper_bound_exact`, `erdos_76_upper_bound_asymptotic`, `minMonoPackingNumber_le_sq_div_twelve`) via $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$, plus exact fractional value `fpack (balancedBipartiteGraph n) = ⌊(n - 1)^2 / 4⌋` ($n \ge 6$). |
| `Erdos76/PentagonBase.lean` & `Erdos76/Pentagon.lean` | **`0` `sorry`s** | **Pillar B (Pentagons — 100% Unconditional):** Complete formalization of `arXiv:2008.05311` §5 & Appendices A–B (`prop_AB_*`, `prop_ABC`, `prop_pentagon_packing_{a,b}`, Lemmas 5.5–5.8 including formal repair of `L1374`, Table 1 `thm_pentagon`, and **Lemma 2.11 `lem_pentagon`**). |
| `Erdos76/AlmostBipartite.lean` | **`0` `sorry`s** | **Pillar B (Almost-Bipartite — 100% `0` `sorry`s given `NFourHyp`):** Cyclic interval slicing, `prop_min_four_applicable` (Prop 4.1), `prop_cover_k_triangles` (Prop 4.2), `prop_almost_bip_extremal_bound_of_n_four` (§6 `L725–L734`), and **Lemma 2.7 `lem_almost_bip_step_of_n_four`**. |
| `Erdos76/MinimalStructures.lean` | **`0` `sorry`s** | Iterated chain extraction (`exists_low_fpack_chain`), instantiation of Pillars B, C (`thm_n_four`), and D (`lem_computer`), and complete unconditional proofs of Theorems 2.6 & 2.4 (`thm_frac_main_almost_extremal`, `thm_frac_main_extremal_lower`). |
| `Erdos76/HR1..4` & `NibblePacking.lean` | **`0` `sorry`s** | **Pillar A (100% Unconditional):** Complete formalization of Haxell–Rödl (2001) Theorem 1 for $K_3$ (`thm_haxell_rodl`) via Szemerédi Regularity + Triangle Counting + 3-uniform Rödl nibble, and Corollary 2.2 (`cor_haxell_rodl`). |
| `Erdos76/NFour1..3c` & `Lemma1Soundness.lean` | **`0` `sorry`s** | **Pillar C (100% Unconditional):** Companion paper `arXiv:2008.05313` Theorem 1.1 / 2.8 (`thm_n_four`), including 72,704 exact rational LP certificates and 1,066,419 DAG steps verified in Lean's pure kernel (`0` `native_decide`). |
| `Erdos76/AlmostBipSmallN.lean` & `Lemma2Soundness.lean` | **`0` `sorry`s** | **Pillar D (100% Unconditional):** `arXiv:2008.05311` Lemma 2.10 (`lem_computer`), chaining pure-kernel verified `Lvl_0..17` + `L18Cover` certificate shards with analytical $n = 18 \dots 22$ ($k \le 2$) induction (`0` `native_decide`). |
| `Erdos76/Main.lean` | **`0` `sorry`s** | Unconditional proofs of `erdos_76_lower_bound`, `erdos_76_sharp`, `erdos_76_tendsto` ($f(n)/n^2 \to 1/12$), and `erdos_76_sharp_two_coloring`. |
| `Audit.lean` | **`0` `sorry`s** | Compile-time `collectAxioms` check enforcing `[propext, Classical.choice, Quot.sound]` across all 69 foundational, pillar, and top-level Erdős #76 theorems (`0` `sorryAx`, `0` custom axioms, `0` `Lean.ofReduceBool`). |

## Building & Verifying

```bash
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env leanchecker --fresh Solution
```

See `PROOF_ROADMAP.md` for the full architecture and formal proof repairs discovered during verification.
