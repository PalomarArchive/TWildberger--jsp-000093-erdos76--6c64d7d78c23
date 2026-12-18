# Erdős Problem #76 (`JSP-000093`): Monochromatic Triangle Packings in Red-Blue Complete Graphs — Public Mathematical Exposition and Specification Audit

**Authors:** Tyler Wildberger ([ORCID: `0009-0004-8896-0539`](https://orcid.org/0009-0004-8896-0539)) and Anugya Sood (*Department of Philosophy, The Hebrew University of Jerusalem*, [ORCID: `0009-0007-0497-5998`](https://orcid.org/0009-0007-0497-5998))¹

¹ *This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).*

- **Repository:** [`https://github.com/TWildberger/jsp-000093-erdos76`](https://github.com/TWildberger/jsp-000093-erdos76)
- **Toolchain & Foundation:** `leanprover/lean4:v4.36.0`, stock Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `Apache-2.0`
- **Trusted Axioms:** `[propext, Classical.choice, Quot.sound]` exclusively (`0` `sorry` declarations outside `Challenge.lean`, `0` custom axioms, `0` `native_decide` / `Lean.ofReduceBool`)
- **Primary Mathematical Sources:**
  1. Vytautas Gruslys and Shoham Letzter, *Monochromatic triangle packings in red-blue graphs*, `arXiv:2008.05311v1` (2020) [*Combinatorics, Probability and Computing* **30** (2021), 578–610].
  2. Vytautas Gruslys and Shoham Letzter, *Fractional triangle decompositions in almost complete graphs*, `arXiv:2008.05313v1` (2020).
  3. Penny E. Haxell and Vojtěch Rödl, *Integer and fractional packings in dense graphs*, *Combinatorica* **21** (2001), 13–38 (Theorem 1 for $K_3$).

---

## Abstract and Executive Summary

**Erdős Problem #76** (`JSP-000093`; posed by Erdős, *Discrete Mathematics* **164** (1997), Problem 14, pp. 81–85, and attributed jointly to Erdős, Faudree, and Ordman) asks for the sharp asymptotic minimum number of **pairwise edge-disjoint monochromatic triangles** guaranteed to exist in every two-coloring of the edges of the $n$-vertex complete graph $K_n$. Coloring the edges of a balanced complete bipartite subgraph $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ red and the complementary disjoint union $K_{\lfloor n/2 \rfloor} \sqcup K_{\lceil n/2 \rceil}$ blue eliminates all red triangles while leaving only $\binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2} = \lfloor (n - 1)^2 / 4 \rfloor$ blue edges, thereby capping any edge-disjoint monochromatic triangle packing at $\lfloor (n - 1)^2 / 12 \rfloor \le \lfloor n^2 / 12 \rfloor$ triangles. Erdős conjectured that this balanced bipartite barrier is asymptotically optimal: every red-blue edge-coloring of $K_n$ contains at least $(1/12 - o(1)) n^2$ pairwise edge-disjoint monochromatic triangles. Following intermediate bounds of $(3/55 - o(1)) n^2$ by Erdős, Faudree, Gould, Jacobson, and Lehel (2001) and $(1/12.89 - o(1)) n^2$ by Keevash and Sudakov (2004), together with Tyomkyn's (2020) resolution of the Alon–Linial one-sided co-triangle-free case, Gruslys and Letzter (2020) confirmed Erdős's conjecture across two linked papers (`arXiv:2008.05311` and `arXiv:2008.05313`).

This document serves as the self-contained mathematical exposition and formal specification audit for `jsp-000093-erdos76`, an unconditional `60,639`-line (`490`-module) Lean `4.36.0` formalization discharging all four challenge formulations of Erdős Problem #76 (`erdos_76_lower_bound`, `erdos_76_sharp`, `erdos_76_tendsto`, and `erdos_76_sharp_two_coloring`). Beyond formalizing the complete analytical and probabilistic machinery—including Szemerédi's Regularity Lemma, the Triangle Counting Lemma, and the 3-uniform Rödl nibble underlying Haxell–Rödl's fractional-to-integral theorem—this formalization contributes three standalone advances in extremal combinatorics and high-assurance proof engineering:

1. **Pure-Kernel Verification of Both Computer-Assisted Pillars Without `native_decide` (Section 2).** Both `arXiv:2008.05311` (§3) and `arXiv:2008.05313` (§4) rely on custom external computer searches combining `nauty`/McKay–Piperno canonicalization with floating-point linear-programming solvers and continued-fraction rounding. Rather than importing these results as axioms or evaluating compiled C/FFI binaries via `native_decide` (`Lean.ofReduceBool`), we reify every needed witness as a division-free, static binary trie (`NatTrie` / `TriFastTrie`) reduced purely inside Lean's logical kernel via `@Eq.refl Bool true` (`#print axioms` = `[]`). For `arXiv:2008.05313` (`thm_n_four`), the kernel verifies **`72,704` exact integer-scaled primal-LP witnesses** and **`1,066,419` canonical missing-edge transition steps** across `62,639` canonical templates (`r = 0 \dots 13`). For `arXiv:2008.05311` (`lem_computer`), we verify the branch-and-bound search up to $n = 18$ (`18,062` parent templates across `L_0 \dots L_17`, `180,220` deduplicated shared LP records, and `658` terminal `L_18` cover witnesses) and **replace the top four levels ($n = 19, 20, 21, 22$) of computer search entirely** with a sharp analytical induction for bipartiteness defect $k \le 2$ (`Erdos76/AlmostBipSmallN.lean`).
2. **Discovery, Farkas-Certified Impossibility Proof, and Formal 3-Blob Repair of an Appendix B Edge-Case Gap in `arXiv:2008.05311` (Section 3).** While formalizing Lemma 5.8 (`lem:pentagon-balanced-mistake`, `arXiv:2008.05311` Appendix B.3, TeX lines `1312–1396`), Lean's typechecker exposed a genuine combinatorial obstruction in the final subcase (`L1370–1374`, "No bad configurations, $i = 2$"). Contrary to the reduction invariant stated at `L1318`, the seed packing $\mathcal{T} = \{xyz, uxa, uv_1w_1, \dots, uv_tw_t\}$ deletes two cross-edges $\{xz, xa\} \subseteq A_1 \times A_5$ meeting at $x \in A_5$, where in Table 1's $17$-vertex row $(3, 3, 3, 4, 4)^*$ ($t = 3$) one can have $|A_1| = 3$ and $|A_5| = 4$. We give a 4-line human proof and an explicit 4-edge Farkas dual certificate demonstrating that **no two-blob fractional cross half-packing exists** on $K_{3,4}$ minus two edges incident to the same vertex on the size-$4$ side. We then repair Lemma 5.8 unconditionally in Lean (`Erdos76/Pentagon.lean:3048–3950`) by proving supplemental $5 \times 4$ and $5 \times 5$ two-blob tables (`prop_AB_five_two_edges`) for $t = 4$, and—for $t = 3$—zooming out to the **three-blob chain $(A_1, A_5, A_4)$**, where $A_5 \times A_4$ is completely untouched by $\mathcal{T}$ and absorbs the single zero-load intra-$A_5$ hole left by `valid_3x4_single_hole` via an explicit convex combination (`prop_ABC_three_four_complete`).
3. **Zero-Definition-Hole Specification Boundary and Six-Kernel Replay (Section 4).** Every public definition and theorem in `Challenge.lean` (`141` lines) imports stock Mathlib exclusively, admits both `SimpleGraph (Fin n)` and direct Boolean `Sym2 (Fin n) → Bool` formulations, and is audited line-by-line against vacuity, truncation, or classical/constructive decidability traps. Compile-time `collectAxioms` checks in `Audit.lean` enforce standard foundations across `73` declarations (`69` internal milestones plus all `4` challenge theorems), and `comparator.json` replays the solution inside `bubblewrap` across six independent Lean 4 kernels (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`).

```mermaid
flowchart TD
    subgraph Spec["Public Specification Boundary (Stock Mathlib Only)"]
        CHAL["Challenge.lean & Solution.lean (erdos_76_lower_bound, erdos_76_sharp, erdos_76_tendsto, erdos_76_sharp_two_coloring)"]
    end

    subgraph Face1["Face 1: Extremal Upper Bound"]
        UP["Erdos76/UpperBound.lean: Balanced Bipartite K_{floor(n/2), ceil(n/2)} Bound <= floor((n-1)^2/12)"]
    end

    subgraph PillarA["Pillar A: Fractional-to-Integral"]
        HR["Erdos76/HR1..4 & NibblePacking.lean: Szemeredi Regularity + Triangle Counting + 3-Uniform Nibble"]
    end

    subgraph Synthesis["Inductive Fractional Synthesis (n >= 26)"]
        MIN["Erdos76/MinimalStructures.lean & Main.lean: Keevash-Sudakov Chain + Extremal Lower Bound"]
    end

    subgraph PillarB["Pillar B: Structural Inductions (arXiv:2008.05311 §§4-6, App. A-B)"]
        AB["Erdos76/AlmostBipartite.lean: lem_almost_bip_step (n >= 22)"]
        PENT["Erdos76/PentagonBase.lean & Pentagon.lean: lem_pentagon (n = 17..26) + Formal 3-Blob Repair of App. B L1374"]
    end

    subgraph PillarC["Pillar C: Almost-Complete Graphs (arXiv:2008.05313)"]
        NF["Erdos76/NFour1..3c & Lemma1Soundness.lean: thm_n_four + 72,704 Rational LP & 1,066,419 Kernel DAG Steps"]
    end

    subgraph PillarD["Pillar D: Small-n Dichotomy (arXiv:2008.05311 §3)"]
        COMP["Erdos76/Lemma2Soundness.lean & AlmostBipSmallN.lean: Kernel L_0..L_18 (658 Covers) + Analytical k <= 2 Lift (18..22)"]
    end

    UP --> CHAL
    HR --> Synthesis
    Synthesis --> CHAL
    AB --> Synthesis
    PENT --> Synthesis
    NF --> AB
    NF --> COMP
    COMP --> Synthesis
```

---

## Section 1 — From Goodman (1959) to Fractional Pentagon Blow-Ups and the Haxell–Rödl Nibble

### 1.1 Problem Formulation, Color-Splitting, and the Balanced Bipartite Upper Bound

Fix a finite vertex set $V$ of cardinality $|V| = n$, canonically $V = \operatorname{Fin} n = \{0, 1, \dots, n - 1\}$. Let $\binom{V}{2}$ denote the set of $\binom{n}{2}$ unordered pairs of distinct vertices in $V$ (represented in Mathlib as non-diagonal elements of the symmetric square $\operatorname{Sym2} V$). A **red-blue edge-coloring** of the complete graph $K_V$ assigns one of two colors—**red** (`true`) or **blue** (`false`)—to every edge $e \in \binom{V}{2}$. Equivalently, any two-edge-coloring is uniquely specified by its spanning red simple graph $G = (V, E_R)$ (`SimpleGraph V`), whose complement $G^c = (V, E_B)$ with $E_B = \binom{V}{2} \setminus E_R$ is the spanning blue simple graph. In `Erdos76/Definitions.lean` (`L59–105`), we formalize both representations (`SimpleGraph V` and `TwoEdgeColoring V := Sym2 V → Bool`) together with the inverse maps `graphOfColoring` and `coloringOfGraph` satisfying `graphOfColoring (coloringOfGraph G) = G`.

A $3$-element vertex subset $T \in \binom{V}{3}$ is a **red triangle** if all three of its unordered pairs lie in $E_R$ (`G.IsNClique 3 T`), a **blue triangle** if all three pairs lie in $E_B$ (`Gᶜ.IsNClique 3 T`), and a **monochromatic triangle** (`IsMonochromaticTriangle G T`) if it is either red or blue. A finite family $\mathcal{P} \subseteq \binom{V}{3}$ of monochromatic triangles is **pairwise edge-disjoint** (`IsEdgeDisjointFamily P`) if every two distinct triangles $T_1 \neq T_2$ in $\mathcal{P}$ share no edge—equivalently, $|T_1 \cap T_2| \le 1$ (`card_inter_le_one_iff_disjoint_triangleEdges`, `Erdos76/Definitions.lean:160`). Writing
$$\nu(H) \;=\; \max\bigl\{|\mathcal{P}| : \mathcal{P} \text{ is a family of pairwise edge-disjoint triangles in } H\bigr\}$$
for the **triangle packing number** (`maxTrianglePacking H`) of an uncolored graph $H$, and $\nu_{\mathrm{mono}}(G)$ (`maxPackingNumber G`) for the maximum size of a pairwise edge-disjoint monochromatic triangle packing in $(G, G^c)$, the disjointness of $E_R$ and $E_B$ forces every red triangle to be automatically edge-disjoint from every blue triangle (`card_inter_le_one_of_isClique_compl`). Consequently, monochromatic packing splits additively across colors (`maxPackingNumber_eq_add`, `Erdos76/Definitions.lean:345`):
$$\nu_{\mathrm{mono}}(G) \;=\; \nu(G) + \nu(G^c).$$
The **Erdős–Faudree–Ordman extremal function** (`minMonoPackingNumber n`) is the worst-case guarantee across all two-colorings of $K_n$:
$$f(n) \;:=\; \min_{G \text{ on } \operatorname{Fin} n} \nu_{\mathrm{mono}}(G).$$

To establish the universal upper bound on $f(n)$ (**Face 1**, `Erdos76/UpperBound.lean`), partition $\operatorname{Fin} n$ into $L = \{0, \dots, \lfloor n/2 \rfloor - 1\}$ of size $\lfloor n/2 \rfloor$ and $R = \{\lfloor n/2 \rfloor, \dots, n - 1\}$ of size $\lceil n/2 \rceil = n - \lfloor n/2 \rfloor$, and define `balancedBipartiteGraph n` by coloring all cross-edges $L \times R$ red and all intra-part edges $\binom{L}{2} \cup \binom{R}{2}$ blue:

1. Because `balancedBipartiteGraph n` is bipartite, the pigeonhole principle on two parts rules out any red triangle (`balancedBipartiteGraph_cliqueFree_three`), so $\nu(G_0) = 0$.
2. Every monochromatic triangle in $(G_0, G_0^c)$ is therefore blue, and any $k$ pairwise edge-disjoint blue triangles consume $3k$ distinct blue edges.
3. For every integer $n \ge 1$, the number of blue edges in $G_0^c \cong K_{\lfloor n/2 \rfloor} \sqcup K_{\lceil n/2 \rceil}$ satisfies the exact identity (`compl_balancedBipartiteGraph_card_edgeFinset` and `choose_half_add_choose_compl_eq`, `Erdos76/UpperBound.lean:222–288`):
   $$|E(G_0^c)| \;=\; \binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2} \;=\; \left\lfloor \frac{(n - 1)^2}{4} \right\rfloor.$$

Dividing by $3$ yields, for every $n \ge 1$ (`erdos_76_upper_bound_exact` and `minMonoPackingNumber_le_sq_div_twelve`):
$$f(n) \;\le\; \nu_{\mathrm{mono}}\!\left(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}\right) \;\le\; \left\lfloor \frac{(n - 1)^2}{12} \right\rfloor \;\le\; \left\lfloor \frac{n^2}{12} \right\rfloor.$$

### 1.2 Why Goodman's (1959) Counting Theorem Leaves a Factor-of-Two Gap

At first glance, one might attempt to lower-bound $f(n)$ directly from **Goodman's theorem** (*American Mathematical Monthly* **66** (1959), 778–783), formalized unconditionally in `Erdos76/Goodman.lean`. Let $\mathcal{T}_{\mathrm{mono}}(G) = \mathcal{T}(G) \cup \mathcal{T}(G^c)$ (`monoTriangles G`) denote the set of *all* monochromatic triangles in $(G, G^c)$, and for each vertex $v \in V$, let $d_R(v)$ denote its red degree and $d_B(v) = n - 1 - d_R(v)$ its blue degree. An ordered triple $(v, x, y) \in V^3$ is a **bichromatic wedge** at $v$ (`bichromaticWedges G`) if $vx$ is red and $vy$ is blue. There are $\sum_{v \in V} d_R(v) d_B(v)$ bichromatic wedges in total, and every non-monochromatic $3$-vertex subset $\{a, b, c\}$ supports *exactly two* bichromatic wedges (`card_bichromaticWedges_fiber`, `Erdos76/Goodman.lean:88`). Double-counting yields Goodman's exact identity (`goodman_exact_identity`, `Erdos76/Goodman.lean:295`):
$$2\,|\mathcal{T}_{\mathrm{mono}}(G)| \;+\; \sum_{v \in V} d_R(v)\bigl(n - 1 - d_R(v)\bigr) \;=\; 2\binom{n}{3}.$$
Since $d_R(v)(n - 1 - d_R(v)) \le \lfloor (n - 1)^2 / 4 \rfloor$, every two-coloring of $K_n$ contains at least $\frac{n(n - 1)(n - 5)}{24}$ monochromatic triangles (`goodman_lower_bound_nat`), and at least $\frac{n(n - 2)(n - 4)}{24}$ when $n$ is even (`goodman_even_lower_bound`)—attained with equality by the balanced bipartite coloring $K_{n/2, n/2}$!

Why does Goodman's theorem not immediately resolve Erdős Problem #76? Because **total triangle count does not control edge congestion**. Every edge $e \in \binom{V}{2}$ lies in at most $n - 2$ monochromatic triangles of its own color. Assigning uniform fractional weight $\frac{1}{n - 2}$ to every triangle in $\mathcal{T}_{\mathrm{mono}}(G)$ produces a valid fractional packing (`goodman_fpack_lower_bound`, `Erdos76/Goodman.lean:598`), but its total triangle weight is only
$$\frac{|\mathcal{T}_{\mathrm{mono}}(G)|}{n - 2} \;\ge\; \frac{n(n - 1)(n - 5)}{24(n - 2)} \;=\; \left(\frac{1}{24} - o(1)\right) n^2,$$
which falls short of the true extremal constant $\frac{1}{12} n^2$ by a **factor of $2$**. In $K_{n/2, n/2}$, each blue edge lies in $\frac{n}{2} - 2$ blue triangles rather than $n - 2$, so uniform weight $\frac{2}{n - 4}$ saturates all $\approx \frac{n^2}{4}$ blue edges cleanly; in a general two-coloring, however, red and blue degrees vary wildly from vertex to vertex, requiring non-uniform linear-programming weights tailored to the global geometry of the coloring.

### 1.3 Linear-Programming Relaxation and Keevash–Sudakov Vertex-Deletion Averaging

For any simple graph $H = (V, E)$, let $\mathcal{T}(H)$ denote its set of $3$-cliques. A **fractional triangle packing** in $H$ (`IsFractionalTrianglePacking H w`, `Erdos76/Definitions.lean:380`) is a non-negative weight function $w : \binom{V}{3} \to \mathbb{R}_{\ge 0}$ supported on $\mathcal{T}(H)$ such that for every edge $e \in \binom{V}{2}$, the **edge load** (`edgeLoad w e`) satisfies
$$\omega_w(e) \;:=\; \sum_{T \in \mathcal{T}(H) :\, e \subseteq T} w(T) \;\le\; 1.$$
Summing over all edges double-counts triangle weights with factor $3$ (`fractionalEdgeSize_eq_three_mul_weight`, `Erdos76/FractionalDuality.lean:45`):
$$\sum_{e \in E(H)} \omega_w(e) \;=\; 3 \sum_{T \in \mathcal{T}(H)} w(T).$$
Let $\nu^*(H) := \sup_w \sum_{T} w(T)$ (`nuStar H`) denote the **fractional triangle packing number** of $H$. Dualizing the linear program gives **fractional triangle covers** $y : \binom{V}{2} \to \mathbb{R}_{\ge 0}$ satisfying $\sum_{e \subseteq T} y(e) \ge 1$ for every $T \in \mathcal{T}(H)$ (`IsFractionalTriangleCover H y`), for which **Weak LP Duality** (`weak_lp_duality`, `Erdos76/FractionalDuality.lean:141`) guarantees $\nu^*(H) \le \sum_e y(e)$ and in particular $3\nu^*(H) \le |E(H)|$. Following Gruslys and Letzter (`arXiv:2008.05311`, eq. `(1)` at `L226–233`), we define the **monochromatic fractional edge-packing functional** (`fpack G`):
$$\operatorname{pack}(G) \;:=\; 3\bigl(\nu^*(G) + \nu^*(G^c)\bigr).$$
Because every integral triangle packing $\mathcal{P}$ induces a $\{0, 1\}$-valued indicator packing (`indicatorPacking P`), we have $3\,\nu_{\mathrm{mono}}(G) \le \operatorname{pack}(G)$ (`three_mul_maxPackingNumber_le_fpack`), and for $n \ge 6$ the balanced bipartite coloring achieves $\operatorname{pack}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) = \lfloor (n - 1)^2 / 4 \rfloor$ (`fpack_balancedBipartiteGraph_eq`, `Erdos76/UpperBound.lean:591`). Proving $f(n) \ge (1/12 - o(1))n^2$ via fractional relaxation therefore requires proving $\operatorname{pack}(G) \ge \lfloor (n - 1)^2 / 4 \rfloor$ for all sufficiently large $n$.

Unlike integral packings—which behave erratically under vertex deletion because of parity and divisibility obstructions—the fractional functional $\operatorname{pack}(G)$ obeys a clean **Keevash–Sudakov vertex-deletion averaging inequality** (`arXiv:2008.05311` Observation 2.5 `L263–274`; `fpack_averaging` in `Erdos76/FractionalDuality.lean:533`). For any two-coloring $G$ of $K_{n+1}$ ($n \ge 2$):
$$\operatorname{pack}(G) \;\ge\; \frac{1}{n - 1} \sum_{u \in V(G)} \operatorname{pack}\bigl(G \setminus \{u\}\bigr).$$
*Proof idea.* Choose optimal fractional packings $w_u$ on each $n$-vertex induced subcoloring $G \setminus \{u\}$ and form $w := \frac{1}{n - 1} \sum_{u \in V(G)} w_u$. Any fixed edge $e = xy$ is absent from $G \setminus \{x\}$ and $G \setminus \{y\}$, so $e$ receives load $0$ from $w_x$ and $w_y$ and load $\le 1$ from the remaining $(n + 1) - 2 = n - 1$ subpackings, giving $\omega_w(e) \le \frac{n - 1}{n - 1} = 1$.

Dividing both sides by $(n + 1)n$ reveals that the **normalized fractional packing density** $\frac{\operatorname{pack}(G)}{|V|(|V| - 1)}$ is monotone non-decreasing under worst-case vertex deletion (`exists_deleteVertex_fpack_density_le`, `Erdos76/FractionalDuality.lean:575`):
$$\frac{\operatorname{pack}(G)}{(n + 1)n} \;\le\; \alpha \quad\Longrightarrow\quad \exists\, u \in V(G),\;\; \frac{\operatorname{pack}(G \setminus \{u\})}{n(n - 1)} \;\le\; \alpha.$$
Iterating this descent from $\alpha = 1/4$ (`exists_low_fpack_chain`, `Erdos76/MinimalStructures.lean:44`) extracts from *any* putative $n$-vertex two-coloring satisfying $\operatorname{pack}(G) \le \frac{n(n - 1)}{4}$ a complete nested chain of single-vertex deletions
$$G_2 \;\subseteq\; G_3 \;\subseteq\; \dots \;\subseteq\; G_n = G, \qquad |V(G_j)| = j, \qquad \operatorname{pack}(G_j) \;\le\; \frac{j(j - 1)}{4} \quad (2 \le j \le n).$$

### 1.4 The Rival Extremal Geometry: Pentagon Blow-Ups ($n = 17 \dots 25$)

If $\operatorname{pack}(G) \ge \lfloor (n - 1)^2 / 4 \rfloor$ held for *all* $n$, a small finite base case plus vertex-deletion induction would finish immediately. Crucially, **it fails at $n = 17$, ties at $n = 20$, and violates the $\frac{n(n-1)}{4}$ almost-bipartite threshold all the way up to $n = 25$** because of a completely non-bipartite Ramsey-type construction: the **pentagon blow-up**.

Partition $V$ into five non-empty "blobs" $A_1, A_2, A_3, A_4, A_5$ indexed cyclically in $\mathbb{Z}/5\mathbb{Z}$ with sizes $x_i = |A_i|$. Color every cross-edge between adjacent blobs $A_i \times A_{i+1}$ **red** (forming a blown-up red $5$-cycle $C_5$), every cross-edge between distance-$2$ blobs $A_i \times A_{i+2}$ **blue** (forming the complementary blown-up blue $5$-cycle), and color edges *inside* each blob $A_i$ arbitrarily (`IsPentagonBlowup G part`, `Erdos76/Definitions.lean:538`). Because $C_5$ is triangle-free, **no monochromatic triangle can take all three of its vertices from three distinct blobs**. Every monochromatic triangle must therefore contain at least one intra-blob edge $e \in \bigcup_{i=1}^5 \binom{A_i}{2}$! Assigning dual cover weight $y(e) = 1$ to every intra-blob edge and $y(e) = 0$ to every cross-edge covers both red and blue triangles simultaneously, proving (`pentagonBlowup_fpack_le`, `Erdos76/PentagonBase.lean:168`):
$$\operatorname{pack}\bigl(C_5[x_1, \dots, x_5]\bigr) \;\le\; 3 \sum_{i=1}^5 \binom{x_i}{2},$$
with exact equality whenever the blob sizes are balanced (`prop_pentagon_packing_a`, `Erdos76/PentagonBase.lean:3479`), achieved by gluing five red two-blob half-packings across $A_i \times A_{i+1}$ and five blue two-blob half-packings across $A_i \times A_{i+2}$, each placing load $1/2$ on the intra-blob edges of its two endpoints ($1/2 + 1/2 = 1$). Similarly, flipping a single cross-edge increases $\operatorname{pack}$ by at most $3$ (`oneFlipPentagonBlowup_fpack_le`, `prop_pentagon_packing_b`).

Why does $C_5$ compete with $K_{n/2, n/2}$ only for small $n$? Asymptotically, a balanced pentagon blow-up with $x_i \approx n/5$ has
$$\operatorname{pack}\bigl(C_5[n/5, \dots, n/5]\bigr) \;=\; 3 \cdot 5 \binom{n/5}{2} \;=\; \frac{3}{10} n^2 - \frac{3}{2} n,$$
whose leading quadratic coefficient $\frac{3}{10} = 0.30$ exceeds the bipartite leading coefficient $\frac{1}{4} = 0.25$. However, the negative linear correction $-\frac{3}{2}n$ (from dividing vertices among five smaller cliques instead of two larger cliques) beats $-\frac{1}{2}n$ for small $n$:

| $n$ | Balanced Pentagon Blow-Up $C_5[x_1,\dots,x_5]$ | $\operatorname{pack}(C_5[\mathbf{x}]) = 3\sum \binom{x_i}{2}$ | Bipartite Bound $\lfloor (n-1)^2/4 \rfloor$ | Chain Threshold $n(n-1)/4$ | Regime |
| :---: | :---: | :---: | :---: | :---: | :--- |
| **$17$** | $(3, 3, 3, 4, 4)$ | **$63$** | **$64$** | $68.0$ | **Strict counterexample** (`pentagonBlowup17_fpack_lt_64`: $63 < 64$) |
| **$18$** | $(3, 3, 4, 4, 4)$ | $72$ | $72$ | $76.5$ | Non-bipartite tie with $\lfloor 17^2/4 \rfloor$ |
| **$19$** | $(3, 4, 4, 4, 4)$ | $81$ | $81$ | $85.5$ | Non-bipartite tie with $\lfloor 18^2/4 \rfloor$ |
| **$20$** | $(4, 4, 4, 4, 4)$ | **$90$** | **$90$** | $95.0$ | Non-bipartite tie with $\lfloor 19^2/4 \rfloor$ |
| **$21$** | $(4, 4, 4, 4, 5)$ | $102$ | $100$ | $105.0$ | Exceeds $\lfloor 20^2/4 \rfloor$, still $\le n(n-1)/4$ |
| **$25$** | $(5, 5, 5, 5, 5)$ | **$150$** | $144$ | **$150.0$** | Last survivor meeting $\operatorname{pack}(G) \le n(n-1)/4$ |
| **$26$** | $(5, 5, 5, 5, 6)$ | **$165$** | $156$ | **$162.5$** | **Extinction**: $165 > 162.5$ (`lem_pentagon`) |

This crossover dictates the entire two-track architecture of Gruslys and Letzter's proof (`Erdos76/MinimalStructures.lean`):

- **Below $n = 22$ (`lem_computer`, Pillar D):** Along any low-density chain $G_2 \subseteq \dots \subseteq G_{22}$ with $\operatorname{pack}(G_j) \le j(j - 1)/4$, *either* $G_{17}$ already belongs to the four-family pentagon bottleneck $\mathcal{C}_{17} = \{(3,3,3,4,4), (2,3,4,4,4), (3,3,3,3,5), (3,3,3,4,4)^*\}$, *or* at $j = 22$ one of the two color classes of $G_{22}$ is **$2$-close to bipartite** (can be made bipartite by deleting at most $2$ edges).
- **The Pentagon Extinction Track (`lem_pentagon`, Pillar B Part 1):** Any chain passing through $\mathcal{C}_{17}$ at $j = 17$ is trapped inside the `21`-family closed class $\mathcal{C} = \mathcal{C}_1 \cup \mathcal{C}_2$ of Table 1 (`thm_pentagon`, `Erdos76/Pentagon.lean:7542`) at every step $17 \to 18 \to \dots \to 25$, and **cannot extend to $j = 26$** with $\operatorname{pack}(G_{26}) \le \frac{26 \cdot 25}{4} = 162.5$ (`lem_pentagon`, `Erdos76/Pentagon.lean:7578`).
- **The Almost-Bipartite Track (`lem_almost_bip_step`, Pillar B Part 2 + Pillar C):** Once a color class is $(j/8)$-close to bipartite at $j = 22$ (since $2 \le 22/8 = 2.75$), it remains $(j/8)$-close to bipartite at *every* subsequent vertex addition $j \to j + 1$ for all $j \ge 22$ (`lem_almost_bip_step`, `Erdos76/AlmostBipartite.lean`), powered by `thm_n_four` (Pillar C: every $m$-vertex graph with $m \ge 7$ missing at most $m - 4$ edges admits a fractional triangle decomposition). This proves **Tyomkyn's Conjecture** (`thm_frac_main_almost_extremal`: for $n \ge 26$, $\operatorname{pack}(G) \le n(n-1)/4$ implies one color class is $(n/8)$-close to bipartite), from which covering the $k \le n/8$ intra-part minority edges by cross-triangles yields the exact fractional threshold (`thm_frac_main_extremal_lower`, `Erdos76/MinimalStructures.lean:248`):
  $$\forall\, n \ge 26,\;\; \forall\, G \text{ on } \operatorname{Fin} n,\qquad \operatorname{pack}(G) \;\ge\; \left\lfloor \frac{(n - 1)^2}{4} \right\rfloor.$$

### 1.5 Closing the Integrality Gap: The Haxell–Rödl Fractional-to-Integral Nibble

The final bridge from $\operatorname{pack}(G) \ge \lfloor (n - 1)^2 / 4 \rfloor$ back to an *integral* collection $\mathcal{P}$ of pairwise edge-disjoint monochromatic triangles is **Haxell and Rödl's theorem** (*Combinatorica* **21** (2001), Theorem 1 specialized to $K_3$), formalized from first principles in **Pillar A** (`Erdos76/HR1_RationalSlicing.lean`, `HR2_RegularityClusterPacking.lean`, `HR3_TripartiteNibble.lean`, `HR4_MainTheorem.lean`, and `NibblePacking.lean`):
$$\forall\, \varepsilon > 0,\;\; \exists\, N_0 \in \mathbb{N},\;\; \forall\, n \ge N_0,\;\; \forall\, H \text{ on } \operatorname{Fin} n,\qquad \nu^*(H) - \nu(H) \;\le\; \varepsilon n^2.$$

Our formalization constructs the integral packing in four clean stages:

1. **Rational LP Slicing (`HR1_RationalSlicing.lean`):** Given an optimal fractional triangle packing $w$ on $H$, rational perturbation and cyclic interval slicing decompose the fractional edge loads into a bounded collection of rational triangle-packings supported on dense, pseudorandomly regularizable subgraphs (`exists_small_weight_fractionalPacking`).
2. **Szemerédi Regularity and Triangle Counting (`HR2_RegularityClusterPacking.lean`):** Applying Mathlib's `SzemerediRegularity.equipartition` together with the Triangle Counting Lemma partitions $V(H)$ into an $\varepsilon_{\mathrm{reg}}$-regular equipartition $V_1 \sqcup \dots \sqcup V_K$ and translates the cluster-level fractional triangle weights into nearly regular tripartite $3$-uniform hypergraphs of triangles spanning $(V_a, V_b, V_c)$ whose edge degrees (number of chosen triangles sharing an edge $e$) are tightly concentrated around a target degree $D$.
3. **3-Uniform Probabilistic Rödl Nibble (`HR3_TripartiteNibble.lean`):** In a linear $3$-uniform hypergraph (here: triangles as $3$-edges over graph edges as hypergraph vertices) where every hypergraph vertex has degree $(1 \pm \delta)D$ and every two hypergraph vertices share $o(D)$ hyperedges (since two graph edges determine at most one triangle!), iterating small independent random bites removes $(1 - o(1))$ of the capacity as **strictly vertex-disjoint hyperedges**—that is, **pairwise edge-disjoint triangles in $H$** (`small_weight_nibble_packing`).
4. **Two-Color Synthesis (`NibblePacking.lean` & `Main.lean`):** Applying `thm_haxell_rodl` separately to $G$ and $G^c$ with tolerance $\varepsilon/2$ yields `cor_haxell_rodl`: there exists a monochromatic edge-disjoint triangle packing $\mathcal{P}$ satisfying $\operatorname{pack}(G) - \frac{3\varepsilon}{2} n^2 \le 3|\mathcal{P}|$. Combining this with $\operatorname{pack}(G) \ge \lfloor (n - 1)^2 / 4 \rfloor \ge \frac{(n - 1)^2 - 3}{4}$ for $n \ge 26$ immediately gives $|\mathcal{P}| \ge \bigl(\frac{1}{12} - \varepsilon\bigr)n^2$ (`erdos_76_lower_bound`, `Erdos76/Main.lean:45`), sharp two-sided bounds (`erdos_76_sharp`, `erdos_76_sharp_two_coloring`), and $\lim_{n \to \infty} f(n)/n^2 = 1/12$ (`erdos_76_tendsto`).

---

## Section 2 — Eliminating `native_decide` from Computer-Assisted Extremal Graph Proofs

### 2.1 Why `native_decide` and Unverified External Solvers Expand the Trusted Computing Base

Modern extremal combinatorics frequently pairs asymptotic induction for $n \ge N_0$ with finite branch-and-bound + linear-programming searches below $N_0$. In Gruslys and Letzter's proof, two separate computer searches carry load-bearing mathematical weight:

- **Computer Lemma 1 (`arXiv:2008.05313`, Lemma 2.3 / `lem:computer`, TeX `L219–227`):** Certifies that every $n$-vertex graph missing $n - 4 + a$ edges admits a fractional triangle packing of maximum triangle weight $\le 1/2$ and uncovered edge weight $\le a$, for $n \in \{7, 8, 9, 10\}$ ($a = 0$) and $n \in \{11, 12, 13\}$ ($0 \le a \le 4$).
- **Computer Lemma 2 (`arXiv:2008.05311`, Section 3 / `lem:computer`, TeX `L302–314` & `L376–458`):** Explores red-blue extensions $G_0 \subseteq G_1 \subseteq \dots \subseteq G_{22}$ edge-by-edge using McKay–Piperno (`nauty`/`Traces`) canonicalization (`L437`), floating-point simplex warm-starts followed by continued-fraction rational rounding (`L439–445`), and heuristic bipartiteness checks (`L447–449`).

In Lean 4, it is tempting to verify large finite certificate checks via `by native_decide`. However, `native_decide` injects the special compiler-trust axiom **`Lean.ofReduceBool`** into the proof's axiom footprint (`#print axioms`). Whenever `Lean.ofReduceBool` is present, **the logical kernel never reduces the Boolean computation itself**: instead, Lean translates the expression to C, compiles it via `leanc`/Clang, links against runtime C/GMP libraries, executes the native machine binary, and *trusts* that the compiled binary returned `true`. Any miscompilation in the IR/C code generator, FFI memory corruption, or divergence between VM/compiled semantics and kernel reduction rules silently compromises soundness—and external independent kernels such as `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron` must either reject `Lean.ofReduceBool` outright or leave it unverified.

Accordingly, `jsp-000093-erdos76` enforces a strict **zero-`native_decide` invariant**: every single certificate step in both computer-assisted pillars is reduced **inside Lean 4's pure logical kernel** via `@Eq.refl Bool true`, adding **zero axioms** (`#print axioms` = `[]`) and replaying deterministically across all six independent kernels.

### 2.2 Pure-Kernel Certificate Engineering (`Erdos76/ByteStream.lean`)

Running millions of LP and graph-isomorphism checks inside a dependent-type-theory kernel without exhausting memory or stack frames requires tailoring data structures and recursion principles directly to the kernel's Weak Head Normal Form (WHNF) reducer:

1. **Direct `@Eq.refl Bool true` Kernel Submission (`kernel_bool_true` and `kernel_exists_bool_true`):**
   Defined in `Erdos76/ByteStream.lean:42–56` and `Erdos76/Lemma2Checker.lean:63–110`, `kernel_bool_true id : lhs` constructs the equality type `@Eq Bool lhs Bool.true` and submits the literal reflexivity term `@Eq.refl Bool Bool.true` directly to `Lean.addDecl` under `withExporting true`—bypassing elaborator `decide` tactic overhead while forcing the C++ kernel (and every external `.olean` / `leanexport` checker) to verify `is_def_eq lhs Bool.true` by pure $\beta\delta\iota$-reduction. For large branch-and-bound shards in Lemma 2, `kernel_exists_bool_true` packages the witness list inside `@Exists.intro (List Nat) (fun ws => fn ws = true) wsE (@Eq.refl Bool true)` inside the module's private body, keeping public `.olean` headers under `8 KB` while exporting the full proof term to `leanexport` / `comparator` kernels.
2. **The `forceNat` Strictness Combinator (`Erdos76/ByteStream.lean:60–64`):**
   ```lean
   @[noinline] def forceNat {α : Sort u} (n : Nat) (k : Nat → α) : α :=
     Nat.casesOn n (k 0) (fun m => k (Nat.succ m))
   ```
   Lean's kernel caches WHNF reductions in a fixed-size table (`m_whnf_core_cache`, `2,048` slots). Deeply nested `let`-bindings of unreduced arithmetic thunks $(((x_0 + d_1) + d_2) + \dots)$ cause $O(N^2)$ substitution blowups once the `2,048`-slot cache evicts intermediate expressions. Because the kernel evaluates `Nat.casesOn` strictly via GMP big-integer primitives whenever the scrutinee reduces to a `Nat` literal, wrapping every accumulator update in `forceNat expr (fun val => ...)` collapses `expr` to a single flat `Expr.lit (.natVal v)` in $O(1)$ steps before continuing recursion.
3. **Division-Free Arithmetic and Zero-`Prop` Booleans:**
   Standard `Nat.div` and `WellFounded.fix` unfold through `Classical`/`propext` accessibility proofs inside the kernel. All verifiers in `ByteStream.lean`, `Lemma1Checker.lean`, and `Lemma2Checker.lean` use exclusively structural `@Nat.rec` / `@List.rec`, bitwise shifts (`choose2Fast n := (n * (n - 1)) >>> 1`, co-lexicographic pair rank `pairRankOrd lo hi := ((hi * (hi - 1)) >>> 1) + lo`), and primitive `Nat.ble` / `Nat.beq`, ensuring that every certificate theorem has **`#print axioms` = `[]`**.
4. **Static Constructor-Normal-Form Binary Tries (`NatTrie` and `TriFastTrie`):**
   Rather than building arrays or RB-maps at reduction time, `kernel_def_nat_trie` elaborates lookup tables of up to `35,271` bit-packed graph templates at compile time into balanced binary trees of pure constructors (`NatTrie.empty`, `NatTrie.leaf v`, `NatTrie.node v l r`) indexed by the binary bits of `idx`. Each lookup (`NatTrie.get?`, `ByteStream.lean:157–165`) takes at most $\lceil \log_2(35271) \rceil = 16$ constructor pattern matches and zero heap allocations.

### 2.3 Pillar C (`thm_n_four`): `62,639` Canonical Templates, `1,066,419` DAG Transitions, and `72,704` Exact Rational Primal-LP Witnesses

To prove `thm_n_four` (`arXiv:2008.05313` Theorem 1.1: every graph on $n \ge 7$ vertices with at least $\binom{n}{2} - (n - 4)$ edges admits a fractional triangle decomposition), `Erdos76/NFour1..3c` first formalizes the full analytical machinery of `arXiv:2008.05313` §§2–3 & §5: Ore's Hamilton-cycle criterion (`cor:hamilton`), weighted-to-simple graph slicing (`lem:integer-to-fractional`), exact non-edge count reduction (`lem:reduction-n-4-non-edges`), and the 4-case vertex-deletion induction on $n \ge 14$ for the strengthened bounded-weight statement Theorem 2.1 (`thm_n_four_a_proved`: for $n \ge 11$ and $0 \le a \le 4$, every $n$-vertex graph with at most $n - 4 + a$ missing edges admits a fractional triangle packing of per-triangle weight $\le 1/2$ and uncovered edge weight $\le a$).

Furthermore, Cases 1 and 2 of the analytical induction (isolated missing-edge vertices and high-codegree vertices) apply equally well for $7 \le n \le 13$, **compressing** the finite base case `CompressedBaseSpec` (`Erdos76/Lemma1Soundness.lean:176`) to `22` $(n, a)$ parameter families ($n \in \{7,8,9\}$ with $a = 0$; $n = 10$ with $0 \le a \le 3$; and $n \in \{11, 12, 13\}$ with $0 \le a \le 4$) subject to active-vertex caps $k \le \mathrm{compressedKCap}(n, a)$ and maximum missing-edge degree caps $\Delta_{\mathrm{miss}} \le \mathrm{compressedDegCap}(n, a)$, with total missing edges $m = n - 4 + a \le 13$.

Instead of trusting an external canonical-isomorphism enumerator to claim "no missing-edge graph was overlooked," we construct a **Shared Active Missing-Edge Transition DAG** across `14` layers `layer0 .. layer13` (`Erdos76/Lemma1Checker.lean` and `Erdos76/Lemma1SoundnessDAG.lean`):

- **Canonical Missing-Edge Layers (`62,639` templates):** Layer $r \in \{0, \dots, 13\}$ stores every isomorphism class of missing-edge graphs with $r$ missing edges, $k \le 12$ active (positive-codegree) vertices ($k \le 9$ at $r = 13$), and $\Delta_{\mathrm{miss}}$ within the layer schedule (`lemma1MaxK`, `lemma1MaxD`). Each entry is bit-packed into a single GMP `Nat` storing $(k, r, \Delta_{\mathrm{miss}}, \text{degree nibble vector}, \text{78-bit edge mask}, \text{8-bit edge list})$ and verified well-formed by `layer0_wf .. layer13_wf`.

| Missing Edges $r$ | `0` | `1` | `2` | `3` | `4` | `5` | `6` | `7` | `8` | `9` | `10` | `11` | `12` | `13` | **Total** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`lemma1Count r`** | `1` | `1` | `2` | `5` | `11` | `26` | `68` | `175` | `485` | `1,405` | `4,191` | `12,763` | `35,271` | `8,235` | **`62,639`** |

- **Soundness of Exhaustive Generation (`1,066,419` verified DAG steps across `65` shard files):** Starting from the unique $0$-edge empty graph in `layer0`, adding one missing edge to a parent template with $k$ active vertices either connects two existing active vertices ($\binom{k}{2} - r$ choices), joins an active vertex to one new vertex ($k$ choices, $k' = k + 1$), or introduces a disjoint missing edge between two new vertices ($1$ choice, $k' = k + 2$). Across all `54,404` parent templates in `layer0 .. layer12`, `verifyDAGWordChunk` iterates through all **`1,066,419` candidate missing-edge additions**:
  - **`154,853` analytical prunes (`w = 0`):** Kernel checks directly that $k' > \mathrm{maxKNext}$ or $\Delta'_{\mathrm{miss}} > \mathrm{maxDegNext}$ (discharged by the proved Case-1/Case-2 analytical lemmas).
  - **`911,566` explicit isomorphism steps (`w = 1 | (tIdx << 1) | (permPack << 24)`):** Kernel looks up `target = nextLayer.get? tIdx`, verifies that the `52`-bit packed nibble map `permPack` is a bijection on $\{0, \dots, k' - 1\}$ (`checkPermBijection`), and verifies that every missing edge passes into `target` (`checkTargetEdgesMappedPack`). By induction on $r$ (`exists_canonical_iso_of_missing_edges`, `Erdos76/Lemma1SoundnessDAG.lean`), *every* graph on $n \le 13$ vertices with $m \le 13$ missing edges satisfying the active and codegree caps is guaranteed—without trusting `nauty`—to be isomorphic to some template `idx < lemma1Count m` in `layer m`!
- **Exact Rational Primal-LP Verification (`72,704` LP witnesses across `39` shard files):** For each of the `22` $(n, a)$ families (`lp_n7_a0_verified` through `lp_n13_a4_verified` in `Erdos76/Certs/Lemma1/All.lean`, spanning `137,174` `(n, a, idx)` slots), `verifyLPWordChunk` checks every template in `layer m`: `64,470` slots exceed `(kCap, degCap)` and are skipped dynamically, while each of the remaining **`72,704` non-pruned instances** pops a packed integer primal-LP certificate (`406,055` GMP words total) specifying common denominator $D \in \{1, \dots, 21845\}$ and constant-weight groups of co-lexicographic triangle ranks $0 \dots \binom{n}{3} - 1$ (`triTrie13`). Using `16`-bit parallel slot accumulation (`loadsPack`), the kernel verifies:
  1. $0 < 2w_g \le D$ for every triangle weight $w_g / D$ (so $w(T) \le 1/2$, no heavy triangles),
  2. zero bitwise overlap between every chosen triangle's `78`-bit edge mask and the missing-edge mask of `gPack`,
  3. every edge's accumulated numerator load is $\le D$ (`checkPackedEdgeLoads`, i.e., $\omega(e) \le 1$), and
  4. $3 \sum_T w_{\mathrm{num}}(T) \ge \bigl(\binom{n}{2} - m - a\bigr) D$ (total uncovered edge weight $\le a$).

### 2.4 Pillar D (`lem_computer`): Pure-Kernel SWAR Branch-and-Bound (`L_0 .. L_18`) Plus Analytical Defect-$k \le 2$ Induction (`18 → 19 → 20 → 21 → 22`)

In `arXiv:2008.05311` (§3), Gruslys and Letzter ran their edge-exposure branch-and-bound search all the way from $n = 0$ to $n = 22$ ($\mathcal{L}_{22} = \emptyset$). Reifying levels $19, 20, 21, 22$ as in-kernel proof certificates would expand millions of 21-vertex branch trees, whereas Gruslys and Letzter's analytical induction (`lem_almost_bip_step`, §4) only begins at $n \ge 22$ because Proposition 4.2 (`prop:cover-k-triangles`, TeX line `615`) hits $0 \ge \frac{n}{4} - 5.25$ when $k \le 2$, requiring $n > 21$.

We resolve this tension from **both directions simultaneously**:

#### Part A: Pure-Kernel SWAR Verification of Levels $0 \dots 17$ and the $L_{18}$ Terminal Cover (`Erdos76/Lemma2Checker.lean` & `Lemma2Soundness.lean`)

Across `330` shard modules (`Lvl_0_s000.lean` through `Lvl_17_s075.lean`) plus `L18Cover.lean`, Lean's kernel verifies `18,720` canonical two-colored templates (`18,062` parent templates across `L_0 .. L_17` and `658` terminal templates in `L_18`) backed by `180,220` deduplicated shared primal-LP records (`Shared0 .. Shared17`):

| Layer $N$ | `0` | `1` | `2` | `3` | `4` | `5` | `6` | `7` | `8` | `9` | `10` | `11` | `12` | `13` | `14` | `15` | `16` | `17` | `18` | **Total** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Templates `|L_N|`** | `1` | `1` | `1` | `1` | `5` | `6` | `30` | `97` | `232` | `3,416` | `1,329` | `984` | `2,886` | `4,270` | `3,104` | `119` | `617` | `963` | `658` | **`18,720`** |

For every parent template $H \in L_n$ ($0 \le n \le 17$), the serialized decision tree exposes edges from the new vertex $u = n$ one by one:
- **Pruned Internal/Leaf Nodes ($\operatorname{pack}(F) > n(n+1)/4$):** Verified by exact rational red and blue primal-LP witnesses over `TriFastTrie` ($\binom{18}{3} = 816$ triangles). Using **SIMD-Within-A-Register (SWAR)** packing (`checkLoadsSWAR`), all $\binom{18}{2} = 153$ `16`-bit edge-load slots are packed into a single `2,448`-bit GMP integer and checked against capacity $D$ in **three bitwise operations**, while $3(D_B S_R + D_R S_B) > \frac{n(n+1)}{4} D_R D_B$ (checked via integer cross-multiplication `12 * (dB * sumR + dR * sumB) > n * (n + 1) * dR * dB`) eliminates every floating-point rounding risk remarked upon in `arXiv:2008.05311` §3.1 (`L439–446`).
- **Complete Leaves ($F$ on $n + 1$ vertices):** Either mapped into $L_{n+1}$ (up to permutation and red-blue color swap) via `checkSubIsoJoint` (`18`-bit row-sliced adjacency verification), or—at $n + 1 = 17$ (`lvl_16_verified`)—certified directly by an explicit $5$-partition witness to lie in the pentagon family $\mathcal{C}_{17}$ (`IsInPentagonFamily17`).
- **Terminal $L_{18}$ Cover Certificate (`L18Cover.lean`):** Instead of continuing computer search to $n = 22$, `l18_cover_verified` verifies in two `kernel_exists_bool_true` chunks that **all `658 / 658` surviving $18$-vertex templates in $L_{18}$** already possess a balanced bipartition $V = X_1 \sqcup X_2$ ($7 \le |X_2| \le |X_1|$, defect $k \le 2$) satisfying a degree-and-disjointness witness criterion (`hasCoverKProperty_of_witness`, `Erdos76/AlmostBipSmallN.lean:302`) that guarantees **`HasCoverKProperty`**: for *every* cross-matching $M$ between $X_1$ and $X_2$, all $k \le 2$ intra-part minority edges can be covered by $k$ pairwise edge-disjoint minority cross-triangles avoiding $M$!

#### Part B: Analytical Small-$n$ Almost-Bipartite Lift (`18 → 19 → 20 → 21 → 22`, `Erdos76/AlmostBipSmallN.lean`)

Why did Gruslys and Letzter's general Proposition 4.2 (`prop:cover-k-triangles`) fail at $n \in \{19, 20, 21\}$ when $k \le 2$, and how does `Erdos76/AlmostBipSmallN.lean` (`2,794` lines) prove it analytically?

In the paper's continuous real relaxation (`L611–615`), the authors lower-bound the quadratic $(x - 1/2)^2 \ge 0$ (where $|X_1| - |X_2| = 2x$) and substitute the worst-case bound $k \le 2$ simultaneously, obtaining $0 \ge \frac{n}{4} - 2 - 2.25 - 1 = \frac{n}{4} - 5.25$, which narrowly misses contradiction at $n \in \{19, 20, 21\}$! However, in reality **$x_1 = |X_1|$ and $x_2 = |X_2|$ are integers summing to $n$**:
- When $n = 19$ or $n = 21$ (odd), $|x_1 - x_2| \ge 1$ and parity constraints on maximum red matchings inside $R_1, R_2$ save an extra integer unit (`arith_one_subA`, `arith_one_subB`, `arith_full_matching`, `AlmostBipSmallN.lean:97–133`).
- When $n = 20$, if $x_1 = x_2 = 10$ ($x = 0$), then $(x - 1/2)^2 = +0.25$ rather than $0$, turning $\frac{20}{4} - 5.0 = 0$ into a strict contradiction once exact integer red cross-triangle counts are tracked (`hasCoverKProperty_of_close_two`, `AlmostBipSmallN.lean:819`).
- Finally, at each inductive step $n \to n + 1$ for $18 \le n \le 21$ (`lem_almost_bip_step_of_cover`, `AlmostBipSmallN.lean:2475`), the Section 4 inequality $k + m \le \frac{n + 1}{8}$ combines with $n + 1 \le 22$ to yield
  $$k + m \;\le\; \left\lfloor \frac{22}{8} \right\rfloor \;=\; 2.$$
  Thus **defect $k \le 2$ is strictly self-preserving** across every step $18 \to 19 \to 20 \to 21 \to 22$ (`chain_lift_18_to_22`, `AlmostBipSmallN.lean:2731`), closing `lem_computer` at $n = 22$ by pure mathematics without a single `19`-, `20`-, `21`-, or `22`-vertex computer search shard.

---

## Section 3 — Audit of the `(3, 3, 3, 4, 4)*` Appendix B Obstruction and Formal 3-Blob Repair

### 3.1 Exact Localization of the Gap in `arXiv:2008.05311` Appendix B (`lem:pentagon-balanced-mistake`)

Let us trace **Lemma 5.8** (`lem:pentagon-balanced-mistake`) directly in the original TeX source `triangle-packing.tex` of `arXiv:2008.05311v1`:

- **Statement (`L1010–1020`, formalized as `lem_pentagon_balanced_mistake` at `Erdos76/Pentagon.lean:6673`):** Let $G$ be a red-blue coloring of $K_n$, let $u \in V(G)$, and set $H = G \setminus \{u\}$, where $H$ belongs to $\mathcal{C}_2$—that is, $H$ is strictly one edge-flip away from a balanced pentagon blow-up with blobs $A_1, \dots, A_5$ satisfying $t \le |A_i| \le t + 1$ for $t = \lfloor |V(H)| / 5 \rfloor \in \{3, 4\}$. Across all five $\mathcal{B}_2$ families in Table 1 (`L1035–1056`), we have $t = 3$ with $|A_i| \in \{3, 4\}$ for $(3,3,3,4,4)^*$, $(3,3,4,4,4)^*$, and $(3,4,4,4,4)^*$, and $t = 4$ with $|A_i| \in \{4, 5\}$ for $(4,4,4,4,4)^*$ and $(4,4,4,4,5)^*$. Lemma 5.8 asserts that either adjoining $u$ to some blob $A_{i_0}$ of size $|A_{i_0}| = t$ makes $G$ at most one edge-flip away from a pentagon blow-up (giving $\operatorname{pack}(G) = \operatorname{pack}(H) + 3t$), or else
  $$\operatorname{pack}(G) \;\ge\; 3 \sum_{i=1}^5 \binom{|A_i|}{2} + 3(t + 2) \;=\; \operatorname{pack}(H) + 3(t + 1).$$

- **The Claimed Reduction Invariant (`triangle-packing.tex`, lines `1315–1322`):**
  Without loss of generality, the single flipped edge in $H$ is a **red** diagonal edge $xy$ with $x \in A_5$ and $y \in A_2$ (`L1315`). Assuming $G$ is not itself `1`-flip from a pentagon blow-up by adjoining $u$ to a size-$t$ blob, the proof states at **`L1318`**:
  > *"In each of the following three cases, we find a monochromatic triangle packing $\mathcal{T}$ that consists of $t + 2$ triangles that intersect each blob $A_i$ in at most one vertex, one of which contains the edge $xy$, and such that $E(\mathcal{T}) \cap (A_i \times A_j)$ is either a matching or a set of two intersecting edges **whose common vertex lies in a blob of size $t$**. Then, by Proposition 5.2(b) and (c) [`prop:AB`] and Proposition 5.4 [`prop:pentagon-packing`], $\operatorname{pack}(G) \ge \operatorname{pack}(H \setminus \mathcal{T}) + 3|\mathcal{T}| \ge \operatorname{pack}(H) + 3(t + 1)$."*

- **Where the Invariant Breaks (`triangle-packing.tex`, lines `1356–1375`, "No bad configurations, $i = 2$"):**
  Suppose $(A_1', \dots, A_5')$ (where $A_i' = A_i \setminus \{x, y\}$) has no bad configuration with respect to $u$, and Proposition 5.10 places $u$ into blob $i = 2$, meaning $(A_1', A_2' \cup \{u\}, A_3', A_4', A_5')$ is a pentagon blow-up (so $u$ is red to $A_1$ and $A_3$, and blue to $A_4$ and $A_5 \setminus \{x\}$). At **`L1370–1374`**, the authors write verbatim:
  > *"$i = 2$. Let $a, z \in A_1$ be distinct. Let $v_1, \dots, v_t \in A_2$ be distinct. Let $w_1, \dots, w_t$ be distinct vertices such that $w_j \in A_3$ if $uv_j$ is red, and $w_j \in A_4$ if $uv_j$ is blue. Define $\mathcal{T}' = \{xyz, uv_1w_1, \dots, uv_tw_t\}$. By our assumptions, either $|A_2| = t + 1$ or $ux$ is red. If the latter holds, take $\mathcal{T} = \mathcal{T}' \cup \{uxa\}$."*

  Look closely at the two red triangles $xyz$ and $uxa$ in $\mathcal{T} = \{xyz, uxa, uv_1w_1, \dots, uv_tw_t\}$ when $|A_2| = t$ and $ux$ is red:
  1. $xyz$ (with $x \in A_5, y \in A_2, z \in A_1$) uses the flipped red diagonal edge $xy$, the red cross-edge $yz \in A_2 \times A_1$, and the red cross-edge **$xz \in A_5 \times A_1$**.
  2. $uxa$ (with $u$ red to $x \in A_5$ and $u$ red to $a \in A_1 \setminus \{z\}$) uses two apex edges $ux, ua$ and the red cross-edge **$xa \in A_5 \times A_1$**.
  3. Therefore, inside the adjacent red blob pair $A_1 \times A_5$, the removed edge set is
     $$E(\mathcal{T}) \cap (A_1 \times A_5) \;=\; \{xz,\; xa\},$$
     **two intersecting edges whose common vertex is $x \in A_5$**!

  Nothing in this subcase constrains $|A_5|$ to equal $t$: our hypothesis only excluded adjoining $u$ to $A_2$ when $|A_2| = t$ (because $ux$ is red whereas $u$ should be blue to $A_5$, and $xy$ is already flipped, creating *two* flips if $u$ enters $A_2$, unless $|A_2| = t + 1$ where deleting $y$ reduces to Lemma 5.5). In particular:
  - In Table 1's row **$(3, 3, 3, 4, 4)^*$** ($t = 3$), the blobs $(|A_1|, |A_2|, |A_3|, |A_4|, |A_5|)$ can have sizes **$(3, 3, 3, 4, 4)$** or **$(3, 3, 4, 3, 4)$**, where **$|A_1| = 3$ and $|A_5| = 4 = t + 1$**!
  - In Table 1's row **$(4, 4, 4, 4, 5)^*$** ($t = 4$), the unique size-$5$ blob can be **$A_5$** ($|A_5| = 5 = t + 1$, $|A_1| = 4$), which also falls outside Proposition 5.2(c) (`prop:AB(c)` requires $3 \le |A| \le |B| \le |A| + 1$ with the shared vertex in the *smaller-or-equal* side $A$ of size $\le 4$!).

### 3.2 Self-Contained Impossibility Proof and Farkas Certificate on $K_{3,4}$ Minus a 2-Star on the Size-4 Side

One might initially wonder whether Proposition 5.2(c) simply omitted the symmetric case $|A| = 4, |B| = 3$ (shared vertex on the size-$4$ side). **It did not: the 2-blob linear program is strictly infeasible.**

> **Proposition 3.1 (Two-Blob Obstruction on $K_{3,4} \setminus \{a_0 b_0, a_1 b_0\}$).**
> *Let $A = \{a_0, a_1, a_2\}$ ($|A| = 3$) and $B = \{b_0, b_1, b_2, b_3\}$ ($|B| = 4$) be disjoint cliques, and let $E_{\mathrm{cross}} = (A \times B) \setminus \{a_0 b_0, a_1 b_0\}$ be the complete bipartite cross-edge set minus two edges meeting at $b_0 \in B$. There exists **no** non-negative weight assignment $w$ on cross-triangles of $(A, B)$ using cross-edges in $E_{\mathrm{cross}}$ such that $\omega_w(e) = 1/2$ for every intra-blob edge $e \in \binom{A}{2} \cup \binom{B}{2}$ and $\omega_w(f) \le 1$ for every cross-edge $f \in E_{\mathrm{cross}}$.*

**Four-Line Human Proof (Degree-1 Bottleneck at $b_0$).**
1. Any cross-triangle covering one of the three intra-$B$ edges $b_0 b_1, b_0 b_2, b_0 b_3$ must take its third vertex $a \in A$ adjacent in $E_{\mathrm{cross}}$ to *both* $b_0$ and $b_j$.
2. Because both $a_0 b_0$ and $a_1 b_0$ have been deleted, $b_0$ has **only one** surviving neighbor in $A$, namely $a_2$; hence for each $j \in \{1, 2, 3\}$, $T_j := \{a_2, b_0, b_j\}$ is the *unique* valid cross-triangle containing $b_0 b_j$.
3. Requiring $\omega_w(b_0 b_j) = 1/2$ for $j \in \{1, 2, 3\}$ uniquely forces $w(\{a_2, b_0, b_1\}) = w(\{a_2, b_0, b_2\}) = w(\{a_2, b_0, b_3\}) = 1/2$.
4. Every one of $T_1, T_2, T_3$ contains the lone surviving cross-edge $a_2 b_0$, forcing $\omega_w(a_2 b_0) \ge \frac{1}{2} + \frac{1}{2} + \frac{1}{2} = \frac{3}{2} > 1$, a contradiction. $\blacksquare$

**Explicit Farkas Dual Certificate.** Among all $\binom{3}{2}\cdot 4 + 3\cdot \binom{4}{2} = 30$ cross-triangles between $A$ and $B$, deleting $\{a_0 b_0, a_1 b_0\}$ leaves `21` valid cross-triangles. Define dual edge multipliers $y : \binom{A}{2} \cup \binom{B}{2} \cup E_{\mathrm{cross}} \to \mathbb{Z}$ by
$$y(b_0 b_1) = +1, \quad y(b_0 b_2) = +1, \quad y(b_0 b_3) = +1, \quad y(a_2 b_0) = -1, \quad \text{and} \quad y(e) = 0 \text{ otherwise.}$$
For every one of the `21` allowed cross-triangles $T$:
- If $b_0 \notin T$, then $E(T)$ is disjoint from $\{b_0 b_1, b_0 b_2, b_0 b_3, a_2 b_0\}$, so $\sum_{e \in E(T)} y(e) = 0$.
- If $b_0 \in T$, then $|T \cap A| = 1$ (as $b_0$ has cross-degree $1$, ruling out $|T \cap A| = 2$), so $T = \{a_2, b_0, b_j\}$ for some $j \in \{1, 2, 3\}$, giving $\sum_{e \in E(T)} y(e) = y(b_0 b_j) + y(a_2 b_0) + y(a_2 b_j) = 1 + (-1) + 0 = 0$.

Consequently, *every* non-negative cross-triangle assignment $w \ge 0$ on $E_{\mathrm{cross}}$ satisfies the exact conservation law
$$\omega_w(b_0 b_1) + \omega_w(b_0 b_2) + \omega_w(b_0 b_3) - \omega_w(a_2 b_0) \;=\; \sum_{T} w(T) \sum_{e \in E(T)} y(e) \;=\; 0,$$
whereas feasibility ($\omega_w(b_0 b_j) \ge 1/2$ and $\omega_w(a_2 b_0) \le 1$) requires the left-hand side to be at least $\frac{3}{2} - 1 = +\frac{1}{2} > 0$. Notice what this conservation law tells us constructively: **the maximum sum of loads achievable on $\{b_0 b_1, b_0 b_2, b_0 b_3\}$ inside $(A_1, A_5)$ is $1$, leaving an unavoidable shortfall of exactly $1/2$ on one intra-$A_5$ edge!**

### 3.3 Subcase A ($t = 4, |A_5| = 5$): Supplemental Two-Blob Tables `valid_5x4_two_edges` and `valid_5x5_two_edges`

When $t = 4$ and $|A_5| = 5$ (so $|A_1| \in \{4, 5\}$), the vertex $x = a_0 \in A_5$ on the size-$5$ side loses two cross-edges $\{a_0 b_0, a_0 b_1\}$ into $B = A_1$, leaving **`2` surviving cross-edges** $\{a_0 b_2, a_0 b_3\}$ when $|A_1| = 4$ (or `3` surviving cross-edges $\{a_0 b_2, a_0 b_3, a_0 b_4\}$ when $|A_1| = 5$). Because $x = a_0$ has $4$ intra-$A_5$ edges $\{a_0 a_1, a_0 a_2, a_0 a_3, a_0 a_4\}$ requiring total load $4 \times \frac{1}{2} = 2$, and `2` surviving cross-edges have total cross-capacity $2 \times 1 = 2$, the degree bottleneck *just barely* remains feasible!

In `Erdos76/Pentagon.lean` (`L3048–3178`), we prove **`prop_AB_five_two_edges`** for any $|A| = 5, |B| \in \{4, 5\}$ minus at most two cross-edges incident to $x_0 \in A$ via the polymorphic integer table transport `isCrossHalfPacking_of_validTwoBlobTable` (`Erdos76/PentagonBase.lean:1159–1221`, where integer table entries $w_L(i_1, i_2, j)$ on $\{a_{i_1}, a_{i_2}, b_j\}$ and $w_R(i, j_1, j_2)$ on $\{a_i, b_{j_1}, b_{j_2}\}$ are divided by **$2r$**):

1. **`valid_5x4_two_edges` (`Pentagon.lean:3048–3056`, $|A| = 5, |B| = 4$, forbidden $\{a_0 b_0, a_0 b_1\}$, parameter $r = 6$, denominator $2r = 12$, `56` nonzero triangles, total weight $8$):**
   - **Intra-$A$ triangles $\{a_{i_1}, a_{i_2}, b_j\}$ ($0 \le i_1 < i_2 < 5$):**
     $$w(\{a_0, a_{i_2}, b_j\}) = \begin{cases} 0 & j \in \{0, 1\}, \\ \frac{3}{12} = \frac{1}{4} & j \in \{2, 3\}, \end{cases} \qquad w(\{a_{i_1}, a_{i_2}, b_j\}) = \begin{cases} \frac{2}{12} = \frac{1}{6} & 1 \le i_1 < i_2,\; j \in \{0, 1\}, \\ \frac{1}{12} & 1 \le i_1 < i_2,\; j \in \{2, 3\}. \end{cases}$$
     *(Check: for $a_0 a_{i_2}$, sum is $0 + 0 + \frac{1}{4} + \frac{1}{4} = \frac{1}{2}$; for $a_{i_1} a_{i_2}$ with $i_1 \ge 1$, sum is $\frac{1}{6} + \frac{1}{6} + \frac{1}{12} + \frac{1}{12} = \frac{1}{2}$.)*
   - **Intra-$B$ triangles $\{a_i, b_{j_1}, b_{j_2}\}$ ($0 \le j_1 < j_2 < 4$):**
     $$w(\{a_0, b_{j_1}, b_{j_2}\}) = 0, \qquad w(\{a_i, b_{j_1}, b_{j_2}\}) = \begin{cases} \frac{2}{12} = \frac{1}{6} & i \in \{1, 2\}, \\ \frac{1}{12} & i \in \{3, 4\}. \end{cases}$$
     *(Check: every $b_{j_1} b_{j_2}$ receives $0 + \frac{1}{6} + \frac{1}{6} + \frac{1}{12} + \frac{1}{12} = \frac{1}{2}$.)*
   - **Cross-edge loads:** $\omega(a_0 b_0) = \omega(a_0 b_1) = 0$; $\omega(a_0 b_2) = \omega(a_0 b_3) = 4 \cdot \frac{1}{4} = 1$; for $i \in \{1, 2\}$, $\omega(a_i b_j) = 1$ ($j < 2$: $3 \cdot \frac{1}{6} + 3 \cdot \frac{1}{6} = 1$; $j \ge 2$: $\frac{1}{4} + 3 \cdot \frac{1}{12} + 3 \cdot \frac{1}{6} = 1$); and for $i \in \{3, 4\}$, $\omega(a_i b_j) = \frac{3}{4} \le 1$ for all $j \in \{0, 1, 2, 3\}$.

2. **`valid_5x5_two_edges` (`Pentagon.lean:3058–3065`, $|A| = 5, |B| = 5$, forbidden $\{a_0 b_0, a_0 b_1\}$, parameter $r = 12$, denominator $2r = 24$, `82` nonzero triangles, total weight $10$):**
   - **Intra-$A$ triangles $\{a_{i_1}, a_{i_2}, b_j\}$ ($0 \le i_1 < i_2 < 5$):**
     $$w(\{a_0, a_{i_2}, b_j\}) = \begin{cases} 0 & j \in \{0, 1\}, \\ \frac{4}{24} = \frac{1}{6} & j \in \{2, 3, 4\}, \end{cases} \qquad w(\{a_{i_1}, a_{i_2}, b_j\}) = \begin{cases} \frac{3}{24} = \frac{1}{8} & 1 \le i_1 < i_2,\; j \in \{0, 1\}, \\ \frac{2}{24} = \frac{1}{12} & 1 \le i_1 < i_2,\; j \in \{2, 3, 4\}. \end{cases}$$
   - **Intra-$B$ triangles $\{a_i, b_{j_1}, b_{j_2}\}$ ($0 \le j_1 < j_2 < 5$):**
     $$w(\{a_0, b_{j_1}, b_{j_2}\}) = 0, \qquad w(\{a_i, b_{j_1}, b_{j_2}\}) = \frac{3}{24} = \frac{1}{8} \quad (i \in \{1, 2, 3, 4\}).$$
   - **Cross-edge loads:** $\omega(a_0 b_0) = \omega(a_0 b_1) = 0$; $\omega(a_0 b_j) = 4 \cdot \frac{1}{6} = \frac{2}{3} \le 1$ ($j \ge 2$); for $i \in \{1, 2, 3, 4\}$, $\omega(a_i b_j) = 3 \cdot \frac{1}{8} + 4 \cdot \frac{1}{8} = \frac{7}{8} \le 1$ ($j < 2$) and $\omega(a_i b_j) = \frac{1}{6} + 3 \cdot \frac{1}{12} + 4 \cdot \frac{1}{8} = \frac{11}{12} \le 1$ ($j \ge 2$).

### 3.4 Subcase B ($t = 3, |A_1| = 3, |A_5| = 4$): The Formal 3-Blob Repair (`prop_ABC_three_four_complete`)

Now return to the obstructed case $t = 3$, $|A_1| = 3$, $|A_5| = 4$, where Proposition 3.1 proves that $(A_1, A_5)$ **cannot** be half-packed in isolation. How can Lemma 5.8 possibly still be true?

**The Global 3-Blob Insight.** Inspect *all* triangles in the manual seed packing $\mathcal{T} = \{xyz,\; uxa,\; uv_1w_1,\; uv_2w_2,\; uv_3w_3\}$ constructed at `L1370–1374`:
- $xyz$ has vertices in $(A_5, A_2, A_1)$;
- $uxa$ has vertices in $(\{u\}, A_5, A_1)$;
- Each star triangle $u v_j w_j$ ($j \in \{1, 2, 3\}$) has $v_j \in A_2$ and $w_j \in A_3 \cup A_4$ (specifically $w_j \in A_3$ when $uv_j$ is red, so $v_j w_j \in A_2 \times A_3$ is red; and $w_j \in A_4$ when $uv_j$ is blue, so $v_j w_j \in A_2 \times A_4$ is blue!).

Notice what is **completely untouched** by $\mathcal{T}$: **zero edges of $\mathcal{T}$ lie in the adjacent red cross-bipartite graph $A_5 \times A_4$** (`crossEdges (A 3) (A 4) ∩ E_u = ∅` in ` Fin 5` $0$-indexed notation `A 0 .. A 4`, `Erdos76/Pentagon.lean:3899–3911`)! In a pentagon blow-up, each intra-$A_5$ edge needs total load $1$, ordinarily supplied as $\frac{1}{2}$ from $(A_1, A_5)$ plus $\frac{1}{2}$ from $(A_5, A_4)$ (or from blue diagonals—here we repair the **red $5$-cycle** directly!). Because $A_5 \times A_4$ is a **complete** $4 \times |A_4|$ bipartite graph ($|A_4| \in \{3, 4\}$) with *no* removed seed edges at all, $A_5 \times A_4$ has spare cross-edge capacity to supply load **$\frac{1}{2} + \frac{1}{2} = 1$** on one designated intra-$A_5$ "hole" edge $b_0 b_3 \in \binom{A_5}{2}$, relieving $(A_1, A_5)$ of exactly the $+\frac{1}{2}$ Farkas deficit identified in Section 3.2!

#### Step 1: The Single-Hole Packing $w_{AB}$ on $(A_1, A_5) \setminus \{a_0 b_0, a_1 b_0\}$ (`valid_3x4_single_hole`)

Label $A = A_1 = \{a_0, a_1, a_2\}$ so that $a_2 \in A_1$ is not paired with $x$ in $F_{AB}$ (so the deleted edges lie in $\{a_0 b_0, a_1 b_0\}$), and label $B = A_5 = \{b_0, b_1, b_2, b_3\}$ with $b_0 = x$. In `Erdos76/Pentagon.lean:3067–3075`, `valid_3x4_single_hole` (`validTwoBlobTableGen 3 4 3`, parameter $r = 3$, denominator $2r = 6$) assigns exact rational weights to `17` allowed cross-triangles (total weight $4$):

| Triangle Family | Explicit Triangles ($17$ total) | Weight $w_{AB}(T)$ | Count | Subtotal Weight |
| :--- | :--- | :---: | :---: | :---: |
| **Type L** ($2$ in $A$, $1$ in $B \setminus \{b_0\}$) | $\{a_0, a_1, b_j\},\; \{a_0, a_2, b_j\},\; \{a_1, a_2, b_j\}$ for $j \in \{1, 2, 3\}$ | $\dfrac{1}{6}$ | `9` | $\dfrac{9}{6} = \dfrac{3}{2}$ |
| **Type R at $b_0$** (via lone neighbor $a_2$) | $\{a_2, b_0, b_1\},\; \{a_2, b_0, b_2\}$ *(omitting $\{a_2, b_0, b_3\}$!)* | $\dfrac{3}{6} = \dfrac{1}{2}$ | `2` | $1$ |
| **Type R at $a_0$** ($2$ in $\{b_1, b_2, b_3\}$) | $\{a_0, b_1, b_2\},\; \{a_0, b_1, b_3\},\; \{a_0, b_2, b_3\}$ | $\dfrac{2}{6} = \dfrac{1}{3}$ | `3` | $1$ |
| **Type R at $a_1$** ($2$ in $\{b_1, b_2, b_3\}$) | $\{a_1, b_1, b_2\},\; \{a_1, b_1, b_3\},\; \{a_1, b_2, b_3\}$ | $\dfrac{1}{6}$ | `3` | $\dfrac{3}{6} = \dfrac{1}{2}$ |

Every single edge load of $w_{AB}$ is immediate by inspection:
- **Intra-$A$ edges ($3$ edges):** Each $a_{i_1} a_{i_2}$ belongs to `3` Type-L triangles ($j = 1, 2, 3$) of weight $\frac{1}{6}$, so $\omega_{w_{AB}}(a_{i_1} a_{i_2}) = \frac{3}{6} = \frac{1}{2}$.
- **Intra-$B$ edges ($6$ edges):**
  - $\omega_{w_{AB}}(b_0 b_1) = w_{AB}(\{a_2, b_0, b_1\}) = \frac{1}{2}$ and $\omega_{w_{AB}}(b_0 b_2) = w_{AB}(\{a_2, b_0, b_2\}) = \frac{1}{2}$;
  - **$\omega_{w_{AB}}(b_0 b_3) = 0$** (the single designated zero-load hole);
  - For $1 \le j_1 < j_2 \le 3$, $\omega_{w_{AB}}(b_{j_1} b_{j_2}) = \frac{1}{3} + \frac{1}{6} = \frac{1}{2}$.
- **Cross-edges in $A \times B$ ($12$ pairs):**

| Cross-Edge | $b_0$ | $b_1$ | $b_2$ | $b_3$ |
| :---: | :---: | :---: | :---: | :---: |
| **$a_0$** | **$0$** *(deleted)* | $\frac{2}{6} + \frac{4}{6} = 1$ | $\frac{2}{6} + \frac{4}{6} = 1$ | $\frac{2}{6} + \frac{4}{6} = 1$ |
| **$a_1$** | **$0$** *(deleted)* | $\frac{2}{6} + \frac{2}{6} = \frac{2}{3}$ | $\frac{2}{6} + \frac{2}{6} = \frac{2}{3}$ | $\frac{2}{6} + \frac{2}{6} = \frac{2}{3}$ |
| **$a_2$** | $\frac{1}{2} + \frac{1}{2} = \mathbf{1}$ | $\frac{2}{6} + \frac{1}{2} = \frac{5}{6}$ | $\frac{2}{6} + \frac{1}{2} = \frac{5}{6}$ | $\frac{2}{6} + 0 = \frac{1}{3}$ |

#### Step 2: Patching the Single Hole $b_0 b_3$ Across Complete $B \times C$ (`prop_ABC_three_four_complete`)

Now let $C = A_4$ with $|C| \in \{3, 4\}$, where all cross-edges $B \times C$ are present (`Pentagon.lean:3182–3489`). Choose *any* vertex $c_* \in C$. Because a single edge $\{b_0 c_*\}$ (respectively $\{b_3 c_*\}$) is a matching of size $1$ between $B$ ($|B| = 4$) and $C$ ($|C| \in \{3, 4\}$), Proposition 5.2(b) (`prop_AB_matching`, `PentagonBase.lean:2067`) furnishes two cross half-packings on $(B, C)$:
- $w_0$ supported on cross-triangles of $(B \times C) \setminus \{b_0 c_*\}$, giving load $\frac{1}{2}$ to every edge in $\binom{B}{2} \cup \binom{C}{2}$, load **$0$ on $b_0 c_*$**, and load $\le 1$ on all other cross-edges of $B \times C$;
- $w_1$ supported on cross-triangles of $(B \times C) \setminus \{b_3 c_*\}$, giving load $\frac{1}{2}$ to every edge in $\binom{B}{2} \cup \binom{C}{2}$, load **$0$ on $b_3 c_*$**, and load $\le 1$ on all other cross-edges of $B \times C$.

Set $T_* := \{c_*, b_0, b_3\}$ and define the combined three-blob weight function (`Pentagon.lean:3314–3316`):
$$w(T) \;:=\; w_{AB}(T) \;+\; \frac{1}{2}\, w_0(T) \;+\; \frac{1}{2}\, w_1(T) \;+\; \frac{1}{2}\,\mathbf{1}_{T = \{c_*, b_0, b_3\}}.$$
Let us check every edge load of $w$ across $A \sqcup B \sqcup C$ (verified for both $|C| = 3$, yielding `37` nonzero triangles of total weight $9$, and $|C| = 4$, yielding `50` nonzero triangles of total weight $21/2$):

1. **Intra-$A$ edges $e \in \binom{A}{2}$:** $\omega_w(e) = \frac{1}{2} + 0 + 0 + 0 = \frac{1}{2}$.
2. **Intra-$C$ edges $e \in \binom{C}{2}$:** $\omega_w(e) = 0 + \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{2} + 0 = \frac{1}{2}$.
3. **Non-hole intra-$B$ edges $e \in \binom{B}{2} \setminus \{b_0 b_3\}$:** $\omega_w(e) = \frac{1}{2} + \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{2} + 0 = 1$.
4. **The hole edge $b_0 b_3 \in \binom{B}{2}$:** $\omega_w(b_0 b_3) = 0 + \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2} = 1$!
5. **Cross-edges in $(A \times B) \setminus \{a_0 b_0, a_1 b_0\}$:** $\omega_w(e) = \omega_{w_{AB}}(e) \le 1$ (and $0$ on $\{a_0 b_0, a_1 b_0\}$).
6. **Cross-edges $b_0 c_*$ and $b_3 c_*$ in $B \times C$:**
   $$\omega_w(b_0 c_*) \;=\; 0 + \frac{1}{2}(0) + \frac{1}{2}\omega_{w_1}(b_0 c_*) + \frac{1}{2} \;\le\; \frac{1}{2} + \frac{1}{2} \;=\; 1,$$
   $$\omega_w(b_3 c_*) \;=\; 0 + \frac{1}{2}\omega_{w_0}(b_3 c_*) + \frac{1}{2}(0) + \frac{1}{2} \;\le\; \frac{1}{2} + \frac{1}{2} \;=\; 1.$$
7. **All remaining cross-edges $e \in (B \times C) \setminus \{b_0 c_*, b_3 c_*\}$:** $\omega_w(e) = \frac{1}{2}\omega_{w_0}(e) + \frac{1}{2}\omega_{w_1}(e) \le \frac{1}{2} + \frac{1}{2} = 1$.

Thus $w$ is a valid `IsThreeBlobPacking A₁ A₅ A₄` (`PentagonBase.lean:740`), saturating $\binom{A_5}{2}$ completely to load $1$ while placing load $\frac{1}{2}$ on $\binom{A_1}{2}$ and $\binom{A_4}{2}$.

#### Step 3: Global $2 + 2 + 1 = 5$ Gluing Around the Red $5$-Cycle (`fiveCyclePacking_of_two_three_one`)

To assemble the full red $5$-cycle fractional packing on $(A_1, A_2, A_3, A_4, A_5)$ (`Pentagon.lean:3934–3950`), we combine three pieces around pivot blob $A_1$ using `fiveCyclePacking_of_two_three_one` (`PentagonBase.lean:3009`):
- **Left 3-blob chain $(A_1, A_5, A_4)$:** packed by $w_L := w$ from `prop_ABC_three_four_complete`, giving intra-loads $\bigl(\frac{1}{2}, 1, \frac{1}{2}\bigr)$ on $(A_1, A_5, A_4)$;
- **Right 3-blob chain $(A_1, A_2, A_3)$:** packed by $w_R := w_{12} + w_{23}$ (gluing two standard matching half-packings across $A_1 \times A_2$ and $A_2 \times A_3$ via `IsCrossHalfPacking.glue_three`), giving intra-loads $\bigl(\frac{1}{2}, 1, \frac{1}{2}\bigr)$ on $(A_1, A_2, A_3)$;
- **Opposite 2-blob link $(A_3, A_4)$:** packed by a standard matching half-packing $w_{34}$ (`prop_AB_matching`), giving intra-loads $\bigl(\frac{1}{2}, \frac{1}{2}\bigr)$ on $(A_3, A_4)$.

Summing $w_{R,0} := w_L + w_R + w_{34}$ produces a complete red $5$-cycle cross-packing (`IsFiveCycleCrossPacking A E_R w_R0`, `PentagonBase.lean:2889`): every unordered pair inside every blob $\binom{A_i}{2}$ receives exact total load $1$ ($A_1$: $\frac{1}{2} + \frac{1}{2} + 0 = 1$; $A_5$: $1 + 0 + 0 = 1$; $A_4$: $\frac{1}{2} + 0 + \frac{1}{2} = 1$; $A_2$: $0 + 1 + 0 = 1$; $A_3$: $0 + \frac{1}{2} + \frac{1}{2} = 1$), and every surviving red cross-edge receives load $\le 1$. Meanwhile, because $\{A_1, A_5\}$ is adjacent rather than distance-$2$ along the pentagon, the blue diagonal $5$-cycle $(A_1, A_3, A_5, A_2, A_4)$ never encounters the two-edge star $\{xz, xa\}$ (`Pentagon.lean:3888–3895`) and is packed pairwise via `fiveCyclePacking_of_pairwise` to form `IsFiveCycleCrossPacking _ E_B w_B0`.

Finally, `fpack_pentagon_gluing_lower` (`PentagonBase.lean:3172`) restricts $w_{R,0}$ to cross-triangles whose unique intra-blob edge is **red** (contributing $\sum_{i=1}^5 |E_R[A_i]|$ to $\nu^*(G)$) and restricts $w_{B,0}$ to cross-triangles whose unique intra-blob edge is **blue** (contributing $\sum_{i=1}^5 |E_B[A_i]|$ to $\nu^*(G^c)$). Because red cross-edges, blue cross-edges, red intra-blob edges, blue intra-blob edges, and the $t + 2$ seed triangles of $\mathcal{T} = \mathcal{P}_R \cup \mathcal{P}_B$ occupy pairwise disjoint edge sets, adding the `{0, 1}`-indicators of $\mathcal{P}_R$ and $\mathcal{P}_B$ yields
$$\operatorname{pack}(G) \;=\; 3\bigl(\nu^*(G) + \nu^*(G^c)\bigr) \;\ge\; 3 \sum_{i=1}^5 \bigl(|E_R[A_i]| + |E_B[A_i]|\bigr) + 3|\mathcal{T}| \;=\; 3 \sum_{i=1}^5 \binom{|A_i|}{2} + 3(t + 2) \;=\; \operatorname{pack}(H) + 3(t + 1),$$
discharging Lemma 5.8 (`lem_pentagon_balanced_mistake`) unconditionally (`0` `sorry` declarations).

---

## Section 4 — Specification Integrity and Multi-Kernel Audit (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`)

### 4.1 Line-by-Line Semantic Audit of `Challenge.lean`

In formal mathematical benchmarks, a proof is only as trustworthy as its theorem statement: subtle definition errors—such as counting diagonal self-loops in `Sym2 V`, taking `Nat.sInf ∅ = 0`, requiring non-canonical constructive `Decidable` instances in existential witnesses, or proving only one side of an asymptotic constant—can trivialize or distort a theorem while still passing typechecking.

`Challenge.lean` (`141` physical lines) imports **ten stock Mathlib modules and zero project files**. Below we audit every single declaration in `Challenge.lean` (`Erdos76Challenge` namespace):

| Declaration (`Challenge.lean`) | Lines | Mathematical Meaning & Anti-Vacuity Audit |
| :--- | :---: | :--- |
| `TwoEdgeColoring V := Sym2 V → Bool` | `36–37` | Total Boolean function on unordered pairs `Sym2 V` (`true` = red, `false` = blue). Diagonal values `c s(v, v)` are ignored by `graphOfColoring`, matching standard loopless $K_V$ edge-colorings. |
| `graphOfColoring c : SimpleGraph V` | `39–48` | Defines `Adj u v := u ≠ v ∧ c s(u, v) = true`, proving `symm` via `Sym2.eq_swap` and `loopless` via `u ≠ v`, plus constructive `DecidableRel` when `[DecidableEq V]`. Ensures `(graphOfColoring c)ᶜ.Adj u v ↔ u ≠ v ∧ c s(u, v) = false`. |
| `IsMonochromaticTriangle G T : Prop` | `49–51` | `G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T`. In Mathlib, `H.IsNClique 3 T` asserts `H.IsClique T ∧ T.card = 3`, guaranteeing $|T| = 3$ and that all $3$ off-diagonal pairs in $T$ are adjacent in $G$ (all red) or all $3$ are adjacent in $G^c$ (all blue). |
| `monoTriangles G : Finset (Finset V)` | `53–56` | `G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3`. Exact finite set of all monochromatic triangles (`T ∈ monoTriangles G ↔ IsMonochromaticTriangle G T`). |
| `IsEdgeDisjointFamily P : Prop` | `58–66` | `(P : Set (Finset V)).Pairwise fun T₁ T₂ ↦ (T₁ ∩ T₂).card ≤ 1`. Because `Set.Pairwise` quantifies over *distinct* elements $T_1 \neq T_2$ in `P`, self-pairs $(T, T)$ are rightly excluded, and for any two $3$-element sets $T_1, T_2$, $|T_1 \cap T_2| \le 1$ holds if and only if they share zero unordered edges $s(u, v)$ with $u \neq v$ (`card_inter_le_one_iff_disjoint_triangleEdges`). |
| `IsMonochromaticEdgeDisjointTrianglePacking G P` | `68–71` | `(∀ T ∈ P, IsMonochromaticTriangle G T) ∧ IsEdgeDisjointFamily P`. Direct, unencoded propositional specification used directly inside `erdos_76_lower_bound`, `erdos_76_sharp`, and `erdos_76_sharp_two_coloring`—so those three challenge theorems do not even depend on `monoTrianglePackings`, `maxPackingNumber`, or `minMonoPackingNumber`! |
| `monoTrianglePackings G` & `maxPackingNumber G` | `73–81` | `(monoTriangles G).powerset.filter IsEdgeDisjointFamily` and `(monoTrianglePackings G).sup Finset.card`. Non-empty for *every* $G$ because `∅ ∈ monoTrianglePackings G` (`IsEdgeDisjointFamily ∅` holds vacuously), so `sup Finset.card` over `ℕ` (bottom `0`) equals the true maximum packing cardinality $\nu_{\mathrm{mono}}(G)$. |
| `minMonoPackingNumber (n : ℕ) : ℕ` | `83–87` | `sInf (Set.range fun G : SimpleGraph (Fin n) ↦ by classical exact maxPackingNumber G)`. Critically: for *every* $n \in \mathbb{N}$ (including $n = 0$), the type `SimpleGraph (Fin n)` is inhabited (e.g., by `⊥`), so `Set.range ...` is a **non-empty** subset of `ℕ`! Therefore `Nat.sInf` is the true minimum $\min_G \nu_{\mathrm{mono}}(G)$—never triggering `sInf ∅ = 0`—and `classical` inside the range lambda quantifies over *all* mathematical `SimpleGraph (Fin n)` values. |
| `erdos_76_lower_bound` | `93–99` | $\forall \varepsilon > 0,\ \exists N_0,\ \forall n \ge N_0,\ \forall G\ [\mathrm{DecidableRel}\ G.\mathrm{Adj}],\ \exists P,\ \mathrm{IsMonochromaticEdgeDisjointTrianglePacking}\ G\ P \wedge (\frac{1}{12} - \varepsilon)n^2 \le |P|$. Notice that `(n : ℝ) ^ 2` and `(P.card : ℝ)` are cast to `ℝ` *before* subtraction/comparison, avoiding natural-number truncated subtraction (`ℕ` `a - b = 0` traps!). |
| `erdos_76_sharp` | `106–116` | Conjoins the universal lower bound $(1/12 - \varepsilon)n^2 \le |P|$ across all $G$ with the existential extremal upper bound $\exists G_0,\ \forall P,\ \mathrm{Packing}\ G_0\ P \to |P| \le (1/12 + \varepsilon)n^2$, certifying that $1/12$ cannot be improved in either direction. |
| `erdos_76_tendsto` | `121–124` | `Tendsto (fun n : ℕ ↦ (minMonoPackingNumber n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 12 : ℝ))`. Standard Mathlib topological filter convergence $\lim_{n \to \infty} f(n)/n^2 = 1/12$ in `ℝ`. |
| `erdos_76_sharp_two_coloring` | `129–139` | Identical two-sided sharp theorem phrased directly over `c : TwoEdgeColoring (Fin n)` (`Sym2 (Fin n) → Bool`) with *zero* `[DecidableRel]` typeclass binders, proving that the `SimpleGraph` encoding introduces no hidden constructivity restriction. |

### 4.2 Exact Diff Audit (`Challenge.lean` vs. `Solution.lean`) and Compile-Time Axiom Enforcement (`Audit.lean`)

1. **`Challenge.lean` vs. `Solution.lean`:** Every public `import`, definition, type signature, and theorem header in `Solution.lean` (`139` lines) is character-for-character identical to `Challenge.lean` (`141` lines), differing solely in adding the private implementation import `import Erdos76.Main` and replacing the four `by sorry` placeholders with the four unconditional proof terms `Erdos76.erdos_76_lower_bound`, `Erdos76.erdos_76_sharp`, `Erdos76.erdos_76_tendsto`, and `Erdos76.erdos_76_sharp_two_coloring`.
2. **Repository-Wide Source Audit:** Across all `490` `.lean` files (`60,639` lines) in `jsp-000093-erdos76`:
   - Every file begins with the Lean 4.36 module-system `module` header and stays well under the `10,000`-line Palomar module cap (maximum: `Erdos76/Pentagon.lean` at `7,589` lines), enforced by `scripts/check-lean-sources.py`.
   - Zero `sorry` tokens exist anywhere outside `Challenge.lean`'s four specification stubs.
   - Zero custom `axiom` declarations and zero `native_decide` / `Lean.ofReduceBool` invocations exist anywhere in the repository.
3. **Compile-Time `collectAxioms` Enforcement (`Audit.lean`):** At elaboration time, `Audit.lean` runs `Lean.collectAxioms` across **`73` declarations**—comprising **`69` foundational, intermediate, certificate-soundness, and pillar theorems** in the `Erdos76` namespace plus **all `4` public challenge theorems** in `Erdos76Challenge`—and throws a hard compile error if any theorem depends on any axiom outside `[propext, Classical.choice, Quot.sound]`.

### 4.3 Sandboxed Six-Kernel Verification Architecture (`comparator.json` & `lake comparator --paranoid`)

To guard against any bug in a single proof-assistant implementation, `comparator.json` specifies the exact Palomar judgment contract:

```json
{
  "challenge_module": "Challenge",
  "solution_module": "Solution",
  "theorem_names": [
    "Erdos76Challenge.erdos_76_lower_bound",
    "Erdos76Challenge.erdos_76_sharp",
    "Erdos76Challenge.erdos_76_tendsto",
    "Erdos76Challenge.erdos_76_sharp_two_coloring"
  ],
  "permitted_axioms": [
    "propext",
    "Quot.sound",
    "Classical.choice"
  ]
}
```

Executing `./scripts/verify-comparator.sh` and `lake comparator --paranoid` (automated in `.github/workflows/ci.yml` and `.github/workflows/palomar-preflight.yml`) elaborates `Challenge` and `Solution` in separate `bubblewrap` (`bwrap`) sandboxes, verifies definition and theorem-type alpha-equivalence across the module boundary, checks that the transitive axiom closure of all four target theorems is contained in `{propext, Quot.sound, Classical.choice}`, exports the low-level kernel declaration stream via `leanexport`, and replays the entire proof from scratch through **six independent typecheckers** bundled with `leanprover/lean4:v4.36.0`:

| # | Kernel Binary | Implementation Language & Independent Verification Role |
| :-: | :--- | :--- |
| **1** | `leanchecker --fresh` | Reference Lean 4 C++ kernel re-typechecking all compiled `.olean` declarations from scratch in a fresh environment. |
| **2** | `leanchecker-paranoid` | Hardened paranoid C++ kernel replay disabling environment trust shortcuts. |
| **3** | `lean4lean` | Independent kernel written in Lean 4 itself (Mario Carneiro's formalization of Lean 4's type theory), checking the `leanexport` stream. |
| **4** | `nanoda_bin` | Independent multi-threaded Rust kernel (`nanoda_rs`) checking the `leanexport` declaration stream with independent universe, inductive, and quotient rules. |
| **5** | `con-leche` | Independent external Lean 4 typechecker validating exported kernel terms without sharing Lean's C++ reducer. |
| **6** | `con-ron` | Independent external kernel bundled with the Palomar / Lean `v4.36.0` toolchain for cross-implementation consensus. |

#### Reproducible Audit Commands

```bash
# 1. Fetch precompiled stock Mathlib cache and build library + compile-time axiom audit
lake exe cache get
LEAN_NUM_THREADS=2 lake build

# 2. Fresh reference-kernel replay of Solution
lake env leanchecker --fresh Solution

# 3. Sandboxed Palomar comparator & full six-kernel paranoid replay (requires bubblewrap)
./scripts/verify-comparator.sh
lake comparator --paranoid
```
