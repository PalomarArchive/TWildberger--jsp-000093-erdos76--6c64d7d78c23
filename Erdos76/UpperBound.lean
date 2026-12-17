module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Erdős Problem #76 (`JSP-000093`) — Face 1: Tight Extremal Upper Bounds (`0` `sorry`s)

Completely proves the finite, fractional, and asymptotic upper-bound direction of Erdős Problem #76
via the balanced complete bipartite coloring $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$
(`balancedBipartiteGraph n`):

1. **General Edge-Count Bounds**:
   - `three_mul_maxTrianglePacking_le_card_edgeFinset`: $3 \nu(H) \le |E(H)|$.
   - `maxTrianglePacking_eq_zero_of_cliqueFree` & `nuStar_eq_zero_of_cliqueFree`: triangle-free
     graphs satisfy $\nu(H) = 0$ and $\nu^*(H) = 0$.
2. **Balanced Bipartite Extremal Construction (`balancedBipartiteGraph n`)**:
   - Red (`balancedBipartiteGraph n`) is triangle-free (`balancedBipartiteGraph_cliqueFree_three`).
   - Blue (`(balancedBipartiteGraph n)ᶜ`) is the disjoint union $K_{\lfloor n/2 \rfloor} \sqcup
     K_{\lceil n/2 \rceil}$ with exact edge count
     $$\binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2} = \left\lfloor \frac{(n-1)^2}{4} \right\rfloor \quad (n \ge 1).$$
3. **Exact Finite & Asymptotic Integral Upper Bounds**:
   - `maxPackingNumber_balancedBipartiteGraph_le_exact`:
     $\nu_{\mathrm{mono}}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) \le
      \lfloor (\binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2}) / 3 \rfloor$.
   - `maxPackingNumber_balancedBipartiteGraph_le_pred_sq_div_twelve` ($n \ge 1$):
     $\nu_{\mathrm{mono}}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) \le \lfloor (n - 1)^2 / 12 \rfloor$.
   - `erdos_76_upper_bound_exact` & `minMonoPackingNumber_le_sq_div_twelve`:
     $f(n) \le \lfloor n^2 / 12 \rfloor$ for every $n \in \mathbb{N}$.
   - `erdos_76_upper_bound_asymptotic`: for every $\varepsilon > 0$ and $n \in \mathbb{N}$, there
     exists a 2-coloring of $K_n$ in which every pairwise edge-disjoint monochromatic triangle
     packing has cardinality at most $(1/12 + \varepsilon) n^2$ (indeed at most $n^2 / 12$).
4. **Exact Fractional Value (`fpack_balancedBipartiteGraph_eq`)**:
   - Proves the `"if"` direction of Gruslys–Letzter Theorem 2.4 (`thm:frac-main-extremal`): for all
     $n \ge 6$, $\operatorname{pack}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) = \lfloor (n - 1)^2 / 4 \rfloor$.

Every theorem in this module is proved unconditionally with **0 `sorry`s**.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. General Edge-Count & Triangle-Free Packing Bounds -/

section GeneralUpperBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every triangle packing in `H` uses at most $|E(H)|$ edges: $3 \nu(H) \le |E(H)|$. -/
theorem three_mul_maxTrianglePacking_le_card_edgeFinset
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    3 * maxTrianglePacking H ≤ H.edgeFinset.card := by
  have h1 : (maxTrianglePacking H : ℝ) ≤ nuStar H := maxTrianglePacking_le_nuStar H
  have h2 : 3 * nuStar H ≤ (H.edgeFinset.card : ℝ) := three_mul_nuStar_le_card_edgeFinset H
  have hreal : ((3 * maxTrianglePacking H : ℕ) : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hreal

theorem maxTrianglePacking_le_div_three (H : SimpleGraph V) [DecidableRel H.Adj] :
    maxTrianglePacking H ≤ H.edgeFinset.card / 3 := by
  have h := three_mul_maxTrianglePacking_le_card_edgeFinset H
  omega

theorem IsTrianglePacking.three_mul_card_le_edgeFinset
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset V)}
    (hP : IsTrianglePacking H P) :
    3 * P.card ≤ H.edgeFinset.card :=
  (Nat.mul_le_mul_left 3 hP.card_le).trans (three_mul_maxTrianglePacking_le_card_edgeFinset H)

theorem IsTrianglePacking.card_le_div_three
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset V)}
    (hP : IsTrianglePacking H P) :
    P.card ≤ H.edgeFinset.card / 3 :=
  hP.card_le.trans (maxTrianglePacking_le_div_three H)

lemma maxTrianglePacking_eq_zero_of_cliqueFree
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.CliqueFree 3) :
    maxTrianglePacking H = 0 := by
  obtain ⟨P, hP, hcard⟩ := exists_maxTrianglePacking H
  rw [← hcard, Finset.card_eq_zero]
  ext T
  simp only [notMem_empty, iff_false]
  intro hT
  exact hH T (hP.1 T hT)

lemma nuStar_eq_zero_of_cliqueFree {H : SimpleGraph V} (hH : H.CliqueFree 3) :
    nuStar H = 0 := by
  apply le_antisymm _ (nuStar_nonneg H)
  unfold nuStar
  refine csSup_le (fractionalPackingWeights_nonempty H) ?_
  rintro x ⟨w, hw, rfl⟩
  have hw0 : ∀ T : Finset V, w T = 0 := by
    intro T
    by_contra hne
    exact hH T (hw.1 T hne)
  simp [fractionalWeight, hw0]

end GeneralUpperBounds

/-! ### 2. Balanced Complete Bipartite Graph $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ -/

section BalancedBipartite

/-- The balanced complete bipartite graph $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ on `Fin n`,
partitioning `Fin n` into `leftHalf n = {i | i < n / 2}` and `rightHalf n = {i | n / 2 ≤ i}`. -/
def balancedBipartiteGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := decide (u.val < n / 2) ≠ decide (v.val < n / 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

instance instDecidableRelBalancedBipartiteGraph (n : ℕ) :
    DecidableRel (balancedBipartiteGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (decide (u.val < n / 2) ≠ decide (v.val < n / 2)))

/-- Left part $\{u \in \mathrm{Fin}\, n \mid u < \lfloor n / 2 \rfloor\}$ of cardinality
$\lfloor n / 2 \rfloor$. -/
def leftHalf (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n ↦ u.val < n / 2)

/-- Right part $\{u \in \mathrm{Fin}\, n \mid \lfloor n / 2 \rfloor \le u\}$ of cardinality
$\lceil n / 2 \rceil = n - \lfloor n / 2 \rfloor$. -/
def rightHalf (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n ↦ ¬ (u.val < n / 2))

lemma disjoint_leftHalf_rightHalf (n : ℕ) : Disjoint (leftHalf n) (rightHalf n) := by
  rw [Finset.disjoint_left]
  intro u huL huR
  simp only [leftHalf, rightHalf, mem_filter] at huL huR
  exact huR.2 huL.2

lemma card_leftHalf (n : ℕ) : (leftHalf n).card = n / 2 := by
  have hbij : (leftHalf n).card = (Finset.univ : Finset (Fin (n / 2))).card := by
    symm
    refine Finset.card_bij
      (fun (i : Fin (n / 2)) _ ↦ (⟨i.val, by omega⟩ : Fin n))
      (fun i _ ↦ by simp [leftHalf, i.isLt])
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun u hu ↦ by
        simp only [leftHalf, mem_filter, mem_univ, true_and] at hu
        exact ⟨⟨u.val, hu⟩, mem_univ _, rfl⟩)
  simpa using hbij

lemma card_rightHalf (n : ℕ) : (rightHalf n).card = n - n / 2 := by
  have hsum : (leftHalf n).card + (rightHalf n).card = n := by
    unfold leftHalf rightHalf
    simpa [Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u : Fin n ↦ u.val < n / 2))
  rw [card_leftHalf] at hsum
  omega

/-- `balancedBipartiteGraph n` is bipartite and therefore triangle-free (`CliqueFree 3`). -/
theorem balancedBipartiteGraph_cliqueFree_three (n : ℕ) :
    (balancedBipartiteGraph n).CliqueFree 3 := by
  intro T hT
  rw [is3Clique_iff] at hT
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := hT
  simp only [balancedBipartiteGraph] at hab hac hbc
  cases ha : decide (a.val < n / 2) <;>
    cases hb : decide (b.val < n / 2) <;>
    cases hc : decide (c.val < n / 2) <;>
    simp_all

lemma neighborFinset_compl_balancedBipartiteGraph_of_left {n : ℕ} {v : Fin n}
    (hv : v ∈ leftHalf n) :
    (balancedBipartiteGraph n)ᶜ.neighborFinset v = (leftHalf n).erase v := by
  have hv_lt : v.val < n / 2 := (mem_filter.mp hv).2
  rw [Finset.ext_iff]
  intro u
  rw [mem_neighborFinset, compl_adj, Finset.mem_erase, leftHalf, Finset.mem_filter]
  dsimp only [balancedBipartiteGraph]
  simp only [mem_univ, true_and, ne_eq]
  constructor
  · rintro ⟨hvu, hsame⟩
    refine ⟨Ne.symm hvu, ?_⟩
    by_contra hu_nlt
    apply hsame
    simp [hv_lt, hu_nlt]
  · rintro ⟨huv, hu_lt⟩
    refine ⟨Ne.symm huv, ?_⟩
    simp [hv_lt, hu_lt]

lemma neighborFinset_compl_balancedBipartiteGraph_of_right {n : ℕ} {v : Fin n}
    (hv : v ∈ rightHalf n) :
    (balancedBipartiteGraph n)ᶜ.neighborFinset v = (rightHalf n).erase v := by
  have hv_nlt : ¬ (v.val < n / 2) := (mem_filter.mp hv).2
  rw [Finset.ext_iff]
  intro u
  rw [mem_neighborFinset, compl_adj, Finset.mem_erase, rightHalf, Finset.mem_filter]
  dsimp only [balancedBipartiteGraph]
  simp only [mem_univ, true_and, ne_eq]
  constructor
  · rintro ⟨hvu, hsame⟩
    refine ⟨Ne.symm hvu, ?_⟩
    intro hu_lt
    apply hsame
    simp [hv_nlt, hu_lt]
  · rintro ⟨huv, hu_nlt⟩
    refine ⟨Ne.symm huv, ?_⟩
    simp [hv_nlt, hu_nlt]

private lemma two_mul_choose_two : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := two_mul_choose_two (k + 1)
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    rw [h1] at ih
    rw [h2, show (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 from
      Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    linarith

/-- Exact edge count of the complement `(balancedBipartiteGraph n)ᶜ = K_{\lfloor n/2 \rfloor} \sqcup
K_{\lceil n/2 \rceil}$. -/
theorem compl_balancedBipartiteGraph_card_edgeFinset (n : ℕ) :
    (balancedBipartiteGraph n)ᶜ.edgeFinset.card =
      (n / 2).choose 2 + (n - n / 2).choose 2 := by
  have hdeg := (balancedBipartiteGraph n)ᶜ.sum_degrees_eq_twice_card_edges
  have hunion : (Finset.univ : Finset (Fin n)) = leftHalf n ∪ rightHalf n := by
    ext v
    simp only [mem_univ, mem_union, leftHalf, rightHalf, mem_filter, true_and, true_iff]
    exact em (v.val < n / 2)
  rw [hunion, Finset.sum_union (disjoint_leftHalf_rightHalf n)] at hdeg
  have hsumL : ∑ v ∈ leftHalf n, (balancedBipartiteGraph n)ᶜ.degree v =
      (n / 2) * (n / 2 - 1) := by
    calc
      ∑ v ∈ leftHalf n, (balancedBipartiteGraph n)ᶜ.degree v
        = ∑ v ∈ leftHalf n, ((leftHalf n).erase v).card := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [← card_neighborFinset_eq_degree,
              neighborFinset_compl_balancedBipartiteGraph_of_left hv]
      _ = ∑ _v ∈ leftHalf n, (n / 2 - 1) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [card_erase_of_mem hv, card_leftHalf]
      _ = (n / 2) * (n / 2 - 1) := by simp [card_leftHalf]
  have hsumR : ∑ v ∈ rightHalf n, (balancedBipartiteGraph n)ᶜ.degree v =
      (n - n / 2) * (n - n / 2 - 1) := by
    calc
      ∑ v ∈ rightHalf n, (balancedBipartiteGraph n)ᶜ.degree v
        = ∑ v ∈ rightHalf n, ((rightHalf n).erase v).card := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [← card_neighborFinset_eq_degree,
              neighborFinset_compl_balancedBipartiteGraph_of_right hv]
      _ = ∑ _v ∈ rightHalf n, (n - n / 2 - 1) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [card_erase_of_mem hv, card_rightHalf]
      _ = (n - n / 2) * (n - n / 2 - 1) := by simp [card_rightHalf]
  rw [hsumL, hsumR, ← two_mul_choose_two (n / 2), ← two_mul_choose_two (n - n / 2)] at hdeg
  omega

/-- Exact arithmetic identity: for all $n \ge 1$,
$\binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2} = \lfloor (n - 1)^2 / 4 \rfloor$. -/
theorem choose_half_add_choose_compl_eq {n : ℕ} (hn : 1 ≤ n) :
    (n / 2).choose 2 + (n - n / 2).choose 2 = (n - 1) ^ 2 / 4 := by
  have h2L := two_mul_choose_two (n / 2)
  have h2R := two_mul_choose_two (n - n / 2)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have hdiv : (k + k) / 2 = k := by omega
    have hsub : k + k - k = k := by omega
    rw [hdiv] at h2L h2R ⊢
    rw [hsub] at h2R ⊢
    have hsum : k.choose 2 + k.choose 2 = k * (k - 1) := by omega
    rw [hsum]
    have hsq : (k + k - 1) ^ 2 = 4 * (k * (k - 1)) + 1 := by
      zify [hk, (by omega : 1 ≤ k + k)]
      ring
    rw [hsq]
    omega
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hdiv] at h2L h2R ⊢
    rw [hsub] at h2R ⊢
    simp only [Nat.add_sub_cancel] at h2R
    have hsum : k.choose 2 + (k + 1).choose 2 = k * k := by
      have : 2 * (k.choose 2 + (k + 1).choose 2) = k * (k - 1) + (k + 1) * k := by omega
      rcases k with _ | m
      · simp at this ⊢
      · simp only [Nat.add_sub_cancel] at this
        nlinarith
    rw [hsum]
    have hsq : (2 * k + 1 - 1) ^ 2 = 4 * (k * k) := by
      simp only [Nat.add_sub_cancel]
      ring
    rw [hsq]
    omega

theorem choose_half_add_choose_compl_le_sq_div_four (n : ℕ) :
    (n / 2).choose 2 + (n - n / 2).choose 2 ≤ n ^ 2 / 4 := by
  rcases n with _ | m
  · simp
  · rw [choose_half_add_choose_compl_eq (Nat.succ_pos m)]
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)

end BalancedBipartite

/-! ### 3. Face 1 Main Theorems: Exact Finite & Asymptotic Extremal Upper Bounds -/

section Face1Theorems

/-- Exact finite bound on `maxPackingNumber (balancedBipartiteGraph n)` for every $n \in \mathbb{N}$. -/
theorem maxPackingNumber_balancedBipartiteGraph_le_exact (n : ℕ) :
    maxPackingNumber (balancedBipartiteGraph n) ≤
      ((n / 2).choose 2 + (n - n / 2).choose 2) / 3 := by
  rw [maxPackingNumber_eq_add,
    maxTrianglePacking_eq_zero_of_cliqueFree (balancedBipartiteGraph_cliqueFree_three n), zero_add]
  refine (maxTrianglePacking_le_div_three (balancedBipartiteGraph n)ᶜ).trans ?_
  rw [compl_balancedBipartiteGraph_card_edgeFinset]

/-- Sharper finite bound for $n \ge 1$:
$\nu_{\mathrm{mono}}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) \le \lfloor (n - 1)^2 / 12 \rfloor$. -/
theorem maxPackingNumber_balancedBipartiteGraph_le_pred_sq_div_twelve {n : ℕ} (hn : 1 ≤ n) :
    maxPackingNumber (balancedBipartiteGraph n) ≤ (n - 1) ^ 2 / 12 := by
  refine (maxPackingNumber_balancedBipartiteGraph_le_exact n).trans ?_
  rw [choose_half_add_choose_compl_eq hn, Nat.div_div_eq_div_mul]

/-- Universal finite bound for all $n \in \mathbb{N}$:
$\nu_{\mathrm{mono}}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) \le \lfloor n^2 / 12 \rfloor$. -/
theorem maxPackingNumber_balancedBipartiteGraph_le_sq_div_twelve (n : ℕ) :
    maxPackingNumber (balancedBipartiteGraph n) ≤ n ^ 2 / 12 := by
  refine (maxPackingNumber_balancedBipartiteGraph_le_exact n).trans ?_
  have h := choose_half_add_choose_compl_le_sq_div_four n
  omega

/-- The Erdős–Faudree–Ordman extremal guaranteed packing number satisfies
$f(n) \le \lfloor (\binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2}) / 3 \rfloor \le
\lfloor n^2 / 12 \rfloor$ for all $n \in \mathbb{N}$. -/
theorem minMonoPackingNumber_le_exact (n : ℕ) :
    minMonoPackingNumber n ≤ ((n / 2).choose 2 + (n - n / 2).choose 2) / 3 :=
  (minMonoPackingNumber_le n (balancedBipartiteGraph n)).trans
    (maxPackingNumber_balancedBipartiteGraph_le_exact n)

theorem minMonoPackingNumber_le_sq_div_twelve (n : ℕ) :
    minMonoPackingNumber n ≤ n ^ 2 / 12 :=
  (minMonoPackingNumber_le_exact n).trans (by
    have h := choose_half_add_choose_compl_le_sq_div_four n
    omega)

/-- **Face 1 (Tight Finite Extremal Upper Bound — Erdős Problem #76)**:
For every $n \in \mathbb{N}$, there exists a 2-coloring of $E(K_n)$ (`balancedBipartiteGraph n`) in
which *every* collection `P` of pairwise edge-disjoint monochromatic triangles has cardinality at
most $\lfloor (\binom{\lfloor n/2 \rfloor}{2} + \binom{\lceil n/2 \rceil}{2}) / 3 \rfloor \le
\lfloor n^2 / 12 \rfloor$. -/
theorem erdos_76_upper_bound_exact (n : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ∀ P : Finset (Finset (Fin n)),
        IsMonochromaticEdgeDisjointTrianglePacking G P →
          P.card ≤ ((n / 2).choose 2 + (n - n / 2).choose 2) / 3 ∧ P.card ≤ n ^ 2 / 12 := by
  refine ⟨balancedBipartiteGraph n, inferInstance, fun P hP ↦ ⟨?_, ?_⟩⟩
  · exact hP.card_le.trans (maxPackingNumber_balancedBipartiteGraph_le_exact n)
  · exact hP.card_le.trans (maxPackingNumber_balancedBipartiteGraph_le_sq_div_twelve n)

lemma maxPackingNumber_balancedBipartiteGraph_real_le (n : ℕ) :
    (maxPackingNumber (balancedBipartiteGraph n) : ℝ) ≤ (1 / 12 : ℝ) * (n : ℝ) ^ 2 := by
  have hnat := maxPackingNumber_balancedBipartiteGraph_le_sq_div_twelve n
  have h12 : 12 * maxPackingNumber (balancedBipartiteGraph n) ≤ n ^ 2 := by omega
  have hcast : ((12 * maxPackingNumber (balancedBipartiteGraph n) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr h12
  push_cast at hcast
  linarith

/-- **Face 1 (Asymptotic Upper Bound — Erdős Problem #76)**:
For every $\varepsilon > 0$ and every $n \in \mathbb{N}$, there exists a 2-coloring `G` of $K_n$
such that every monochromatic edge-disjoint triangle packing `P` in `G` satisfies
$|P| \le (1 / 12 + \varepsilon) n^2$. -/
theorem erdos_76_upper_bound_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        ∀ P : Finset (Finset (Fin n)),
          IsMonochromaticEdgeDisjointTrianglePacking G P →
            (P.card : ℝ) ≤ ((1 / 12 : ℝ) + ε) * (n : ℝ) ^ 2 := by
  intro ε hε n
  refine ⟨balancedBipartiteGraph n, inferInstance, fun P hP ↦ ?_⟩
  have hcard : (P.card : ℝ) ≤ (maxPackingNumber (balancedBipartiteGraph n) : ℝ) :=
    Nat.cast_le.mpr hP.card_le
  have hbase := maxPackingNumber_balancedBipartiteGraph_real_le n
  have hnonneg : 0 ≤ ε * (n : ℝ) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  linarith

end Face1Theorems

/-! ### 4. Exact Fractional Extremal Value on $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ -/

section FractionalBipartiteEquality

/-- Fractional upper bound on `balancedBipartiteGraph n` for all $n \ge 1$:
$\operatorname{pack}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) \le \lfloor (n - 1)^2 / 4 \rfloor$. -/
theorem fpack_balancedBipartiteGraph_le {n : ℕ} (hn : 1 ≤ n) :
    fpack (balancedBipartiteGraph n) ≤ (((n - 1) ^ 2 / 4 : ℕ) : ℝ) := by
  unfold fpack
  rw [nuStar_eq_zero_of_cliqueFree (balancedBipartiteGraph_cliqueFree_three n), zero_add]
  refine (three_mul_nuStar_le_card_edgeFinset (balancedBipartiteGraph n)ᶜ).trans ?_
  rw [compl_balancedBipartiteGraph_card_edgeFinset, choose_half_add_choose_compl_eq hn]

/-- Explicit fractional triangle decomposition of $(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil})^c =
K_{\lfloor n/2 \rfloor} \sqcup K_{\lceil n/2 \rceil}$ for $n \ge 6$: assigns weight
$1 / (\lfloor n/2 \rfloor - 2)$ to every 3-subset of `leftHalf n` and
$1 / (\lceil n/2 \rceil - 2)$ to every 3-subset of `rightHalf n`. -/
noncomputable def balancedBipartiteComplDecomp (n : ℕ) : Finset (Fin n) → ℝ≥0 :=
  fun T ↦
    if T.card = 3 ∧ T ⊆ leftHalf n then
      (1 : ℝ≥0) / ((n / 2 - 2 : ℕ) : ℝ≥0)
    else if T.card = 3 ∧ T ⊆ rightHalf n then
      (1 : ℝ≥0) / ((n - n / 2 - 2 : ℕ) : ℝ≥0)
    else 0

private lemma card_subset_three_containing_pair {n : ℕ} {A : Finset (Fin n)} {u v : Fin n}
    (huv : u ≠ v) (huA : u ∈ A) (hvA : v ∈ A) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun T ↦ T.card = 3 ∧ T ⊆ A ∧ s(u, v) ∈ triangleEdges T)).card = A.card - 2 := by
  let S := (A.erase u).erase v
  have hv_er : v ∈ A.erase u := mem_erase.mpr ⟨huv.symm, hvA⟩
  have hcardS : S.card = A.card - 2 := by
    rw [card_erase_of_mem hv_er, card_erase_of_mem huA]
    omega
  rw [← hcardS]
  symm
  refine Finset.card_bij
    (fun (w : Fin n) _ ↦ ({u, v, w} : Finset (Fin n)))
    (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    (fun T hT ↦ ?_)
  · have hw_ne_v : w ≠ v := (mem_erase.mp hw).1
    have hw_er : w ∈ A.erase u := (mem_erase.mp hw).2
    have hw_ne_u : w ≠ u := (mem_erase.mp hw_er).1
    have hwA : w ∈ A := (mem_erase.mp hw_er).2
    rw [mem_filter]
    refine ⟨mem_univ _, card_eq_three.mpr ⟨u, v, w, huv, hw_ne_u.symm, hw_ne_v.symm, rfl⟩,
      ?_, ?_⟩
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [mem_triangleEdges_iff]
      exact ⟨huv, by simp, by simp⟩
  · have hw₁_ne_v : w₁ ≠ v := (mem_erase.mp hw₁).1
    have hw₁_ne_u : w₁ ≠ u := (mem_erase.mp (mem_erase.mp hw₁).2).1
    have hmem : w₁ ∈ ({u, v, w₂} : Finset (Fin n)) := by
      rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact False.elim (hw₁_ne_u rfl)
    · exact False.elim (hw₁_ne_v rfl)
    · rfl
  · rw [mem_filter] at hT
    obtain ⟨_, hT3, hTA, heT⟩ := hT
    rw [mem_triangleEdges_iff] at heT
    obtain ⟨_, huT, hvT⟩ := heT
    have hv_erT : v ∈ T.erase u := mem_erase.mpr ⟨huv.symm, hvT⟩
    have hcard1 : ((T.erase u).erase v).card = 1 := by
      rw [card_erase_of_mem hv_erT, card_erase_of_mem huT, hT3]
    obtain ⟨w, hwEq⟩ := card_eq_one.mp hcard1
    have hw_mem : w ∈ (T.erase u).erase v := by rw [hwEq]; simp
    have hw_ne_v : w ≠ v := (mem_erase.mp hw_mem).1
    have hw_ne_u : w ≠ u := (mem_erase.mp (mem_erase.mp hw_mem).2).1
    have hwT : w ∈ T := (mem_erase.mp (mem_erase.mp hw_mem).2).2
    refine ⟨w, mem_erase.mpr ⟨hw_ne_v, mem_erase.mpr ⟨hw_ne_u, hTA hwT⟩⟩, ?_⟩
    calc
      ({u, v, w} : Finset (Fin n))
        = insert u (insert v ({w} : Finset (Fin n))) := rfl
      _ = insert u (insert v ((T.erase u).erase v)) := by rw [hwEq]
      _ = insert u (T.erase u) := by rw [insert_erase hv_erT]
      _ = T := insert_erase huT

lemma edgeLoad_balancedBipartiteComplDecomp {n : ℕ} (hn : 6 ≤ n) (e : Sym2 (Fin n)) :
    edgeLoad (balancedBipartiteComplDecomp n) e =
      if e ∈ (balancedBipartiteGraph n)ᶜ.edgeFinset then 1 else 0 := by
  have ha3 : 3 ≤ n / 2 := by omega
  have hb3 : 3 ≤ n - n / 2 := by omega
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hnot : s(u, u) ∉ (balancedBipartiteGraph n)ᶜ.edgeFinset := by
        simp
      simp only [hnot, ↓reduceIte]
      unfold edgeLoad
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [mem_filter] at hT
      simp at hT
    · by_cases huL : u ∈ leftHalf n <;> by_cases hvL : v ∈ leftHalf n
      · -- Both in leftHalf n -> blue edge, load = 1
        have hadj : (balancedBipartiteGraph n)ᶜ.Adj u v := by
          simp only [leftHalf, mem_filter] at huL hvL
          refine ⟨huv, ?_⟩
          simp [balancedBipartiteGraph, huL.2, hvL.2]
        have hmem : s(u, v) ∈ (balancedBipartiteGraph n)ᶜ.edgeFinset := by
          rwa [mem_edgeFinset, mem_edgeSet]
        simp only [hmem, ↓reduceIte]
        unfold edgeLoad balancedBipartiteComplDecomp
        have hnoR : ∀ T : Finset (Fin n), s(u, v) ∈ triangleEdges T → ¬ (T ⊆ rightHalf n) := by
          intro T heT hTR
          rw [mem_triangleEdges_iff] at heT
          exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n) huL (hTR heT.2.1)
        have hcongr :
            ∑ T : Finset (Fin n) with s(u, v) ∈ triangleEdges T,
              (if T.card = 3 ∧ T ⊆ leftHalf n then (1 : ℝ≥0) / ((n / 2 - 2 : ℕ) : ℝ≥0)
               else if T.card = 3 ∧ T ⊆ rightHalf n then (1 : ℝ≥0) / ((n - n / 2 - 2 : ℕ) : ℝ≥0)
               else 0) =
            ∑ _T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun T ↦ T.card = 3 ∧ T ⊆ leftHalf n ∧ s(u, v) ∈ triangleEdges T),
              (1 : ℝ≥0) / ((n / 2 - 2 : ℕ) : ℝ≥0) := by
          calc
            _ = ∑ T : Finset (Fin n) with s(u, v) ∈ triangleEdges T,
                  (if T.card = 3 ∧ T ⊆ leftHalf n then (1 : ℝ≥0) / ((n / 2 - 2 : ℕ) : ℝ≥0)
                   else 0) := by
                refine Finset.sum_congr rfl fun T hT ↦ ?_
                rw [mem_filter] at hT
                have hnR := hnoR T hT.2
                by_cases hL : T.card = 3 ∧ T ⊆ leftHalf n
                · simp [hL]
                · simp [hL, hnR]
            _ = _ := by
                rw [← Finset.sum_filter]
                congr 1
                ext T
                simp only [mem_filter, mem_univ, true_and]
                tauto
        rw [hcongr, Finset.sum_const, nsmul_eq_mul,
          card_subset_three_containing_pair huv huL hvL, card_leftHalf]
        have hpos : (0 : ℝ≥0) < ((n / 2 - 2 : ℕ) : ℝ≥0) := by
          exact_mod_cast (show 0 < n / 2 - 2 by omega)
        exact mul_one_div_cancel hpos.ne'
      · -- u ∈ leftHalf, v ∈ rightHalf -> cross edge (red, not blue), load = 0
        have hv_nlt : ¬ (v.val < n / 2) := by
          simpa [leftHalf] using hvL
        have hu_lt : u.val < n / 2 := (mem_filter.mp huL).2
        have hnot : s(u, v) ∉ (balancedBipartiteGraph n)ᶜ.edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet, compl_adj, not_and]
          intro _
          simp [balancedBipartiteGraph, hu_lt, hv_nlt]
        simp only [hnot, ↓reduceIte]
        unfold edgeLoad balancedBipartiteComplDecomp
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [mem_filter, mem_triangleEdges_iff] at hT
        have hnL : ¬ (T ⊆ leftHalf n) := fun h ↦ hvL (h hT.2.2.2)
        have hnR : ¬ (T ⊆ rightHalf n) := fun h ↦
          Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n) huL (h hT.2.2.1)
        simp [hnL, hnR]
      · -- u ∈ rightHalf, v ∈ leftHalf -> cross edge (red, not blue), load = 0
        have hu_nlt : ¬ (u.val < n / 2) := by
          simpa [leftHalf] using huL
        have hv_lt : v.val < n / 2 := (mem_filter.mp hvL).2
        have hnot : s(u, v) ∉ (balancedBipartiteGraph n)ᶜ.edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet, compl_adj, not_and]
          intro _
          simp [balancedBipartiteGraph, hu_nlt, hv_lt]
        simp only [hnot, ↓reduceIte]
        unfold edgeLoad balancedBipartiteComplDecomp
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [mem_filter, mem_triangleEdges_iff] at hT
        have hnL : ¬ (T ⊆ leftHalf n) := fun h ↦ huL (h hT.2.2.1)
        have hnR : ¬ (T ⊆ rightHalf n) := fun h ↦
          Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n) hvL (h hT.2.2.2)
        simp [hnL, hnR]
      · -- Both in rightHalf n -> blue edge, load = 1
        have huR : u ∈ rightHalf n := by
          simp only [leftHalf, rightHalf, mem_filter, mem_univ, true_and] at huL ⊢
          exact huL
        have hvR : v ∈ rightHalf n := by
          simp only [leftHalf, rightHalf, mem_filter, mem_univ, true_and] at hvL ⊢
          exact hvL
        have hadj : (balancedBipartiteGraph n)ᶜ.Adj u v := by
          simp only [rightHalf, mem_filter] at huR hvR
          refine ⟨huv, ?_⟩
          simp [balancedBipartiteGraph, huR.2, hvR.2]
        have hmem : s(u, v) ∈ (balancedBipartiteGraph n)ᶜ.edgeFinset := by
          rwa [mem_edgeFinset, mem_edgeSet]
        simp only [hmem, ↓reduceIte]
        unfold edgeLoad balancedBipartiteComplDecomp
        have hnoL : ∀ T : Finset (Fin n), s(u, v) ∈ triangleEdges T → ¬ (T ⊆ leftHalf n) := by
          intro T heT hTL
          rw [mem_triangleEdges_iff] at heT
          exact huL (hTL heT.2.1)
        have hcongr :
            ∑ T : Finset (Fin n) with s(u, v) ∈ triangleEdges T,
              (if T.card = 3 ∧ T ⊆ leftHalf n then (1 : ℝ≥0) / ((n / 2 - 2 : ℕ) : ℝ≥0)
               else if T.card = 3 ∧ T ⊆ rightHalf n then (1 : ℝ≥0) / ((n - n / 2 - 2 : ℕ) : ℝ≥0)
               else 0) =
            ∑ _T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
              (fun T ↦ T.card = 3 ∧ T ⊆ rightHalf n ∧ s(u, v) ∈ triangleEdges T),
              (1 : ℝ≥0) / ((n - n / 2 - 2 : ℕ) : ℝ≥0) := by
          calc
            _ = ∑ T : Finset (Fin n) with s(u, v) ∈ triangleEdges T,
                  (if T.card = 3 ∧ T ⊆ rightHalf n then (1 : ℝ≥0) / ((n - n / 2 - 2 : ℕ) : ℝ≥0)
                   else 0) := by
                refine Finset.sum_congr rfl fun T hT ↦ ?_
                rw [mem_filter] at hT
                have hnL := hnoL T hT.2
                simp [hnL]
            _ = _ := by
                rw [← Finset.sum_filter]
                congr 1
                ext T
                simp only [mem_filter, mem_univ, true_and]
                tauto
        rw [hcongr, Finset.sum_const, nsmul_eq_mul,
          card_subset_three_containing_pair huv huR hvR, card_rightHalf]
        have hpos : (0 : ℝ≥0) < ((n - n / 2 - 2 : ℕ) : ℝ≥0) := by
          exact_mod_cast (show 0 < n - n / 2 - 2 by omega)
        exact mul_one_div_cancel hpos.ne'

lemma isFractionalTrianglePacking_balancedBipartiteComplDecomp {n : ℕ} (hn : 6 ≤ n) :
    IsFractionalTrianglePacking (balancedBipartiteGraph n)ᶜ
      (balancedBipartiteComplDecomp n) := by
  refine ⟨?_, ?_⟩
  · intro T hne
    unfold balancedBipartiteComplDecomp at hne
    by_cases hL : T.card = 3 ∧ T ⊆ leftHalf n
    · refine ⟨?_, hL.1⟩
      intro x hx y hy hxy
      have hxL := (mem_filter.mp (hL.2 hx)).2
      have hyL := (mem_filter.mp (hL.2 hy)).2
      exact ⟨hxy, by simp [balancedBipartiteGraph, hxL, hyL]⟩
    · simp only [hL, ↓reduceIte] at hne
      by_cases hR : T.card = 3 ∧ T ⊆ rightHalf n
      · refine ⟨?_, hR.1⟩
        intro x hx y hy hxy
        have hxR := (mem_filter.mp (hR.2 hx)).2
        have hyR := (mem_filter.mp (hR.2 hy)).2
        exact ⟨hxy, by simp [balancedBipartiteGraph, hxR, hyR]⟩
      · simp [hR] at hne
  · intro e
    rw [edgeLoad_balancedBipartiteComplDecomp hn]
    split_ifs <;> simp

/-- **Exact Fractional Packing Value on $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$**
(the `"if"` direction of Gruslys–Letzter Theorem 2.4):
For every $n \ge 6$,
$$\operatorname{pack}(K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}) =
  \left\lfloor \frac{(n - 1)^2}{4} \right\rfloor.$$ -/
theorem fpack_balancedBipartiteGraph_eq {n : ℕ} (hn : 6 ≤ n) :
    fpack (balancedBipartiteGraph n) = (((n - 1) ^ 2 / 4 : ℕ) : ℝ) := by
  apply le_antisymm (fpack_balancedBipartiteGraph_le (by omega))
  have hpack := isFractionalTrianglePacking_balancedBipartiteComplDecomp hn
  have h3w : 3 * fractionalWeight (balancedBipartiteComplDecomp n) =
      (((n - 1) ^ 2 / 4 : ℕ) : ℝ) := by
    rw [← hpack.fractionalEdgeSize_eq]
    unfold fractionalEdgeSize
    have hite : ∀ e : Sym2 (Fin n),
        (edgeLoad (balancedBipartiteComplDecomp n) e : ℝ) =
          if e ∈ (balancedBipartiteGraph n)ᶜ.edgeFinset then (1 : ℝ) else 0 := by
      intro e
      rw [edgeLoad_balancedBipartiteComplDecomp hn]
      split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one, compl_balancedBipartiteGraph_card_edgeFinset,
      choose_half_add_choose_compl_eq (by omega)]
  unfold fpack
  have hle := hpack.fractionalWeight_le_nuStar
  have h0 := nuStar_nonneg (balancedBipartiteGraph n)
  linarith

end FractionalBipartiteEquality

end Erdos76
