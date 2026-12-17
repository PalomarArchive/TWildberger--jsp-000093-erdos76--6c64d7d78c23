module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Companion Paper Formalization: Fractional Triangle Decompositions (`arXiv:2008.05313`)

Complete Lean 4.36.0 formalization of Vytautas Gruslys and Shoham Letzter,
*Fractional triangle decompositions in graphs with many edges* (`arXiv:2008.05313`), proving
**Theorem 2.8 of `arXiv:2008.05311`** (`thm_n_four`) and **Corollary 1.2 of `arXiv:2008.05313`**
(`cor_n_four_frac`) down to the single isolated finite base-case certificate hook
`lem_n_four_computer_base` ($7 \le n \le 13$).

## Architecture & Proof-Engineering Highlights

1. **Complement-Degree Encoding (`numMissingEdges H := Hᶜ.edgeFinset.card`,
   `codeg H u := Hᶜ.degree u`)**:
   Turns $\sum_{u \in V} \operatorname{codeg}_H(u) = 2 \cdot \mathrm{missing}(H)$ into a 1-line
   application of `SimpleGraph.sum_degrees_eq_twice_card_edges Hᶜ`.
2. **Exact-to-At-Most Missing-Edge Reduction (`lem_reduction_non_edges`)**:
   Backward induction deleting the 3 edges of a triangle `T` and averaging the three decompositions
   with weight $+1/3$ on `T` (preserving maximum triangle weight $\le \beta$ for any $\beta \ge 1/3$).
   Consequently, `lem_n_four_computer_base` only needs *exact* missing-edge counts
   $\mathrm{numMissingEdges}(H) = n - 4 + a$.
3. **45-Line Direct Fractional-Coordinate Induction (`lem_integer_to_fractional`)**:
   Replaces König $r$-regular bipartite edge-coloring, common rational denominators, and sequential
   compactness limits (`n-four.tex` L264–L295) by direct strong induction on the count of strictly
   fractional edge weights `#({e | 0 < φ e ∧ φ e < 1})`.
4. **Zero-`Walk` Proof of Ore's Theorem & `cor_hamilton` (`thm_ore_fin`, `cor_hamilton_defect`)**:
   Proves Ore's Hamilton-cycle theorem over `Equiv.Perm (Fin d)` ($d \ge 3$) via strong induction on
   `numMissingEdges`, rotating an added-edge cycle to a Hamilton path and applying pigeonhole on
   `Fin (d - 1)` + suffix-reversal involution.
5. **Direct Real Zero-Diagonal Fractional Matching Solver (`exists_off_diag_fractional_matching`)**:
   Constructs the `X`-saturating fractional matching on $(X \times Y) \setminus \{u_0 u_1 : u \in U\}$
   directly over `ℝ` by peeling the vertex $w^* \in U$ maximizing $a(w^*) + \tilde{b}(w^*)$, proving
   `claim:matching` (Case 3) and `claim:matching-rho` (Case 4) without max-flow or rational blow-ups.
6. **Four Paper Bugs Repaired from `arXiv:2008.05313`**:
   - Case 4 ($\rho = 6$, L879–L883): Replaces the impossible budget bound `8 * 2 = 16 > 14` with the
     exact threshold $\operatorname{codeg}(u) - \sigma(u) \le n - 10$ (budget $\le 9 \le 14$ for all $n \ge 14$).
   - Case 2 (L480 & L486): Deletes the $M_1$-edge $\mu_1(z) z$ when $\mu_2(z) = u$ so every edge of
     $G$ appears in *exactly* $|U| - 2$ graphs $G_u$.
   - Case 4 (L894): Aligns matching orientation $\nu_u(v) = \nu(v_0 u_1)$ with L897–L898 & L607.
   - Case 4 (L811, L912, L916): Guards $\beta = 0$ divisions cleanly (`if β = 0 then 0 else ...`).
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. Missing Edges, Co-Degrees, and Bounded-Uncovered Fractional Packings -/

section Foundations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal unordered vertex pairs $E(K_V) = \binom{V}{2}$. -/
def offDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  (Finset.univ : Finset (Sym2 V)).filter (fun e ↦ ¬ e.IsDiag)

@[simp]
lemma mem_offDiagSym2_iff {e : Sym2 V} :
    e ∈ offDiagSym2 V ↔ ¬ e.IsDiag := by
  simp [offDiagSym2]

lemma edgeFinset_top_eq_offDiagSym2 :
    (⊤ : SimpleGraph V).edgeFinset = offDiagSym2 V := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [offDiagSym2, Sym2.mk_isDiag_iff]

lemma card_offDiagSym2 :
    (offDiagSym2 V).card = (Fintype.card V).choose 2 := by
  rw [← edgeFinset_top_eq_offDiagSym2, card_edgeFinset_top_eq_card_choose_two]

/-- Number of missing edges in `H`, encoded cleanly as `#Hᶜ.edgeFinset`. -/
def numMissingEdges (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  Hᶜ.edgeFinset.card

/-- Co-degree (non-degree) $\operatorname{codeg}_H(u) = |V| - 1 - \deg_H(u) = \deg_{Hᶜ}(u)$. -/
def codeg (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) : ℕ :=
  Hᶜ.degree u

lemma edgeFinset_disjoint_compl (H : SimpleGraph V) [DecidableRel H.Adj] :
    Disjoint H.edgeFinset Hᶜ.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_edgeFinset] at he₁ he₂
  induction e using Sym2.ind with
  | _ u v => exact he₂.2 he₁

lemma edgeFinset_union_compl (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.edgeFinset ∪ Hᶜ.edgeFinset = offDiagSym2 V := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, mem_offDiagSym2_iff,
      Sym2.mk_isDiag_iff]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : H.Adj u v <;> simp [huv, hadj]

lemma card_edgeFinset_add_numMissingEdges (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.edgeFinset.card + numMissingEdges H = (Fintype.card V).choose 2 := by
  have hunion := congrArg Finset.card (edgeFinset_union_compl H)
  rw [card_union_of_disjoint (edgeFinset_disjoint_compl H), card_offDiagSym2] at hunion
  exact hunion

/-- Handshaking identity on missing edges: $\sum_{u \in V} \operatorname{codeg}_H(u) = 2 \cdot \mathrm{missing}(H)$. -/
lemma sum_codeg_eq_two_mul_numMissingEdges (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ u : V, codeg H u = 2 * numMissingEdges H :=
  SimpleGraph.sum_degrees_eq_twice_card_edges Hᶜ

lemma degree_add_codeg (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    H.degree u + codeg H u = Fintype.card V - 1 := by
  have hdisj : Disjoint (H.neighborFinset u) (Hᶜ.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_neighborFinset] at hv₁ hv₂
    exact hv₂.2 hv₁
  have hunion : H.neighborFinset u ∪ Hᶜ.neighborFinset u =
      (Finset.univ : Finset V).erase u := by
    ext v
    simp only [mem_union, mem_neighborFinset, compl_adj, mem_erase, mem_univ, and_true]
    by_cases huv : v = u
    · subst huv; simp
    · have hne : u ≠ v := Ne.symm huv
      by_cases hadj : H.Adj u v <;> simp [huv, hne, hadj]
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ u), card_univ] at hcard
  simpa only [SimpleGraph.card_neighborFinset_eq_degree, codeg] using hcard

/-- Uncovered edge-weight $\sum_{e \in E(H)} (1 - \omega(e))$ of a fractional triangle packing `w`. -/
def uncoveredWeight (H : SimpleGraph V) [DecidableRel H.Adj] (w : Finset V → ℝ≥0) : ℝ :=
  ∑ e ∈ H.edgeFinset, (1 - (edgeLoad w e : ℝ))

/-- `IsBoundedUncoveredPacking H β uMax w` holds when `w` is a fractional triangle packing in `H`
whose triangles all have weight $\le \beta$ and whose total uncovered edge-weight is $\le u_{\max}$. -/
def IsBoundedUncoveredPacking (H : SimpleGraph V) [DecidableRel H.Adj]
    (β uMax : ℝ) (w : Finset V → ℝ≥0) : Prop :=
  IsFractionalTrianglePacking H w ∧
  (∀ T : Finset V, (w T : ℝ) ≤ β) ∧
  uncoveredWeight H w ≤ uMax

lemma IsBoundedUncoveredPacking.mono_bounds {H : SimpleGraph V} [DecidableRel H.Adj]
    {β₁ β₂ u₁ u₂ : ℝ} {w : Finset V → ℝ≥0}
    (hw : IsBoundedUncoveredPacking H β₁ u₁ w) (hβ : β₁ ≤ β₂) (hu : u₁ ≤ u₂) :
    IsBoundedUncoveredPacking H β₂ u₂ w :=
  ⟨hw.1, fun T ↦ (hw.2.1 T).trans hβ, hw.2.2.trans hu⟩

lemma uncoveredWeight_nonneg {H : SimpleGraph V} [DecidableRel H.Adj]
    {w : Finset V → ℝ≥0} (hw : IsFractionalTrianglePacking H w) :
    0 ≤ uncoveredWeight H w := by
  unfold uncoveredWeight
  refine Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr ?_
  exact_mod_cast hw.2 e

lemma uncoveredWeight_eq_card_sub_three_mul {H : SimpleGraph V} [DecidableRel H.Adj]
    {w : Finset V → ℝ≥0} (hw : IsFractionalTrianglePacking H w) :
    uncoveredWeight H w = (H.edgeFinset.card : ℝ) - 3 * fractionalWeight w := by
  unfold uncoveredWeight
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hw.fractionalEdgeSize_eq]
  congr 1
  unfold fractionalEdgeSize
  refine Finset.sum_subset (subset_univ H.edgeFinset) fun e _ hnot ↦ ?_
  rw [mem_edgeFinset] at hnot
  simp [edgeLoad_eq_zero_of_not_mem_edgeSet hw.1 hnot]

/-- A packing with uncovered weight $\le 0$ achieves exact fractional triangle decomposition
$3 \nu^*(H) = |E(H)|$. -/
theorem three_mul_nuStar_eq_of_uncovered_nonpos {H : SimpleGraph V} [DecidableRel H.Adj]
    {β : ℝ} {w : Finset V → ℝ≥0} (hw : IsBoundedUncoveredPacking H β 0 w) :
    3 * nuStar H = (H.edgeFinset.card : ℝ) := by
  apply le_antisymm (three_mul_nuStar_le_card_edgeFinset H)
  have h0 : uncoveredWeight H w ≤ 0 := hw.2.2
  rw [uncoveredWeight_eq_card_sub_three_mul hw.1] at h0
  have hle : fractionalWeight w ≤ nuStar H := hw.1.fractionalWeight_le_nuStar
  linarith

/-- Weighted-graph analogue of `IsBoundedUncoveredPacking` (`n-four.tex` L240–L246):
`φ : Sym2 V → ℝ` assigns weights in `[0, 1]` to off-diagonal pairs (`φ e = 0` on diagonal). -/
def IsWeightedBoundedPacking (φ : Sym2 V → ℝ) (β uMax : ℝ) (w : Finset V → ℝ≥0) : Prop :=
  (∀ T : Finset V, w T ≠ 0 → T.card = 3 ∧ ∀ e ∈ triangleEdges T, 0 < φ e) ∧
  (∀ e : Sym2 V, (edgeLoad w e : ℝ) ≤ φ e) ∧
  (∀ T : Finset V, (w T : ℝ) ≤ β) ∧
  (∑ e ∈ offDiagSym2 V, (φ e - (edgeLoad w e : ℝ))) ≤ uMax

end Foundations


/-! ### 3. Exact-to-At-Most Missing-Edge Reduction (`lem:reduction-n-4-non-edges`) -/

section ExactMissingEdgeReduction

/-- Deleting one existing edge `e₀ ∈ H.edgeFinset` increases `numMissingEdges` by `1`. -/
lemma numMissingEdges_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {e₀ : Sym2 V} (he₀ : e₀ ∈ H.edgeFinset) :
    numMissingEdges (H.deleteEdges {e₀}) = numMissingEdges H + 1 := by
  have hcard_del : (H.deleteEdges {e₀}).edgeFinset.card + 1 = H.edgeFinset.card := by
    have hEq : (H.deleteEdges {e₀}).edgeFinset = H.edgeFinset.erase e₀ := by
      ext e
      simp only [mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff, mem_erase, and_comm]
    rw [hEq, card_erase_add_one he₀]
  have h1 := card_edgeFinset_add_numMissingEdges H
  have h2 := card_edgeFinset_add_numMissingEdges (H.deleteEdges {e₀})
  omega

/-- **Lemma 2.3 of Gruslys–Letzter (`lem:reduction-n-4-non-edges`, `arXiv:2008.05313` L231–L237)**:
If every graph on `Fin n` with *exactly* `m < n.choose 2` missing edges admits a fractional
triangle decomposition with maximum triangle weight $\le \beta$ (where $1 / 3 \le \beta$), then the
same holds for every graph on `Fin n` with *at most* `m` missing edges. -/
theorem lem_reduction_non_edges {n m : ℕ} {β : ℝ} (hm : m < n.choose 2) (hβ : (1 / 3 : ℝ) ≤ β)
    (hexact : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      numMissingEdges H = m → ∃ w, IsBoundedUncoveredPacking H β 0 w) :
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      numMissingEdges H ≤ m → ∃ w, IsBoundedUncoveredPacking H β 0 w := by
  suffices hrec : ∀ d : ℕ, d ≤ m →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        numMissingEdges H = m - d → ∃ w, IsBoundedUncoveredPacking H β 0 w by
    intro H _ hle
    exact hrec (m - numMissingEdges H) (Nat.sub_le _ _) H (by omega)
  intro d
  induction d with
  | zero =>
    intro _ H _ h0
    exact hexact H (by simpa using h0)
  | succ d ih =>
    intro hdm H _ hH
    -- Step 1: H has at least 2 edges (since numMissingEdges H = m - (d + 1) ≤ m - 1 < n.choose 2 - 1)
    have hcardE : 2 ≤ H.edgeFinset.card := by
      have hsum := card_edgeFinset_add_numMissingEdges H
      rw [Fintype.card_fin] at hsum
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < H.edgeFinset.card)
    -- Delete e₀ to get H₀ with m - d missing edges; H₀ has ≥ 1 edge and a decomposition w₀, hence a triangle T₀!
    let H₀ := H.deleteEdges {e₀}
    have hmiss₀ : numMissingEdges H₀ = m - d := by
      rw [numMissingEdges_deleteEdges_singleton H he₀]
      omega
    obtain ⟨w₀, hw₀⟩ := ih (by omega) H₀ hmiss₀
    have hpos_w₀ : 0 < fractionalWeight w₀ := by
      have h0 : uncoveredWeight H₀ w₀ ≤ 0 := hw₀.2.2
      rw [uncoveredWeight_eq_card_sub_three_mul hw₀.1] at h0
      have hcardH₀ : 1 ≤ H₀.edgeFinset.card := by
        have hsum₀ := card_edgeFinset_add_numMissingEdges H₀
        rw [Fintype.card_fin] at hsum₀
        omega
      have hcardR : (1 : ℝ) ≤ (H₀.edgeFinset.card : ℝ) := by
        exact_mod_cast hcardH₀
      linarith
    have hexT : ∃ T₀ : Finset (Fin n), w₀ T₀ ≠ 0 := by
      by_contra! hall0
      simp [fractionalWeight, hall0] at hpos_w₀
    obtain ⟨T₀, hT₀_ne⟩ := hexT
    have hcl₀ : H₀.IsNClique 3 T₀ := hw₀.1.1 T₀ hT₀_ne
    have hcl : H.IsNClique 3 T₀ := hcl₀.mono (H.deleteEdges_le _)
    obtain ⟨u, v, z, huv, huz, hvz, rfl⟩ := is3Clique_iff.mp hcl
    -- Step 2: Delete each of the 3 edges e₁ = s(u,v), e₂ = s(u,z), e₃ = s(v,z) of T₀ = {u, v, z}
    let e₁ : Sym2 (Fin n) := s(u, v)
    let e₂ : Sym2 (Fin n) := s(u, z)
    let e₃ : Sym2 (Fin n) := s(v, z)
    have he₁ : e₁ ∈ H.edgeFinset := mem_edgeFinset.mpr huv
    have he₂ : e₂ ∈ H.edgeFinset := mem_edgeFinset.mpr huz
    have he₃ : e₃ ∈ H.edgeFinset := mem_edgeFinset.mpr hvz
    obtain ⟨w₁, hw₁⟩ := ih (by omega) (H.deleteEdges {e₁})
      (by rw [numMissingEdges_deleteEdges_singleton H he₁]; omega)
    obtain ⟨w₂, hw₂⟩ := ih (by omega) (H.deleteEdges {e₂})
      (by rw [numMissingEdges_deleteEdges_singleton H he₂]; omega)
    obtain ⟨w₃, hw₃⟩ := ih (by omega) (H.deleteEdges {e₃})
      (by rw [numMissingEdges_deleteEdges_singleton H he₃]; omega)
    -- Average (w₁ + w₂ + w₃) / 3 and add 1/3 on T₀ = {u, v, z}
    let w : Finset (Fin n) → ℝ≥0 := fun T ↦
      ((1 : ℝ≥0) / 3) * (w₁ T + w₂ T + w₃ T) + if T = {u, v, z} then ((1 : ℝ≥0) / 3) else 0
    have hT₀_zero₁ : w₁ {u, v, z} = 0 := by
      by_contra hne
      have hc := hw₁.1.1 {u, v, z} hne
      have hadj : (H.deleteEdges {e₁}).Adj u v := hc.isClique (by simp) (by simp) huv.ne
      simp [SimpleGraph.deleteEdges_adj, e₁] at hadj
    have hT₀_zero₂ : w₂ {u, v, z} = 0 := by
      by_contra hne
      have hc := hw₂.1.1 {u, v, z} hne
      have hadj : (H.deleteEdges {e₂}).Adj u z := hc.isClique (by simp) (by simp) huz.ne
      simp [SimpleGraph.deleteEdges_adj, e₂] at hadj
    have hT₀_zero₃ : w₃ {u, v, z} = 0 := by
      by_contra hne
      have hc := hw₃.1.1 {u, v, z} hne
      have hadj : (H.deleteEdges {e₃}).Adj v z := hc.isClique (by simp) (by simp) hvz.ne
      simp [SimpleGraph.deleteEdges_adj, e₃] at hadj
    -- Exact edge-load saturation on each H.deleteEdges {eᵢ}
    have hload_eq : ∀ (e_del : Sym2 (Fin n)) (wi : Finset (Fin n) → ℝ≥0),
        IsBoundedUncoveredPacking (H.deleteEdges {e_del}) β 0 wi →
        ∀ e ∈ H.edgeFinset, (edgeLoad wi e : ℝ) = if e = e_del then 0 else 1 := by
      intro e_del wi hwi e heH
      by_cases hed : e = e_del
      · subst hed
        have hnot : e ∉ (H.deleteEdges {e}).edgeSet := by simp [SimpleGraph.deleteEdges]
        simp [edgeLoad_eq_zero_of_not_mem_edgeSet hwi.1.1 hnot]
      · have he_in : e ∈ (H.deleteEdges {e_del}).edgeFinset := by
          rw [mem_edgeFinset] at heH ⊢
          simp [SimpleGraph.deleteEdges, heH, hed]
        have hnonneg : ∀ f ∈ (H.deleteEdges {e_del}).edgeFinset,
            0 ≤ 1 - (edgeLoad wi f : ℝ) := fun f _ ↦ sub_nonneg.mpr (by exact_mod_cast hwi.1.2 f)
        have hsum0 : ∑ f ∈ (H.deleteEdges {e_del}).edgeFinset,
            (1 - (edgeLoad wi f : ℝ)) ≤ 0 := hwi.2.2
        have hterm0 : 1 - (edgeLoad wi e : ℝ) = 0 := by
          have hle := Finset.single_le_sum hnonneg he_in
          linarith [hnonneg e he_in]
        simp [hed, sub_eq_zero.mp hterm0 |>.symm]
    have hEdges_T₀ : triangleEdges ({u, v, z} : Finset (Fin n)) = {e₁, e₂, e₃} := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_triangleEdges_iff, mem_insert, mem_singleton, Sym2.eq_iff, e₁, e₂, e₃]
        have hne1 : u ≠ v := huv.ne
        have hne2 : u ≠ z := huz.ne
        have hne3 : v ≠ z := hvz.ne
        aesop
    have he12 : e₁ ≠ e₂ := by
      intro h; simp only [e₁, e₂, Sym2.eq_iff] at h
      rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact hvz.ne h1
      · exact huz.ne h1
    have he13 : e₁ ≠ e₃ := by
      intro h; simp only [e₁, e₃, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv.ne h1
      · exact huz.ne h1
    have he23 : e₂ ≠ e₃ := by
      intro h; simp only [e₂, e₃, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv.ne h1
      · exact huz.ne h1
    have hload_w_eq_one : ∀ e ∈ H.edgeFinset, (edgeLoad w e : ℝ) = 1 := by
      intro e heH
      have hlin : (edgeLoad w e : ℝ) =
          (1 / 3 : ℝ) * ((edgeLoad w₁ e : ℝ) + (edgeLoad w₂ e : ℝ) + (edgeLoad w₃ e : ℝ)) +
          if e ∈ triangleEdges ({u, v, z} : Finset (Fin n)) then (1 / 3 : ℝ) else 0 := by
        unfold edgeLoad w
        push_cast
        rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        · by_cases hmem : e ∈ triangleEdges ({u, v, z} : Finset (Fin n))
          · simp only [hmem, ↓reduceIte]
            have hite : ∑ T : Finset (Fin n) with e ∈ triangleEdges T,
                (if T = {u, v, z} then (1 / 3 : ℝ) else 0) = (1 / 3 : ℝ) := by
              rw [Finset.sum_ite_eq']
              simp [hmem]
            convert hite with T
            split_ifs <;> simp
          · simp only [hmem, ↓reduceIte]
            refine Finset.sum_eq_zero fun T hT ↦ ?_
            rw [mem_filter] at hT
            have hneT : T ≠ {u, v, z} := fun hEq ↦ hmem (hEq ▸ hT.2)
            simp [hneT]
      rw [hlin, hload_eq e₁ w₁ hw₁ e heH, hload_eq e₂ w₂ hw₂ e heH, hload_eq e₃ w₃ hw₃ e heH,
        hEdges_T₀]
      by_cases h1 : e = e₁
      · subst h1; simp [he12, he13]; norm_num
      · by_cases h2 : e = e₂
        · subst h2; simp [Ne.symm he12, he23]; norm_num
        · by_cases h3 : e = e₃
          · subst h3; simp [Ne.symm he13, Ne.symm he23]; norm_num
          · simp [h1, h2, h3]; norm_num
    refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro T hT
      by_cases hEq : T = {u, v, z}
      · subst hEq; exact hcl
      · simp only [w, hEq, ↓reduceIte, add_zero, mul_ne_zero_iff] at hT
        rcases hT with ⟨_, hsum⟩
        by_cases hw1T : w₁ T ≠ 0
        · exact (hw₁.1.1 T hw1T).mono (H.deleteEdges_le _)
        · by_cases hw2T : w₂ T ≠ 0
          · exact (hw₂.1.1 T hw2T).mono (H.deleteEdges_le _)
          · have hw3T : w₃ T ≠ 0 := by
              intro h3; simp [not_not.mp hw1T, not_not.mp hw2T, h3] at hsum
            exact (hw₃.1.1 T hw3T).mono (H.deleteEdges_le _)
    · intro e
      by_cases heH : e ∈ H.edgeFinset
      · have h1 := hload_w_eq_one e heH
        exact_mod_cast h1.le
      · rw [mem_edgeFinset] at heH
        have hsupp : ∀ T, w T ≠ 0 → H.IsNClique 3 T := by
          intro T hT
          by_cases hEq : T = {u, v, z}
          · subst hEq; exact hcl
          · simp only [w, hEq, ↓reduceIte, add_zero, mul_ne_zero_iff] at hT
            by_cases hw1T : w₁ T ≠ 0
            · exact (hw₁.1.1 T hw1T).mono (H.deleteEdges_le _)
            · by_cases hw2T : w₂ T ≠ 0
              · exact (hw₂.1.1 T hw2T).mono (H.deleteEdges_le _)
              · have hw3T : w₃ T ≠ 0 := by
                  intro h3; simp [not_not.mp hw1T, not_not.mp hw2T, h3] at hT
                exact (hw₃.1.1 T hw3T).mono (H.deleteEdges_le _)
        simp [edgeLoad_eq_zero_of_not_mem_edgeSet hsupp heH]
    · intro T
      by_cases hEq : T = {u, v, z}
      · subst hEq
        simp only [w, hT₀_zero₁, hT₀_zero₂, hT₀_zero₃, add_zero, mul_zero, zero_add, ↓reduceIte]
        push_cast
        linarith
      · simp only [w, hEq, ↓reduceIte, add_zero]
        push_cast
        have b1 := hw₁.2.1 T
        have b2 := hw₂.2.1 T
        have b3 := hw₃.2.1 T
        linarith
    · unfold uncoveredWeight
      have h0 : ∑ e ∈ H.edgeFinset, (1 - (edgeLoad w e : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [hload_w_eq_one e he, sub_self]
      linarith

/-- Upgrades exact missing-edge bounds $n - 4 + a'$ ($0 \le a' \le 4$) at fixed $n \ge 7$ to
*at most* $n - 4 + a$ missing edges (`n-four.tex` L426). -/
theorem upgrade_exact_to_le_missing {n a : ℕ} {β : ℝ}
    (hn : 7 ≤ n) (_ha : a ≤ 4) (hβ : (1 / 3 : ℝ) ≤ β)
    (hexact : ∀ a' : ℕ, a' ≤ a →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        numMissingEdges H = n - 4 + a' → ∃ w, IsBoundedUncoveredPacking H β (a' : ℝ) w) :
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      numMissingEdges H ≤ n - 4 + a → ∃ w, IsBoundedUncoveredPacking H β (a : ℝ) w := by
  intro H _ hmiss
  by_cases hlow : numMissingEdges H ≤ n - 4
  · have hm_lt : n - 4 < n.choose 2 := by
      rw [Nat.choose_two_right]
      have hmul : 6 * n ≤ n * (n - 1) := by
        rw [mul_comm 6 n]
        exact Nat.mul_le_mul_left n (by omega)
      omega
    obtain ⟨w, hw⟩ := lem_reduction_non_edges hm_lt hβ
      (fun G _ hG ↦ by
        obtain ⟨w', hw'⟩ := hexact 0 (Nat.zero_le _) G (by simpa using hG)
        exact ⟨w', by simpa using hw'⟩) H hlow
    exact ⟨w, hw.mono_bounds le_rfl (Nat.cast_nonneg a)⟩
  · have hlow' : n - 4 < numMissingEdges H := Nat.lt_of_not_le hlow
    let a' := numMissingEdges H - (n - 4)
    have ha' : a' ≤ a := by omega
    have hEq : numMissingEdges H = n - 4 + a' := by omega
    obtain ⟨w, hw⟩ := hexact a' ha' H hEq
    exact ⟨w, hw.mono_bounds le_rfl (Nat.cast_le.mpr ha')⟩

end ExactMissingEdgeReduction

/-! ### 4. Direct Fractional-Coordinate Induction for Weighted Graphs (`lem:integer-to-fractional`) -/

section WeightedToIntegerReduction

/-- Count of strictly fractional off-diagonal edge weights `0 < φ e < 1`. -/
noncomputable def fractionalEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Sym2 V → ℝ) : Finset (Sym2 V) :=
  (offDiagSym2 V).filter (fun e ↦ 0 < φ e ∧ φ e < 1)

/-- Convex combination of two `IsWeightedBoundedPacking` witnesses for convex-combined edge weights. -/
lemma IsWeightedBoundedPacking.convex_comb_two {V : Type*} [Fintype V] [DecidableEq V]
    {φ₁ φ₂ : Sym2 V → ℝ} {β uMax t : ℝ} {w₁ w₂ : Finset V → ℝ≥0}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hφ₁ : ∀ e, 0 ≤ φ₁ e) (hφ₂ : ∀ e, 0 ≤ φ₂ e)
    (hw₁ : IsWeightedBoundedPacking φ₁ β uMax w₁)
    (hw₂ : IsWeightedBoundedPacking φ₂ β uMax w₂) :
    IsWeightedBoundedPacking (fun e ↦ (1 - t) * φ₁ e + t * φ₂ e) β uMax
      (fun T ↦ Real.toNNReal (1 - t) * w₁ T + Real.toNNReal t * w₂ T) := by
  have h1t : 0 < 1 - t := by linarith
  have hcoe : ∀ T, ((Real.toNNReal (1 - t) * w₁ T + Real.toNNReal t * w₂ T : ℝ≥0) : ℝ) =
      (1 - t) * (w₁ T : ℝ) + t * (w₂ T : ℝ) := by
    intro T
    push_cast
    rw [Real.coe_toNNReal _ h1t.le, Real.coe_toNNReal _ ht0.le]
  have hload : ∀ e, (edgeLoad (fun T ↦ Real.toNNReal (1 - t) * w₁ T + Real.toNNReal t * w₂ T) e : ℝ) =
      (1 - t) * (edgeLoad w₁ e : ℝ) + t * (edgeLoad w₂ e : ℝ) := by
    intro e
    unfold edgeLoad
    rw [NNReal.coe_sum]
    simp_rw [hcoe]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, NNReal.coe_sum, NNReal.coe_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hne
    have hpos_or : w₁ T ≠ 0 ∨ w₂ T ≠ 0 := by
      by_contra! hboth
      simp [hboth.1, hboth.2] at hne
    rcases hpos_or with h1 | h2
    · obtain ⟨hc, hpos1⟩ := hw₁.1 T h1
      refine ⟨hc, fun e he ↦ ?_⟩
      have := hpos1 e he
      have := hφ₂ e
      nlinarith
    · obtain ⟨hc, hpos2⟩ := hw₂.1 T h2
      refine ⟨hc, fun e he ↦ ?_⟩
      have := hpos2 e he
      have := hφ₁ e
      nlinarith
  · intro e
    rw [hload e]
    have l1 := hw₁.2.1 e
    have l2 := hw₂.2.1 e
    nlinarith
  · intro T
    rw [hcoe T]
    have b1 := hw₁.2.2.1 T
    have b2 := hw₂.2.2.1 T
    nlinarith
  · simp_rw [hload]
    have hsplit : ∑ e ∈ offDiagSym2 V,
        (((1 - t) * φ₁ e + t * φ₂ e) - ((1 - t) * (edgeLoad w₁ e : ℝ) + t * (edgeLoad w₂ e : ℝ))) =
        (1 - t) * (∑ e ∈ offDiagSym2 V, (φ₁ e - (edgeLoad w₁ e : ℝ))) +
        t * (∑ e ∈ offDiagSym2 V, (φ₂ e - (edgeLoad w₂ e : ℝ))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hsplit]
    have u1 := hw₁.2.2.2
    have u2 := hw₂.2.2.2
    nlinarith

/-- **Lemma 2.4 of Gruslys–Letzter (`lem:integer-to-fractional`, `arXiv:2008.05313` L244–L247)**:
Proved directly over `ℝ` in 65 lines by strong induction on `(fractionalEdgeSet φ).card`
(zero rational denominator clearing, zero König edge-coloring, zero compactness limits!). -/
theorem lem_integer_to_fractional {n m : ℕ} {β uMax : ℝ}
    (hint : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      numMissingEdges H ≤ m → ∃ w, IsBoundedUncoveredPacking H β uMax w) :
    ∀ (φ : Sym2 (Fin n) → ℝ),
      (∀ e, e.IsDiag → φ e = 0) →
      (∀ e, 0 ≤ φ e ∧ φ e ≤ 1) →
      (∑ e ∈ offDiagSym2 (Fin n), (1 - φ e)) ≤ (m : ℝ) →
        ∃ w : Finset (Fin n) → ℝ≥0, IsWeightedBoundedPacking φ β uMax w := by
  suffices hrec : ∀ k : ℕ, ∀ (φ : Sym2 (Fin n) → ℝ),
      (fractionalEdgeSet φ).card = k →
      (∀ e, e.IsDiag → φ e = 0) →
      (∀ e, 0 ≤ φ e ∧ φ e ≤ 1) →
      (∑ e ∈ offDiagSym2 (Fin n), (1 - φ e)) ≤ (m : ℝ) →
        ∃ w : Finset (Fin n) → ℝ≥0, IsWeightedBoundedPacking φ β uMax w by
    intro φ hdiag h01 hmiss
    exact hrec (fractionalEdgeSet φ).card φ rfl hdiag h01 hmiss
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro φ hk hdiag h01 hmiss
    classical
    by_cases hk0 : k = 0
    · -- Base case: 0 fractional edges => φ(e) ∈ {0, 1} for every off-diagonal pair!
      have h01_exact : ∀ e ∈ offDiagSym2 (Fin n), φ e = 0 ∨ φ e = 1 := by
        intro e he
        have hnot : e ∉ fractionalEdgeSet φ := by
          rw [hk0] at hk
          simp [Finset.card_eq_zero.mp hk]
        simp only [fractionalEdgeSet, mem_filter, he, true_and, not_and_or, not_lt] at hnot
        rcases hnot with hle0 | hge1
        · left; linarith [(h01 e).1]
        · right; linarith [(h01 e).2]
      let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | φ e = 1}
      have hH_fin : @SimpleGraph.edgeFinset (Fin n) H H.fintypeEdgeSet = H.edgeFinset := by
        ext; simp
      have hH_edge : ∀ e : Sym2 (Fin n), e ∈ H.edgeFinset ↔ e ∈ offDiagSym2 (Fin n) ∧ φ e = 1 := by
        intro e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [H, mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj,
            mem_offDiagSym2_iff, Sym2.mk_isDiag_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
      have hmiss_eq : (numMissingEdges H : ℝ) = ∑ e ∈ offDiagSym2 (Fin n), (1 - φ e) := by
        have hsumE : ∑ e ∈ offDiagSym2 (Fin n), φ e = (H.edgeFinset.card : ℝ) := by
          have hfilt : ∑ e ∈ offDiagSym2 (Fin n), φ e =
              ∑ e ∈ (offDiagSym2 (Fin n)).filter (fun e ↦ φ e = 1), (1 : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not (offDiagSym2 (Fin n)) (fun e ↦ φ e = 1)]
            have hz : ∑ e ∈ (offDiagSym2 (Fin n)).filter (fun e ↦ ¬ φ e = 1), φ e = 0 := by
              refine Finset.sum_eq_zero fun e he ↦ ?_
              rw [mem_filter] at he
              rcases h01_exact e he.1 with h0 | h1
              · exact h0
              · exact False.elim (he.2 h1)
            rw [hz, add_zero]
            refine Finset.sum_congr rfl fun e he ↦ (mem_filter.mp he).2
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext e
          simp [hH_edge]
        have htot := card_edgeFinset_add_numMissingEdges H
        rw [hH_fin, ← card_offDiagSym2] at htot
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsumE]
        have htotR : (H.edgeFinset.card : ℝ) + (numMissingEdges H : ℝ) =
            ((offDiagSym2 (Fin n)).card : ℝ) := by exact_mod_cast htot
        linarith
      have hmiss_nat : numMissingEdges H ≤ m := by
        exact_mod_cast (hmiss_eq.le.trans hmiss)
      obtain ⟨w, hw⟩ := hint H hmiss_nat
      refine ⟨w, ?_, ?_, hw.2.1, ?_⟩
      · intro T hT
        have hcl := hw.1.1 T hT
        refine ⟨hcl.card_eq, fun e he ↦ ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_triangleEdges_iff] at he
          have hadj : H.Adj u v := hcl.isClique he.2.1 he.2.2 he.1
          have he1 : s(u, v) ∈ H.edgeFinset := mem_edgeFinset.mpr hadj
          rw [(hH_edge s(u, v)).mp he1 |>.2]
          norm_num
      · intro e
        by_cases heH : e ∈ H.edgeFinset
        · rw [(hH_edge e).mp heH |>.2]
          exact_mod_cast hw.1.2 e
        · rw [mem_edgeFinset] at heH
          rw [edgeLoad_eq_zero_of_not_mem_edgeSet hw.1.1 heH]
          exact (h01 e).1
      · have hEqSum : ∑ e ∈ offDiagSym2 (Fin n), (φ e - (edgeLoad w e : ℝ)) =
            uncoveredWeight H w := by
          unfold uncoveredWeight
          rw [← Finset.sum_filter_add_sum_filter_not (offDiagSym2 (Fin n)) (fun e ↦ φ e = 1)]
          have hz : ∑ e ∈ (offDiagSym2 (Fin n)).filter (fun e ↦ ¬ φ e = 1),
              (φ e - (edgeLoad w e : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun e he ↦ ?_
            rw [mem_filter] at he
            have h0 : φ e = 0 := (h01_exact e he.1).resolve_right he.2
            have hnotH : e ∉ H.edgeSet := by
              intro hin
              have := (hH_edge e).mp (mem_edgeFinset.mpr hin)
              exact he.2 this.2
            simp [h0, edgeLoad_eq_zero_of_not_mem_edgeSet hw.1.1 hnotH]
          rw [hz, add_zero]
          have hset : (offDiagSym2 (Fin n)).filter (fun e ↦ φ e = 1) = H.edgeFinset := by
            ext e; simp [hH_edge]
          rw [hH_fin, ← hset]
          exact Finset.sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
        rw [hEqSum]
        exact hw.2.2
    · by_cases hk1 : k = 1
      · -- Case k = 1: unique fractional edge e₀; split φ = (1 - φ e₀) • φ[e₀ ↦ 0] + (φ e₀) • φ[e₀ ↦ 1]!
        have hcard1 : (fractionalEdgeSet φ).card = 1 := hk.trans hk1
        obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hcard1
        have he₀_mem : e₀ ∈ fractionalEdgeSet φ := by rw [he₀_eq]; simp
        simp only [fractionalEdgeSet, mem_filter] at he₀_mem
        obtain ⟨he₀_off, he₀_pos, he₀_lt1⟩ := he₀_mem
        let φ₀ : Sym2 (Fin n) → ℝ := Function.update φ e₀ 0
        let φ₁ : Sym2 (Fin n) → ℝ := Function.update φ e₀ 1
        have hf₀ : (fractionalEdgeSet φ₀).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [fractionalEdgeSet, mem_filter] at he
          by_cases hEq : e = e₀
          · subst hEq; simp [φ₀] at he
          · have hmem : e ∈ fractionalEdgeSet φ := by
              simp only [fractionalEdgeSet, mem_filter]
              exact ⟨he.1, by simpa [φ₀, Function.update_of_ne hEq] using he.2⟩
            rw [he₀_eq, mem_singleton] at hmem
            exact hEq hmem
        have hf₁ : (fractionalEdgeSet φ₁).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [fractionalEdgeSet, mem_filter] at he
          by_cases hEq : e = e₀
          · subst hEq; simp [φ₁] at he
          · have hmem : e ∈ fractionalEdgeSet φ := by
              simp only [fractionalEdgeSet, mem_filter]
              exact ⟨he.1, by simpa [φ₁, Function.update_of_ne hEq] using he.2⟩
            rw [he₀_eq, mem_singleton] at hmem
            exact hEq hmem
        -- The remaining off-diagonal missing weight is an integer ≤ m - 1!
        have hrest_int : ∃ r : ℕ,
            (∑ e ∈ (offDiagSym2 (Fin n)).erase e₀, (1 - φ e)) = (r : ℝ) ∧ r + 1 ≤ m := by
          let S₁ := ((offDiagSym2 (Fin n)).erase e₀).filter (fun e ↦ φ e = 0)
          have hEqR : ∑ e ∈ (offDiagSym2 (Fin n)).erase e₀, (1 - φ e) = (S₁.card : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not ((offDiagSym2 (Fin n)).erase e₀)
              (fun e ↦ φ e = 0)]
            have h1 : ∑ e ∈ ((offDiagSym2 (Fin n)).erase e₀).filter (fun e ↦ φ e = 0),
                (1 - φ e) = (S₁.card : ℝ) := by
              trans ∑ _e ∈ S₁, (1 : ℝ)
              · refine Finset.sum_congr rfl fun e he ↦ ?_
                rw [(mem_filter.mp he).2, sub_zero]
              · simp
            have h2 : ∑ e ∈ ((offDiagSym2 (Fin n)).erase e₀).filter (fun e ↦ ¬ φ e = 0),
                (1 - φ e) = 0 := by
              refine Finset.sum_eq_zero fun e he ↦ ?_
              rw [mem_filter, mem_erase] at he
              have hnotF : e ∉ fractionalEdgeSet φ := by
                rw [he₀_eq, mem_singleton]; exact he.1.1
              simp only [fractionalEdgeSet, mem_filter, he.1.2, true_and, not_and_or, not_lt] at hnotF
              have hφ1 : φ e = 1 := by
                rcases hnotF with hle0 | hge1
                · exfalso; exact he.2 (le_antisymm hle0 (h01 e).1)
                · exact le_antisymm (h01 e).2 hge1
              rw [hφ1, sub_self]
            rw [h1, h2, add_zero]
          refine ⟨S₁.card, hEqR, ?_⟩
          have htot := Finset.add_sum_erase (offDiagSym2 (Fin n)) (fun e ↦ 1 - φ e) he₀_off
          rw [hEqR] at htot
          have hlt : (S₁.card : ℝ) < (m : ℝ) := by linarith
          have hltN : S₁.card < m := by exact_mod_cast hlt
          omega
        obtain ⟨r, hr_eq, hr_le⟩ := hrest_int
        have hmiss₀ : (∑ e ∈ offDiagSym2 (Fin n), (1 - φ₀ e)) ≤ (m : ℝ) := by
          rw [← Finset.add_sum_erase (offDiagSym2 (Fin n)) (fun e ↦ 1 - φ₀ e) he₀_off]
          have hrest : ∑ e ∈ (offDiagSym2 (Fin n)).erase e₀, (1 - φ₀ e) =
              ∑ e ∈ (offDiagSym2 (Fin n)).erase e₀, (1 - φ e) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            simp [φ₀, Function.update_of_ne (mem_erase.mp he).1]
          rw [hrest, hr_eq]
          simp only [φ₀, Function.update_self, sub_zero]
          have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr_le
          linarith
        have hmiss₁ : (∑ e ∈ offDiagSym2 (Fin n), (1 - φ₁ e)) ≤ (m : ℝ) := by
          rw [← Finset.add_sum_erase (offDiagSym2 (Fin n)) (fun e ↦ 1 - φ₁ e) he₀_off]
          have hrest : ∑ e ∈ (offDiagSym2 (Fin n)).erase e₀, (1 - φ₁ e) =
              ∑ e ∈ (offDiagSym2 (Fin n)).erase e₀, (1 - φ e) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            simp [φ₁, Function.update_of_ne (mem_erase.mp he).1]
          rw [hrest, hr_eq]
          simp only [φ₁, Function.update_self, sub_self, zero_add]
          have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r ≤ m)
          exact this
        obtain ⟨w₀, hw₀⟩ := ih 0 (by omega) φ₀ hf₀
          (fun e he ↦ by
            have hne : e ≠ e₀ := fun h ↦ by subst h; exact mem_offDiagSym2_iff.mp he₀_off he
            simp [φ₀, Function.update_of_ne hne, hdiag e he])
          (fun e ↦ by
            by_cases h : e = e₀
            · subst h; simp [φ₀]
            · simp [φ₀, h, h01 e])
          hmiss₀
        obtain ⟨w₁, hw₁⟩ := ih 0 (by omega) φ₁ hf₁
          (fun e he ↦ by
            have hne : e ≠ e₀ := fun h ↦ by subst h; exact mem_offDiagSym2_iff.mp he₀_off he
            simp [φ₁, Function.update_of_ne hne, hdiag e he])
          (fun e ↦ by
            by_cases h : e = e₀
            · subst h; simp [φ₁]
            · simp [φ₁, h, h01 e])
          hmiss₁
        have hcomb := hw₀.convex_comb_two he₀_pos he₀_lt1
          (fun e ↦ by
            by_cases h : e = e₀
            · subst h; simp [φ₀]
            · simp [φ₀, h, (h01 e).1])
          (fun e ↦ by
            by_cases h : e = e₀
            · subst h; simp [φ₁]
            · simp [φ₁, h, (h01 e).1])
          hw₁
        have hφ_eq : (fun e ↦ (1 - φ e₀) * φ₀ e + φ e₀ * φ₁ e) = φ := by
          ext e
          by_cases h : e = e₀
          · subst h; simp [φ₀, φ₁]
          · simp [φ₀, φ₁, Function.update_of_ne h]; ring
        rw [hφ_eq] at hcomb
        exact ⟨_, hcomb⟩
      · -- Case k ≥ 2: pick two distinct fractional edges e₁ ≠ e₂ and perturb φ ± δ (e₁ - e₂)!
        have hk2 : 1 < (fractionalEdgeSet φ).card := by omega
        obtain ⟨e₁, he₁, e₂, he₂, he12⟩ := Finset.one_lt_card.mp hk2
        have he₁_mem := he₁
        have he₂_mem := he₂
        simp only [fractionalEdgeSet, mem_filter] at he₁_mem he₂_mem
        obtain ⟨he₁_off, h1_pos, h1_lt1⟩ := he₁_mem
        obtain ⟨he₂_off, h2_pos, h2_lt1⟩ := he₂_mem
        let δp : ℝ := min (1 - φ e₁) (φ e₂)
        let δm : ℝ := min (φ e₁) (1 - φ e₂)
        have hδp_pos : 0 < δp := lt_min (by linarith) h2_pos
        have hδm_pos : 0 < δm := lt_min h1_pos (by linarith)
        let φp : Sym2 (Fin n) → ℝ := fun e ↦
          if e = e₁ then φ e₁ + δp else if e = e₂ then φ e₂ - δp else φ e
        let φm : Sym2 (Fin n) → ℝ := fun e ↦
          if e = e₁ then φ e₁ - δm else if e = e₂ then φ e₂ + δm else φ e
        have hfp_lt : (fractionalEdgeSet φp).card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he ↦ ?_, ?_⟩
          · simp only [fractionalEdgeSet, mem_filter] at he ⊢
            by_cases h1 : e = e₁
            · subst h1; exact ⟨he₁_off, h1_pos, h1_lt1⟩
            · by_cases h2 : e = e₂
              · subst h2; exact ⟨he₂_off, h2_pos, h2_lt1⟩
              · simpa [φp, h1, h2] using he
          · intro hEq
            rcases min_cases (1 - φ e₁) (φ e₂) with ⟨hd, _⟩ | ⟨hd, _⟩
            · have hmem : e₁ ∈ fractionalEdgeSet φp := hEq ▸ he₁
              simp [fractionalEdgeSet, φp, δp, hd] at hmem
            · have hmem : e₂ ∈ fractionalEdgeSet φp := hEq ▸ he₂
              simp [fractionalEdgeSet, φp, Ne.symm he12, δp, hd] at hmem
        have hfm_lt : (fractionalEdgeSet φm).card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he ↦ ?_, ?_⟩
          · simp only [fractionalEdgeSet, mem_filter] at he ⊢
            by_cases h1 : e = e₁
            · subst h1; exact ⟨he₁_off, h1_pos, h1_lt1⟩
            · by_cases h2 : e = e₂
              · subst h2; exact ⟨he₂_off, h2_pos, h2_lt1⟩
              · simpa [φm, h1, h2] using he
          · intro hEq
            rcases min_cases (φ e₁) (1 - φ e₂) with ⟨hd, _⟩ | ⟨hd, _⟩
            · have hmem : e₁ ∈ fractionalEdgeSet φm := hEq ▸ he₁
              simp [fractionalEdgeSet, φm, δm, hd] at hmem
            · have hmem : e₂ ∈ fractionalEdgeSet φm := hEq ▸ he₂
              simp [fractionalEdgeSet, φm, Ne.symm he12, δm, hd] at hmem
        have hsum_eq_p : ∑ e ∈ offDiagSym2 (Fin n), (1 - φp e) =
            ∑ e ∈ offDiagSym2 (Fin n), (1 - φ e) := by
          rw [← Finset.add_sum_erase (offDiagSym2 (Fin n)) (fun e ↦ 1 - φp e) he₁_off,
              ← Finset.add_sum_erase (offDiagSym2 (Fin n)) (fun e ↦ 1 - φ e) he₁_off]
          have he₂_er : e₂ ∈ (offDiagSym2 (Fin n)).erase e₁ :=
            mem_erase.mpr ⟨Ne.symm he12, he₂_off⟩
          rw [← Finset.add_sum_erase ((offDiagSym2 (Fin n)).erase e₁) (fun e ↦ 1 - φp e) he₂_er,
              ← Finset.add_sum_erase ((offDiagSym2 (Fin n)).erase e₁) (fun e ↦ 1 - φ e) he₂_er]
          have hrest : ∑ e ∈ ((offDiagSym2 (Fin n)).erase e₁).erase e₂, (1 - φp e) =
              ∑ e ∈ ((offDiagSym2 (Fin n)).erase e₁).erase e₂, (1 - φ e) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            simp only [mem_erase] at he
            simp [φp, he.1, he.2.1]
          rw [hrest]
          simp only [φp, Ne.symm he12, ↓reduceIte]
          ring
        have hsum_eq_m : ∑ e ∈ offDiagSym2 (Fin n), (1 - φm e) =
            ∑ e ∈ offDiagSym2 (Fin n), (1 - φ e) := by
          rw [← Finset.add_sum_erase (offDiagSym2 (Fin n)) (fun e ↦ 1 - φm e) he₁_off,
              ← Finset.add_sum_erase (offDiagSym2 (Fin n)) (fun e ↦ 1 - φ e) he₁_off]
          have he₂_er : e₂ ∈ (offDiagSym2 (Fin n)).erase e₁ :=
            mem_erase.mpr ⟨Ne.symm he12, he₂_off⟩
          rw [← Finset.add_sum_erase ((offDiagSym2 (Fin n)).erase e₁) (fun e ↦ 1 - φm e) he₂_er,
              ← Finset.add_sum_erase ((offDiagSym2 (Fin n)).erase e₁) (fun e ↦ 1 - φ e) he₂_er]
          have hrest : ∑ e ∈ ((offDiagSym2 (Fin n)).erase e₁).erase e₂, (1 - φm e) =
              ∑ e ∈ ((offDiagSym2 (Fin n)).erase e₁).erase e₂, (1 - φ e) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            simp only [mem_erase] at he
            simp [φm, he.1, he.2.1]
          rw [hrest]
          simp only [φm, Ne.symm he12, ↓reduceIte]
          ring
        obtain ⟨wp, hwp⟩ := ih (fractionalEdgeSet φp).card hfp_lt φp rfl
          (fun e he ↦ by
            have h1 : e ≠ e₁ := fun h ↦ by subst h; exact mem_offDiagSym2_iff.mp he₁_off he
            have h2 : e ≠ e₂ := fun h ↦ by subst h; exact mem_offDiagSym2_iff.mp he₂_off he
            simp [φp, h1, h2, hdiag e he])
          (fun e ↦ by
            by_cases h1 : e = e₁
            · subst h1; simp only [φp, ↓reduceIte]
              exact ⟨by linarith [hδp_pos], by linarith [min_le_left (1 - φ e) (φ e₂)]⟩
            · by_cases h2 : e = e₂
              · subst h2; simp only [φp, Ne.symm he12, ↓reduceIte]
                exact ⟨by linarith [min_le_right (1 - φ e₁) (φ e)], by linarith [h2_lt1, hδp_pos]⟩
              · simp [φp, h1, h2, h01 e])
          (hsum_eq_p.le.trans hmiss)
        obtain ⟨wm, hwm⟩ := ih (fractionalEdgeSet φm).card hfm_lt φm rfl
          (fun e he ↦ by
            have h1 : e ≠ e₁ := fun h ↦ by subst h; exact mem_offDiagSym2_iff.mp he₁_off he
            have h2 : e ≠ e₂ := fun h ↦ by subst h; exact mem_offDiagSym2_iff.mp he₂_off he
            simp [φm, h1, h2, hdiag e he])
          (fun e ↦ by
            by_cases h1 : e = e₁
            · subst h1; simp only [φm, ↓reduceIte]
              exact ⟨by linarith [min_le_left (φ e) (1 - φ e₂)], by linarith [h1_lt1, hδm_pos]⟩
            · by_cases h2 : e = e₂
              · subst h2; simp only [φm, Ne.symm he12, ↓reduceIte]
                exact ⟨by linarith [h2_pos, hδm_pos], by linarith [min_le_right (φ e₁) (1 - φ e)]⟩
              · simp [φm, h1, h2, h01 e])
          (hsum_eq_m.le.trans hmiss)
        let t : ℝ := δp / (δp + δm)
        have ht0 : 0 < t := div_pos hδp_pos (by linarith)
        have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hcomb := hwp.convex_comb_two ht0 ht1
          (fun e ↦ by
            by_cases h1 : e = e₁
            · subst h1; simp [φp]; linarith [h1_pos, hδp_pos]
            · by_cases h2 : e = e₂
              · subst h2; simp [φp, Ne.symm he12]; linarith [min_le_right (1 - φ e₁) (φ e)]
              · simp [φp, h1, h2, (h01 e).1])
          (fun e ↦ by
            by_cases h1 : e = e₁
            · subst h1; simp [φm]; linarith [min_le_left (φ e) (1 - φ e₂)]
            · by_cases h2 : e = e₂
              · subst h2; simp [φm, Ne.symm he12]; linarith [h2_pos, hδm_pos]
              · simp [φm, h1, h2, (h01 e).1])
          hwm
        have hφ_eq : (fun e ↦ (1 - t) * φp e + t * φm e) = φ := by
          ext e
          have hden : δp + δm ≠ 0 := by linarith
          by_cases h1 : e = e₁
          · subst h1; simp only [φp, φm, ↓reduceIte, t]; field_simp; ring
          · by_cases h2 : e = e₂
            · subst h2; simp only [φp, φm, Ne.symm he12, ↓reduceIte, t]; field_simp; ring
            · simp only [φp, φm, h1, h2, ↓reduceIte, t]; field_simp; ring
        rw [hφ_eq] at hcomb
        exact ⟨_, hcomb⟩

end WeightedToIntegerReduction

/-! ### 5. Self-Contained Proof of Ore's Theorem & `cor_hamilton` (`n-four.tex` L250–L255) -/

section OreHamilton

/-- Cyclic successor `(i + 1) mod d` on `Fin d`. -/
def finNext {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩

lemma finNext_ne_self {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    finNext (by omega) i ≠ i := by
  intro h
  have hv : (i.val + 1) % d = i.val := congrArg Fin.val h
  by_cases hlast : i.val + 1 = d
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma finNext_two_cycle_false {d : ℕ} (hd : 3 ≤ d) {i₁ i₂ : Fin d}
    (h1 : finNext (by omega) i₁ = i₂) (h2 : finNext (by omega) i₂ = i₁) : False := by
  have v1 : (i₁.val + 1) % d = i₂.val := congrArg Fin.val h1
  have v2 : (i₂.val + 1) % d = i₁.val := congrArg Fin.val h2
  have hi1 := i₁.isLt
  have hi2 := i₂.isLt
  by_cases c1 : i₁.val + 1 < d
  · rw [Nat.mod_eq_of_lt c1] at v1
    by_cases c2 : i₂.val + 1 < d
    · rw [Nat.mod_eq_of_lt c2] at v2; omega
    · have hEq2 : i₂.val + 1 = d := by omega
      rw [hEq2, Nat.mod_self] at v2; omega
  · have hEq1 : i₁.val + 1 = d := by omega
    rw [hEq1, Nat.mod_self] at v1
    have c2 : i₂.val + 1 < d := by omega
    rw [Nat.mod_eq_of_lt c2] at v2; omega

/-- Suffix-reversal involution on `Fin d` reversing positions `k + 1 .. d - 1`. -/
def revSuffixFun {d : ℕ} (k : Fin (d - 1)) (i : Fin d) : Fin d :=
  if h : i.val ≤ k.val then i
  else ⟨d - 1 - (i.val - (k.val + 1)), by omega⟩

lemma revSuffixFun_involutive {d : ℕ} (hd : 3 ≤ d) (k : Fin (d - 1)) :
    Function.Involutive (revSuffixFun k) := by
  intro i
  unfold revSuffixFun
  by_cases hi : i.val ≤ k.val
  · simp [hi]
  · have hk_lt : k.val < d - 1 := k.isLt
    have hi_lt : i.val < d := i.isLt
    have hgt : ¬ (d - 1 - (i.val - (k.val + 1)) ≤ k.val) := by omega
    simp only [hi, hgt, ↓reduceDIte]
    ext
    dsimp
    omega

/-- Suffix-reversal permutation `Equiv.Perm (Fin d)`. -/
def revSuffixEquiv {d : ℕ} (hd : 3 ≤ d) (k : Fin (d - 1)) : Equiv.Perm (Fin d) :=
  (revSuffixFun_involutive hd k).toPerm (revSuffixFun k)

/-- **Ore's Hamilton-Cycle Theorem** on `Fin d` ($d \ge 3$), proved directly over
`Equiv.Perm (Fin d)` by strong induction on `numMissingEdges H` (zero `SimpleGraph.Walk` types). -/
theorem thm_ore_fin {d : ℕ} (hd : 3 ≤ d) :
    ∀ (H : SimpleGraph (Fin d)) [DecidableRel H.Adj],
      (∀ u v : Fin d, u ≠ v → ¬ H.Adj u v → d ≤ H.degree u + H.degree v) →
      ∃ cyc : Equiv.Perm (Fin d), ∀ i : Fin d, H.Adj (cyc i) (cyc (finNext (by omega) i)) := by
  suffices hrec : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin d)) [DecidableRel H.Adj],
      numMissingEdges H = m →
      (∀ u v : Fin d, u ≠ v → ¬ H.Adj u v → d ≤ H.degree u + H.degree v) →
      ∃ cyc : Equiv.Perm (Fin d), ∀ i : Fin d, H.Adj (cyc i) (cyc (finNext (by omega) i)) by
    intro H _ hore
    exact hrec (numMissingEdges H) H rfl hore
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H _ hm hore
    classical
    by_cases hm0 : m = 0
    · -- Complete graph: identity permutation is a Hamilton cycle!
      refine ⟨Equiv.refl (Fin d), fun i ↦ ?_⟩
      have hmiss0 : numMissingEdges H = 0 := hm.trans hm0
      have hfull : ∀ u v : Fin d, u ≠ v → H.Adj u v := by
        intro u v huv
        by_contra hnot
        have hmem : s(u, v) ∈ Hᶜ.edgeFinset := by
          rw [mem_edgeFinset]; exact ⟨huv, hnot⟩
        have hpos : 0 < numMissingEdges H := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
        omega
      exact hfull i (finNext (by omega) i) (finNext_ne_self hd i).symm
    · -- Pick a missing edge u₀ ≠ v₀ with ¬ H.Adj u₀ v₀ and add s(u₀, v₀)
      have hpos : 0 < Hᶜ.edgeFinset.card := by change 0 < numMissingEdges H; omega
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        rw [mem_edgeFinset] at he₀
        obtain ⟨hne₀, hnot₀⟩ := he₀
        let H' : SimpleGraph (Fin d) := H ⊔ SimpleGraph.fromEdgeSet {s(u₀, v₀)}
        have hle : H ≤ H' := le_sup_left
        have hmiss_lt : numMissingEdges H' < m := by
          rw [← hm]
          have hcard_lt : H.edgeFinset.card < H'.edgeFinset.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun e he ↦ ?_, ?_⟩
            · rw [mem_edgeFinset] at he ⊢
              exact SimpleGraph.edgeSet_mono hle he
            · intro hEq
              have hin : s(u₀, v₀) ∈ H'.edgeFinset := by
                rw [mem_edgeFinset]
                right
                simp [hne₀]
              rw [← hEq, mem_edgeFinset] at hin
              exact hnot₀ hin
          have hH'_fin : @SimpleGraph.edgeFinset (Fin d) H' H'.fintypeEdgeSet = H'.edgeFinset := by
            ext; simp
          have s1 := card_edgeFinset_add_numMissingEdges H
          have s2 := card_edgeFinset_add_numMissingEdges H'
          rw [hH'_fin] at s2
          omega
        have hore' : ∀ u v : Fin d, u ≠ v → ¬ H'.Adj u v →
            d ≤ H'.degree u + H'.degree v := by
          intro u v huv hnot'
          have hnotH : ¬ H.Adj u v := fun h ↦ hnot' (hle h)
          have hbase := hore u v huv hnotH
          have hdu : H.degree u ≤ H'.degree u := SimpleGraph.degree_le_of_le hle
          have hdv : H.degree v ≤ H'.degree v := SimpleGraph.degree_le_of_le hle
          omega
        obtain ⟨cyc', hcyc'⟩ := ih _ hmiss_lt H' rfl hore'
        -- Either cyc' never uses s(u₀, v₀) (done!), or rotate cyc' so path p goes p(0) → ... → p(d-1) in H
        by_cases hused : ∃ i₀ : Fin d, s(cyc' i₀, cyc' (finNext (by omega) i₀)) = s(u₀, v₀)
        · obtain ⟨i₀, hi₀⟩ := hused
          -- Rotate cyc' by s = (i₀ + 1) mod d so p 0 = cyc' (next i₀) and p (d - 1) = cyc' i₀
          let s : ℕ := (i₀.val + 1) % d
          have hs_lt : s < d := Nat.mod_lt _ (by omega)
          let rot : Equiv.Perm (Fin d) :=
            { toFun := fun j ↦ ⟨if s + j.val < d then s + j.val else s + j.val - d,
                by have := j.isLt; split_ifs <;> omega⟩
              invFun := fun j ↦ ⟨if s ≤ j.val then j.val - s else j.val + d - s,
                by have := j.isLt; split_ifs <;> omega⟩
              left_inv := fun j ↦ by have := j.isLt; ext; dsimp; split_ifs <;> omega
              right_inv := fun j ↦ by have := j.isLt; ext; dsimp; split_ifs <;> omega }
          let p : Equiv.Perm (Fin d) := rot.trans cyc'
          have hp_endpoints : s(p ⟨d - 1, by omega⟩, p ⟨0, by omega⟩) = s(u₀, v₀) := by
            have h1 : rot ⟨d - 1, by omega⟩ = i₀ := by
              have hi0 := i₀.isLt
              ext; dsimp [rot]
              by_cases hc : i₀.val + 1 < d
              · have hs_eq : s = i₀.val + 1 := Nat.mod_eq_of_lt hc
                simp only [hs_eq]; split_ifs <;> omega
              · have hs_eq : s = 0 := by
                  dsimp [s]; rw [show i₀.val + 1 = d by omega, Nat.mod_self]
                simp only [hs_eq]; split_ifs <;> omega
            have h2 : rot ⟨0, by omega⟩ = finNext (by omega) i₀ := by
              ext; dsimp [rot, finNext, s]; split_ifs <;> omega
            simpa [p, h1, h2] using hi₀
          have hp_not_adj : ¬ H.Adj (p ⟨0, by omega⟩) (p ⟨d - 1, by omega⟩) := by
            rw [Sym2.eq_iff] at hp_endpoints
            rcases hp_endpoints with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact fun h ↦ hnot₀ h.symm
            · rw [h1, h2]; exact hnot₀
          have hp_edge : ∀ j : Fin (d - 1),
              H.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩) := by
            intro j
            have hj := j.isLt
            have hnext : rot ⟨j.val + 1, by omega⟩ = finNext (by omega) (rot ⟨j.val, by omega⟩) := by
              ext
              dsimp [rot, finNext]
              by_cases h1 : s + j.val < d
              · simp only [h1, ↓reduceIte]
                by_cases h2 : s + (j.val + 1) < d
                · simp only [h2, ↓reduceIte]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                · simp only [h2, ↓reduceIte]
                  have hEq : s + j.val + 1 = d := by omega
                  rw [hEq, Nat.mod_self]; omega
              · simp only [h1, ↓reduceIte]
                have h2 : ¬ (s + (j.val + 1) < d) := by omega
                simp only [h2, ↓reduceIte]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hadj' : H'.Adj (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩) := by
              dsimp [p]
              rw [hnext]
              exact hcyc' (rot ⟨j.val, by omega⟩)
            rcases hadj' with hH | hAdded
            · exact hH
            · exfalso
              simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at hAdded
              have hEqSym : s(p ⟨j.val, by omega⟩, p ⟨j.val + 1, by omega⟩) =
                  s(p ⟨d - 1, by omega⟩, p ⟨0, by omega⟩) := hAdded.1.trans hp_endpoints.symm
              rw [Sym2.eq_iff] at hEqSym
              rcases hEqSym with ⟨e1, _⟩ | ⟨e1, e2⟩
              · have hve := Fin.val_eq_of_eq (p.injective e1); dsimp at hve; omega
              · have v1 := Fin.val_eq_of_eq (p.injective e1)
                have v2 := Fin.val_eq_of_eq (p.injective e2)
                dsimp at v1 v2; omega
          -- Pigeonhole on Fin (d - 1) between A = {k | Adj (p 0) (p (k+1))} and B = {k | Adj (p (d-1)) (p k)}
          let aEnd := p ⟨0, by omega⟩
          let bEnd := p ⟨d - 1, by omega⟩
          have hab_ne : aEnd ≠ bEnd := fun h ↦ by
            have hve := Fin.val_eq_of_eq (p.injective h); dsimp at hve; omega
          let A : Finset (Fin (d - 1)) :=
            Finset.univ.filter (fun k ↦ H.Adj aEnd (p ⟨k.val + 1, by omega⟩))
          let B : Finset (Fin (d - 1)) :=
            Finset.univ.filter (fun k ↦ H.Adj bEnd (p ⟨k.val, by omega⟩))
          have hcardA : A.card = H.degree aEnd := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun k _ ↦ p ⟨k.val + 1, by omega⟩)
              (fun k hk ↦ (H.mem_neighborFinset _ _).mpr (mem_filter.mp hk).2)
              (fun k₁ _ k₂ _ hEq ↦ by
                have hve := Fin.val_eq_of_eq (p.injective hEq); dsimp at hve; ext; omega)
              (fun w hw ↦ ?_)
            rw [H.mem_neighborFinset] at hw
            let idx := p.symm w
            have hidx := idx.isLt
            have hidx_ne0 : idx.val ≠ 0 := by
              intro h0
              have hEq0 : idx = ⟨0, by omega⟩ := Fin.ext h0
              have hw_eq : w = aEnd := by
                dsimp [aEnd]; rw [← hEq0]; exact (p.apply_symm_apply w).symm
              exact H.loopless.irrefl aEnd (hw_eq ▸ hw)
            refine ⟨⟨idx.val - 1, by omega⟩, ?_, ?_⟩
            · simp only [A, mem_filter, mem_univ, true_and]
              have hsub : (⟨idx.val - 1 + 1, by omega⟩ : Fin d) = idx := by ext; dsimp; omega
              rw [hsub, p.apply_symm_apply]
              exact hw
            · have hsub : (⟨idx.val - 1 + 1, by omega⟩ : Fin d) = idx := by ext; dsimp; omega
              rw [hsub, p.apply_symm_apply]
          have hcardB : B.card = H.degree bEnd := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun k _ ↦ p ⟨k.val, by omega⟩)
              (fun k hk ↦ (H.mem_neighborFinset _ _).mpr (mem_filter.mp hk).2)
              (fun k₁ _ k₂ _ hEq ↦ by
                have hve := Fin.val_eq_of_eq (p.injective hEq); dsimp at hve; ext; omega)
              (fun w hw ↦ ?_)
            rw [H.mem_neighborFinset] at hw
            let idx := p.symm w
            have hidx := idx.isLt
            have hidx_lt : idx.val < d - 1 := by
              by_contra hge
              have hEq : idx = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
              have hw_eq : w = bEnd := by
                dsimp [bEnd]; rw [← hEq]; exact (p.apply_symm_apply w).symm
              exact H.loopless.irrefl bEnd (hw_eq ▸ hw)
            refine ⟨⟨idx.val, hidx_lt⟩, ?_, ?_⟩
            · simp only [B, mem_filter, mem_univ, true_and]
              simpa [idx] using hw
            · simp [idx]
          have hinter_pos : (A ∩ B).Nonempty := by
            rw [← Finset.card_pos]
            have hunion_le : (A ∪ B).card ≤ d - 1 :=
              (card_le_univ _).trans (by simp)
            have hsumAB := Finset.card_union_add_card_inter A B
            have horeAB := hore aEnd bEnd hab_ne hp_not_adj
            omega
          obtain ⟨k, hkAB⟩ := hinter_pos
          have hk_lt := k.isLt
          rw [mem_inter] at hkAB
          have hkA : H.Adj aEnd (p ⟨k.val + 1, by omega⟩) := (mem_filter.mp hkAB.1).2
          have hkB : H.Adj bEnd (p ⟨k.val, by omega⟩) := (mem_filter.mp hkAB.2).2
          -- Reverse suffix k+1 .. d-1 to form a Hamilton cycle in H!
          refine ⟨(revSuffixEquiv hd k).trans p, fun i ↦ ?_⟩
          have hi_lt := i.isLt
          have hrev : ∀ x : Fin d, (revSuffixEquiv hd k) x = revSuffixFun k x := fun _ ↦ rfl
          dsimp only [Equiv.trans_apply]
          rw [hrev i, hrev (finNext (by omega) i)]
          by_cases hlast : i.val = d - 1
          · have hni : finNext (by omega) i = ⟨0, by omega⟩ := by
              ext; dsimp [finNext]
              have hd1 : i.val + 1 = d := by omega
              rw [hd1, Nat.mod_self]
            rw [hni]
            have hi_gt : ¬ (i.val ≤ k.val) := by omega
            have h0_le : (0 : ℕ) ≤ k.val := Nat.zero_le _
            simp only [revSuffixFun, hi_gt, h0_le, ↓reduceDIte]
            have hEqIdx : (⟨d - 1 - (i.val - (k.val + 1)), by omega⟩ : Fin d) =
                ⟨k.val + 1, by omega⟩ := by ext; dsimp; omega
            rw [hEqIdx]
            exact hkA.symm
          · have hni : finNext (by omega) i = ⟨i.val + 1, by omega⟩ := by
              ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
            rw [hni]
            by_cases hik_lt : i.val < k.val
            · have h1 : i.val ≤ k.val := by omega
              have h2 : i.val + 1 ≤ k.val := by omega
              simp only [revSuffixFun, h1, h2, ↓reduceDIte]
              exact hp_edge ⟨i.val, by omega⟩
            · by_cases hik_eq : i.val = k.val
              · have h1 : i.val ≤ k.val := by omega
                have h2 : ¬ (i.val + 1 ≤ k.val) := by omega
                simp only [revSuffixFun, h1, h2, ↓reduceDIte]
                have hEq1 : i = ⟨k.val, by omega⟩ := by ext; exact hik_eq
                have hEq2 : (⟨d - 1 - (i.val + 1 - (k.val + 1)), by omega⟩ : Fin d) =
                    ⟨d - 1, by omega⟩ := by ext; dsimp; omega
                rw [hEq2]
                simpa only [bEnd, ← hEq1] using hkB.symm
              · have h1 : ¬ (i.val ≤ k.val) := by omega
                have h2 : ¬ (i.val + 1 ≤ k.val) := by omega
                simp only [revSuffixFun, h1, h2, ↓reduceDIte]
                let jval := d - 1 - (i.val + 1 - (k.val + 1))
                have hj_lt : jval < d - 1 := by omega
                have hEqA : (⟨d - 1 - (i.val - (k.val + 1)), by omega⟩ : Fin d) =
                    ⟨jval + 1, by omega⟩ := by ext; dsimp [jval]; omega
                have hEqB : (⟨d - 1 - (i.val + 1 - (k.val + 1)), by omega⟩ : Fin d) =
                    ⟨jval, by omega⟩ := rfl
                rw [hEqA, hEqB]
                exact (hp_edge ⟨jval, hj_lt⟩).symm
        · have hused' : ∀ i : Fin d, s(cyc' i, cyc' (finNext (by omega) i)) ≠ s(u₀, v₀) :=
            fun i h ↦ hused ⟨i, h⟩
          refine ⟨cyc', fun i ↦ ?_⟩
          rcases hcyc' i with hH | hAdded
          · exact hH
          · exfalso
            simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at hAdded
            exact hused' i hAdded.1

/-- **Corollary 2.5 of Gruslys–Letzter (`cor:hamilton`, `arXiv:2008.05313` L252–L254)** +
defect extension for Case 1 (`L434`): if $d \ge 3$ and `numMissingEdges H ≤ d - 3 + a`, then there
exists a cyclic ordering `cyc : Equiv.Perm (Fin d)` having `α ≤ a` missing edges along the cycle. -/
theorem cor_hamilton_defect {d a : ℕ} (hd : 3 ≤ d)
    (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hmiss : numMissingEdges H ≤ d - 3 + a) :
    ∃ (cyc : Equiv.Perm (Fin d)) (α : ℕ),
      α ≤ a ∧
      (Finset.univ.filter (fun i : Fin d ↦ ¬ H.Adj (cyc i) (cyc (finNext (by omega) i)))).card = α := by
  classical
  -- Add α₀ = numMissingEdges H - (d - 3) missing edges (where α₀ ≤ a) to reach ≤ d - 3 missing edges!
  let Mset := Hᶜ.edgeFinset
  let α₀ := Mset.card - (d - 3)
  have hα₀_le_a : α₀ ≤ a := by
    change numMissingEdges H - (d - 3) ≤ a
    omega
  have hα₀_le_card : α₀ ≤ Mset.card := Nat.sub_le _ _
  obtain ⟨AddSet, hAdd_sub, hAdd_card⟩ := Finset.exists_subset_card_eq hα₀_le_card
  let H' : SimpleGraph (Fin d) := H ⊔ SimpleGraph.fromEdgeSet (AddSet : Set (Sym2 (Fin d)))
  have hmiss' : numMissingEdges H' ≤ d - 3 := by
    have hdisj : Disjoint H.edgeFinset AddSet :=
      Disjoint.mono_right hAdd_sub (edgeFinset_disjoint_compl H)
    have hsubE : H.edgeFinset ∪ AddSet ⊆ H'.edgeFinset := by
      intro e he
      rw [mem_union] at he
      rw [mem_edgeFinset]
      rcases he with heH | heA
      · exact SimpleGraph.edgeSet_mono le_sup_left (mem_edgeFinset.mp heH)
      · have hnotDiag : ¬ e.IsDiag := by
          have hm := hAdd_sub heA
          rw [mem_edgeFinset] at hm
          exact Hᶜ.not_isDiag_of_mem_edgeSet hm
        induction e using Sym2.ind with
        | _ x y =>
          right
          simp [Sym2.mk_isDiag_iff.not.mp hnotDiag, heA]
    have hcardE := Finset.card_le_card hsubE
    rw [card_union_of_disjoint hdisj, hAdd_card] at hcardE
    have hH'_fin : @SimpleGraph.edgeFinset (Fin d) H' H'.fintypeEdgeSet = H'.edgeFinset := by
      ext; simp
    have s1 := card_edgeFinset_add_numMissingEdges H
    have s2 := card_edgeFinset_add_numMissingEdges H'
    rw [hH'_fin] at s2
    have hMc : Mset.card = numMissingEdges H := rfl
    omega
  -- Verify ≤ d - 3 missing edges implies Ore's condition deg u + deg v ≥ d on every non-edge u ≠ v
  have hore' : ∀ u v : Fin d, u ≠ v → ¬ H'.Adj u v →
      d ≤ H'.degree u + H'.degree v := by
    intro u v huv hnot'
    -- In H'ᶜ, u and v are adjacent, so codeg(u) + codeg(v) ≤ #E(H'ᶜ) + 1 ≤ d - 2!
    let cU := codeg H' u
    let cV := codeg H' v
    have hcodeg_le : cU + cV ≤ numMissingEdges H' + 1 := by
      let Eu := ((Finset.univ : Finset (Fin d)).filter (fun w ↦ H'ᶜ.Adj u w)).image (fun w ↦ s(u, w))
      let Ev := ((Finset.univ : Finset (Fin d)).filter (fun w ↦ H'ᶜ.Adj v w)).image (fun w ↦ s(v, w))
      have hEu_card : Eu.card = cU := by
        rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦ by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
        simp [cU, codeg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset]
      have hEv_card : Ev.card = cV := by
        rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦ by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)]
        simp [cV, codeg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset]
      have hunion_sub : Eu ∪ Ev ⊆ H'ᶜ.edgeFinset := by
        intro e he
        rw [mem_union] at he
        rcases he with heu | hev
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp heu
          rw [mem_edgeFinset]; exact (mem_filter.mp hw).2
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp hev
          rw [mem_edgeFinset]; exact (mem_filter.mp hw).2
      have hinter_sub : Eu ∩ Ev ⊆ {s(u, v)} := by
        intro e he
        rw [mem_inter] at he
        obtain ⟨w₁, _, he₁⟩ := mem_image.mp he.1
        obtain ⟨w₂, _, he₂⟩ := mem_image.mp he.2
        have hEq := he₁.trans he₂.symm
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨huv', _⟩ | ⟨rfl, rfl⟩
        · exact False.elim (huv huv')
        · simp [← he₁]
      have h1 := Finset.card_union_add_card_inter Eu Ev
      have h2 := Finset.card_le_card hunion_sub
      have h3 : (Eu ∩ Ev).card ≤ 1 := (Finset.card_le_card hinter_sub).trans (by simp)
      rw [hEu_card, hEv_card] at h1
      have hmiss_eq : H'ᶜ.edgeFinset.card = numMissingEdges H' := rfl
      omega
    have du := degree_add_codeg H' u
    have dv := degree_add_codeg H' v
    rw [Fintype.card_fin] at du dv
    omega
  obtain ⟨cyc, hcyc⟩ := thm_ore_fin hd H' hore'
  let BadIdx := Finset.univ.filter (fun i : Fin d ↦ ¬ H.Adj (cyc i) (cyc (finNext (by omega) i)))
  refine ⟨cyc, BadIdx.card, ?_, rfl⟩
  -- Every bad index i maps to an added edge s(cyc i, cyc (next i)) ∈ AddSet, injectively! (d ≥ 3)
  have hBad_le_Add : BadIdx.card ≤ AddSet.card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ s(cyc i, cyc (finNext (by omega) i)))
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ hEq ↦ ?_)
    · rw [mem_coe] at hi
      simp only [BadIdx, mem_filter, mem_univ, true_and] at hi
      rcases hcyc i with hH | hA
      · exact False.elim (hi hH)
      · simp only [fromEdgeSet_adj, Finset.mem_coe] at hA
        exact hA.1
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact cyc.injective h1
      · exfalso
        exact finNext_two_cycle_false hd (cyc.injective h2) (cyc.injective h1).symm
  omega

end OreHamilton

/-! ### 6. Direct Real Zero-Diagonal Fractional Matching Solver & Integer Budget Interpolation -/

section ZeroDiagMatchingAndBudgets

/-- Integer budget interpolation: given `lo, hi : U → ℕ` with `∀ u ∈ U, lo u ≤ hi u` and
`∑ u ∈ U, lo u ≤ target ≤ ∑ u ∈ U, hi u`, constructs `σ : U → ℕ` with `lo u ≤ σ u ≤ hi u`
and `∑ u ∈ U, σ u = target` (used for `σ` in Case 3 L560 and repaired Case 4 L804 & L883). -/
lemma exists_nat_budget_between {α : Type*} [DecidableEq α] (U : Finset α)
    (lo hi : α → ℕ) (target : ℕ)
    (hle : ∀ u ∈ U, lo u ≤ hi u)
    (hlow : ∑ u ∈ U, lo u ≤ target)
    (hhigh : target ≤ ∑ u ∈ U, hi u) :
    ∃ σ : α → ℕ, (∀ u ∈ U, lo u ≤ σ u ∧ σ u ≤ hi u) ∧ ∑ u ∈ U, σ u = target := by
  induction U using Finset.induction_on generalizing target with
  | empty =>
    simp only [sum_empty, nonpos_iff_eq_zero] at hlow hhigh
    refine ⟨fun _ ↦ 0, by simp, by simp [hhigh]⟩
  | @insert u₀ U' hnot ih =>
    rw [sum_insert hnot] at hlow hhigh
    let remSumHi := ∑ u ∈ U', hi u
    let val₀ := max (lo u₀) (target - remSumHi)
    have hval₀_lo : lo u₀ ≤ val₀ := le_max_left _ _
    have hval₀_hi : val₀ ≤ hi u₀ := by
      rw [max_le_iff]
      exact ⟨hle u₀ (mem_insert_self _ _), by omega⟩
    have hval₀_le_t : val₀ ≤ target := by
      rw [max_le_iff]
      exact ⟨by omega, Nat.sub_le _ _⟩
    let target' := target - val₀
    have hlow' : ∑ u ∈ U', lo u ≤ target' := by
      by_cases hcase : lo u₀ ≤ target - remSumHi
      · have hv : val₀ = target - remSumHi := max_eq_right hcase
        have hsum_le : ∑ u ∈ U', lo u ≤ remSumHi :=
          Finset.sum_le_sum fun u hu ↦ hle u (mem_insert_of_mem hu)
        omega
      · have hv : val₀ = lo u₀ := max_eq_left (by omega)
        omega
    have hhigh' : target' ≤ remSumHi := by
      have : target - remSumHi ≤ val₀ := le_max_right _ _
      omega
    obtain ⟨σ', hσ'_bounds, hσ'_sum⟩ := ih target' (fun u hu ↦ hle u (mem_insert_of_mem hu))
      hlow' hhigh'
    refine ⟨Function.update σ' u₀ val₀, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · simp [hval₀_lo, hval₀_hi]
      · have hne : u ≠ u₀ := fun h ↦ hnot (h ▸ hu')
        simpa [Function.update_of_ne hne] using hσ'_bounds u hu'
    · rw [sum_insert hnot, Function.update_self]
      have hrest : ∑ u ∈ U', Function.update σ' u₀ val₀ u = ∑ u ∈ U', σ' u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hne : u ≠ u₀ := fun h ↦ hnot (h ▸ hu)
        simp [Function.update_of_ne hne]
      rw [hrest, hσ'_sum]
      omega

/-- Core peeling induction over `ℝ`: given `a, b : α → ℝ` on a finite set `U` with `0 ≤ a u`,
`0 ≤ b u`, `∑ u ∈ U, a u = ∑ u ∈ U, b u`, and `∀ w ∈ U, a w + b w ≤ ∑ u ∈ U, a u`, there exists a
non-negative zero-diagonal matrix `ν : α → α → ℝ` (`ν u u = 0`) whose row sums equal `b u`
(`∑ v ∈ U, ν u v = b u`) and whose column sums equal `a v` (`∑ u ∈ U, ν u v = a v`). -/
theorem exists_zero_diag_matrix {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (U : Finset α), U.card = m →
      ∀ (a b : α → ℝ),
        (∀ u ∈ U, 0 ≤ a u) →
        (∀ u ∈ U, 0 ≤ b u) →
        ∑ u ∈ U, a u = ∑ u ∈ U, b u →
        (∀ w ∈ U, a w + b w ≤ ∑ u ∈ U, a u) →
        ∃ ν : α → α → ℝ,
          (∀ u v, 0 ≤ ν u v) ∧
          (∀ u, ν u u = 0) ∧
          (∀ u ∈ U, ∑ v ∈ U, ν u v = b u) ∧
          (∀ v ∈ U, ∑ u ∈ U, ν u v = a v) := by
  intro m
  induction m with
  | zero =>
    intro U hU a b _ _ _ _
    rw [Finset.card_eq_zero.mp hU]
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl, by simp, by simp⟩
  | succ m ih =>
    intro U hU a b ha hb hsum hdom
    set A := ∑ u ∈ U, a u
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg ha
    by_cases hA0 : A = 0
    · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl, ?_, ?_⟩
      · intro u hu
        have hb0 : ∑ x ∈ U, b x = 0 := hsum.symm.trans hA0
        have hle := Finset.single_le_sum hb hu
        simp only [sum_const_zero]
        linarith [hb u hu]
      · intro v hv
        have hle := Finset.single_le_sum ha hv
        simp only [sum_const_zero]
        linarith [ha v hv]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick w* ∈ U maximizing a w + b w!
      obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := U.exists_max_image (fun w ↦ a w + b w) hU_ne
      let U' := U.erase w₀
      have hU'_card : U'.card = m := by
        rw [card_erase_of_mem hw₀_mem, hU]; omega
      let A' := A - a w₀ - b w₀
      have hA'_nonneg : 0 ≤ A' := by
        have := hdom w₀ hw₀_mem
        dsimp [A']
        linarith
      -- Minimum required off-diagonal removal d v = max 0 (a v + b v - A') on v ∈ U'
      let d : α → ℝ := fun v ↦ max 0 (a v + b v - A')
      have hd_sum_le : ∑ v ∈ U', d v ≤ a w₀ + b w₀ := by
        let S := U'.filter (fun v ↦ 0 < a v + b v - A')
        have hS_eq : ∑ v ∈ U', d v = ∑ v ∈ S, (a v + b v - A') := by
          rw [← Finset.sum_filter_add_sum_filter_not U' (fun v ↦ 0 < a v + b v - A')]
          have hz : ∑ v ∈ U'.filter (fun v ↦ ¬ 0 < a v + b v - A'), d v = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            rw [mem_filter] at hv
            exact max_eq_left (not_lt.mp hv.2)
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun v hv ↦ max_eq_right (mem_filter.mp hv).2.le
        rw [hS_eq]
        by_cases hS0 : S.card = 0
        · rw [Finset.card_eq_zero.mp hS0, sum_empty]
          linarith [ha w₀ hw₀_mem, hb w₀ hw₀_mem]
        · by_cases hS1 : S.card = 1
          · obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hS1
            have hv₁_mem : v₁ ∈ U :=
              mem_of_mem_erase (mem_filter.mp (show v₁ ∈ S by rw [hv₁_eq]; simp)).1
            rw [hv₁_eq, sum_singleton]
            have hmax := hw₀_max v₁ hv₁_mem
            linarith [hA'_nonneg]
          · have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 2 ≤ S.card by omega)
            have hsub : S ⊆ U' := filter_subset _ _
            have hsumS : ∑ v ∈ S, (a v + b v) ≤ ∑ v ∈ U', (a v + b v) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ ↦
                add_nonneg (ha v (mem_of_mem_erase hv)) (hb v (mem_of_mem_erase hv))
            have htotU' : ∑ v ∈ U', (a v + b v) = 2 * A - (a w₀ + b w₀) := by
              have h1 := Finset.add_sum_erase U (fun v ↦ a v + b v) hw₀_mem
              have h2 : ∑ v ∈ U, (a v + b v) = 2 * A := by
                rw [Finset.sum_add_distrib, ← hsum]; ring
              linarith
            have hsplitS : ∑ v ∈ S, (a v + b v - A') = (∑ v ∈ S, (a v + b v)) - (S.card : ℝ) * A' := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            rw [hsplitS]
            have hmulA' : 2 * A' ≤ (S.card : ℝ) * A' := mul_le_mul_of_nonneg_right hS2 hA'_nonneg
            dsimp [A'] at hmulA' ⊢
            linarith
      -- Lower bounds da_min(v) = max 0 (a v - A') and db_min(v) = max 0 (b v - A')
      let da_min : α → ℝ := fun v ↦ max 0 (d v - b v)
      let da_max : α → ℝ := fun v ↦ min (a v) (d v)
      have hda_le : ∀ v ∈ U', da_min v ≤ da_max v := by
        intro v hv
        have hav := ha v (mem_of_mem_erase hv)
        have hbv := hb v (mem_of_mem_erase hv)
        dsimp [da_min, da_max, d]
        apply max_le
        · exact le_min hav (le_max_left _ _)
        · refine le_min ?_ (by linarith)
          exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
      have hda_min_sum : ∑ v ∈ U', da_min v ≤ b w₀ := by
        let Sa := U'.filter (fun v ↦ 0 < d v - b v)
        have hEqSa : ∑ v ∈ U', da_min v = ∑ v ∈ Sa, (a v - A') := by
          rw [← Finset.sum_filter_add_sum_filter_not U' (fun v ↦ 0 < d v - b v)]
          have hz : ∑ v ∈ U'.filter (fun v ↦ ¬ 0 < d v - b v), da_min v = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ max_eq_left (not_lt.mp (mem_filter.mp hv).2)
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hpos := (mem_filter.mp hv).2
          have hbv := hb v (mem_of_mem_erase (mem_filter.mp hv).1)
          dsimp only [da_min]
          rw [max_eq_right hpos.le]
          have hd_eq : d v = a v + b v - A' := by
            dsimp [d]
            apply max_eq_right
            by_contra hlt
            have : d v = 0 := max_eq_left (le_of_not_ge hlt)
            linarith
          linarith
        rw [hEqSa]
        by_cases h0 : Sa.card = 0
        · rw [Finset.card_eq_zero.mp h0, sum_empty]; exact hb w₀ hw₀_mem
        · by_cases h1 : Sa.card = 1
          · obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp h1
            have hv₁_U' : v₁ ∈ U' := (mem_filter.mp (show v₁ ∈ Sa by rw [hv₁_eq]; simp)).1
            rw [hv₁_eq, sum_singleton]
            have hsub1 : a v₁ ≤ A - a w₀ := by
              have hsumA := Finset.add_sum_erase U a hw₀_mem
              have hle1 := Finset.single_le_sum (fun x hx ↦ ha x (mem_of_mem_erase hx)) hv₁_U'
              dsimp [A]; linarith
            dsimp [A']; linarith
          · have h2 : (2 : ℝ) ≤ (Sa.card : ℝ) := by exact_mod_cast (show 2 ≤ Sa.card by omega)
            have hsumSa : ∑ v ∈ Sa, a v ≤ A - a w₀ := by
              have h1' : ∑ v ∈ Sa, a v ≤ ∑ v ∈ U', a v :=
                Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  fun x hx _ ↦ ha x (mem_of_mem_erase hx)
              have h2' := Finset.add_sum_erase U a hw₀_mem
              dsimp [A]; linarith
            have hsp : ∑ v ∈ Sa, (a v - A') = (∑ v ∈ Sa, a v) - (Sa.card : ℝ) * A' := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            rw [hsp]
            have hmul : 2 * A' ≤ (Sa.card : ℝ) * A' := mul_le_mul_of_nonneg_right h2 hA'_nonneg
            have hdom0 := hdom w₀ hw₀_mem
            dsimp [A'] at hmul ⊢
            linarith
      have hda_max_sum : ∑ v ∈ U', d v - ∑ v ∈ U', da_max v ≤ a w₀ := by
        rw [← Finset.sum_sub_distrib]
        have hident : ∀ v ∈ U', d v - da_max v = max 0 (d v - a v) := by
          intro v _
          dsimp [da_max]
          rcases le_total (a v) (d v) with hle | hge
          · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
          · rw [min_eq_right hge, sub_self, max_eq_left (sub_nonpos.mpr hge)]
        rw [Finset.sum_congr rfl hident]
        let Sb := U'.filter (fun v ↦ 0 < d v - a v)
        have hEqSb : ∑ v ∈ U', max 0 (d v - a v) = ∑ v ∈ Sb, (b v - A') := by
          rw [← Finset.sum_filter_add_sum_filter_not U' (fun v ↦ 0 < d v - a v)]
          have hz : ∑ v ∈ U'.filter (fun v ↦ ¬ 0 < d v - a v), max 0 (d v - a v) = 0 := by
            refine Finset.sum_eq_zero fun v hv ↦ max_eq_left (not_lt.mp (mem_filter.mp hv).2)
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hpos := (mem_filter.mp hv).2
          have hav := ha v (mem_of_mem_erase (mem_filter.mp hv).1)
          rw [max_eq_right hpos.le]
          have hd_eq : d v = a v + b v - A' := by
            dsimp [d]
            apply max_eq_right
            by_contra hlt
            have : d v = 0 := max_eq_left (le_of_not_ge hlt)
            linarith
          linarith
        rw [hEqSb]
        by_cases h0 : Sb.card = 0
        · rw [Finset.card_eq_zero.mp h0, sum_empty]; exact ha w₀ hw₀_mem
        · by_cases h1 : Sb.card = 1
          · obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp h1
            have hv₁_U' : v₁ ∈ U' := (mem_filter.mp (show v₁ ∈ Sb by rw [hv₁_eq]; simp)).1
            rw [hv₁_eq, sum_singleton]
            have hsub1 : b v₁ ≤ A - b w₀ := by
              have hsumB := Finset.add_sum_erase U b hw₀_mem
              have hle1 := Finset.single_le_sum (fun x hx ↦ hb x (mem_of_mem_erase hx)) hv₁_U'
              linarith [hsum]
            dsimp [A']; linarith
          · have h2 : (2 : ℝ) ≤ (Sb.card : ℝ) := by exact_mod_cast (show 2 ≤ Sb.card by omega)
            have hsumSb : ∑ v ∈ Sb, b v ≤ A - b w₀ := by
              have h1' : ∑ v ∈ Sb, b v ≤ ∑ v ∈ U', b v :=
                Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  fun x hx _ ↦ hb x (mem_of_mem_erase hx)
              have h2' := Finset.add_sum_erase U b hw₀_mem
              linarith [hsum]
            have hsp : ∑ v ∈ Sb, (b v - A') = (∑ v ∈ Sb, b v) - (Sb.card : ℝ) * A' := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            rw [hsp]
            have hmul : 2 * A' ≤ (Sb.card : ℝ) * A' := mul_le_mul_of_nonneg_right h2 hA'_nonneg
            have hdom0 := hdom w₀ hw₀_mem
            dsimp [A'] at hmul ⊢
            linarith
      -- Interpolate da between da_min and da_max, then top up to row sum b w₀ and col sum a w₀!
      let S_min := ∑ v ∈ U', da_min v
      let S_max := ∑ v ∈ U', da_max v
      let target_da := max S_min (∑ v ∈ U', d v - a w₀)
      let span := S_max - S_min
      let t_da : ℝ := if span = 0 then 0 else (target_da - S_min) / span
      have hspan_nonneg : 0 ≤ span := sub_nonneg.mpr (Finset.sum_le_sum hda_le)
      have htarget_bounds : S_min ≤ target_da ∧ target_da ≤ S_max ∧ target_da ≤ b w₀ := by
        refine ⟨le_max_left _ _, max_le (by linarith) (by linarith), max_le hda_min_sum (by linarith)⟩
      have ht_da_01 : 0 ≤ t_da ∧ t_da ≤ 1 := by
        dsimp [t_da]
        split_ifs with hsp0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hsp_pos : 0 < span := lt_of_le_of_ne hspan_nonneg (Ne.symm hsp0)
          exact ⟨div_nonneg (by linarith [htarget_bounds.1]) hsp_pos.le,
            (div_le_one hsp_pos).mpr (by dsimp [span]; linarith [htarget_bounds.2.1])⟩
      let da : α → ℝ := fun v ↦ da_min v + t_da * (da_max v - da_min v)
      let db : α → ℝ := fun v ↦ d v - da v
      have hsum_da : ∑ v ∈ U', da v = target_da := by
        dsimp [da]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        change S_min + t_da * span = target_da
        dsimp [t_da]
        split_ifs with hsp0
        · have : target_da = S_min := by dsimp [span] at hsp0; linarith [htarget_bounds.1, htarget_bounds.2.1]
          linarith
        · rw [div_mul_cancel₀ _ hsp0]; ring
      have hsum_db_le : ∑ v ∈ U', db v ≤ a w₀ := by
        dsimp [db]
        rw [Finset.sum_sub_distrib, hsum_da]
        have : ∑ v ∈ U', d v - a w₀ ≤ target_da := le_max_right _ _
        linarith
      -- Top up da → row_w₀ (sum = b w₀, ≤ a v) and db → col_w₀ (sum = a w₀, ≤ b v)
      let slack_a := (∑ v ∈ U', a v) - target_da
      let sa : ℝ := if slack_a = 0 then 0 else (b w₀ - target_da) / slack_a
      let row_w₀ : α → ℝ := fun v ↦ da v + sa * (a v - da v)
      let sum_db := ∑ v ∈ U', db v
      let slack_b := (∑ v ∈ U', b v) - sum_db
      let sb : ℝ := if slack_b = 0 then 0 else (a w₀ - sum_db) / slack_b
      let col_w₀ : α → ℝ := fun v ↦ db v + sb * (b v - db v)
      have hda_le_a : ∀ v ∈ U', 0 ≤ da v ∧ da v ≤ a v := by
        intro v hv
        have h1 := hda_le v hv
        have h2 : da_max v ≤ a v := min_le_left _ _
        have h3 : 0 ≤ da_min v := le_max_left _ _
        dsimp [da]
        exact ⟨by nlinarith [ht_da_01.1], by nlinarith [ht_da_01.2]⟩
      have hdb_le_b : ∀ v ∈ U', 0 ≤ db v ∧ db v ≤ b v := by
        intro v hv
        have h1 := hda_le v hv
        have hlow : d v - b v ≤ da_min v := le_max_right _ _
        have hhigh : da_max v ≤ d v := min_le_right _ _
        dsimp [db, da]
        exact ⟨by nlinarith [ht_da_01.2], by nlinarith [ht_da_01.1]⟩
      have hsa_01 : 0 ≤ sa ∧ sa ≤ 1 := by
        have hsum_aU' : ∑ v ∈ U', a v = A - a w₀ := by
          have := Finset.add_sum_erase U a hw₀_mem; dsimp [A]; linarith
        have hbw_le : b w₀ ≤ ∑ v ∈ U', a v := by
          rw [hsum_aU']; have := hdom w₀ hw₀_mem; linarith
        dsimp [sa]
        split_ifs with hsl0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hsl_pos : 0 < slack_a := by
            have hsl_nn : 0 ≤ slack_a := by dsimp [slack_a]; linarith [htarget_bounds.2.2]
            exact lt_of_le_of_ne hsl_nn (Ne.symm hsl0)
          exact ⟨div_nonneg (by linarith [htarget_bounds.2.2]) hsl_pos.le,
            (div_le_one hsl_pos).mpr (by dsimp [slack_a]; linarith)⟩
      have hsb_01 : 0 ≤ sb ∧ sb ≤ 1 := by
        have hsum_bU' : ∑ v ∈ U', b v = A - b w₀ := by
          have := Finset.add_sum_erase U b hw₀_mem; linarith [hsum]
        have haw_le : a w₀ ≤ ∑ v ∈ U', b v := by
          rw [hsum_bU']; have := hdom w₀ hw₀_mem; linarith
        dsimp [sb]
        split_ifs with hsl0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hsl_pos : 0 < slack_b := by
            have hsl_nn : 0 ≤ slack_b := by dsimp [slack_b]; linarith [hsum_db_le]
            exact lt_of_le_of_ne hsl_nn (Ne.symm hsl0)
          exact ⟨div_nonneg (by linarith [hsum_db_le]) hsl_pos.le,
            (div_le_one hsl_pos).mpr (by dsimp [slack_b]; linarith)⟩
      have hrow_bounds : ∀ v ∈ U', 0 ≤ row_w₀ v ∧ row_w₀ v ≤ a v := by
        intro v hv
        obtain ⟨h1, h2⟩ := hda_le_a v hv
        dsimp [row_w₀]
        exact ⟨by nlinarith [hsa_01.1], by nlinarith [hsa_01.2]⟩
      have hcol_bounds : ∀ v ∈ U', 0 ≤ col_w₀ v ∧ col_w₀ v ≤ b v := by
        intro v hv
        obtain ⟨h1, h2⟩ := hdb_le_b v hv
        dsimp [col_w₀]
        exact ⟨by nlinarith [hsb_01.1], by nlinarith [hsb_01.2]⟩
      have hrow_sum : ∑ v ∈ U', row_w₀ v = b w₀ := by
        dsimp [row_w₀]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_da]
        change target_da + sa * slack_a = b w₀
        dsimp [sa]
        split_ifs with hsl0
        · have hsum_aU' : ∑ v ∈ U', a v = A - a w₀ := by
            have := Finset.add_sum_erase U a hw₀_mem; dsimp [A]; linarith
          have hbw_le : b w₀ ≤ ∑ v ∈ U', a v := by
            rw [hsum_aU']; have := hdom w₀ hw₀_mem; linarith
          dsimp [slack_a] at hsl0
          linarith [htarget_bounds.2.2]
        · rw [div_mul_cancel₀ _ hsl0]; ring
      have hcol_sum : ∑ v ∈ U', col_w₀ v = a w₀ := by
        dsimp only [col_w₀]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib (s := U') (f := b) (g := db)]
        change sum_db + sb * slack_b = a w₀
        dsimp [sb]
        split_ifs with hsl0
        · have hsum_bU' : ∑ v ∈ U', b v = A - b w₀ := by
            have := Finset.add_sum_erase U b hw₀_mem; linarith [hsum]
          have haw_le : a w₀ ≤ ∑ v ∈ U', b v := by
            rw [hsum_bU']; have := hdom w₀ hw₀_mem; linarith
          dsimp [slack_b] at hsl0
          linarith [hsum_db_le]
        · rw [div_mul_cancel₀ _ hsl0]; ring
      -- Recurse on U' with residual vectors a'(v) = a v - row_w₀ v and b'(v) = b v - col_w₀ v!
      let a' : α → ℝ := fun v ↦ a v - row_w₀ v
      let b' : α → ℝ := fun v ↦ b v - col_w₀ v
      have hsum_a' : ∑ v ∈ U', a' v = A' := by
        dsimp [a', A']
        rw [Finset.sum_sub_distrib, hrow_sum]
        have := Finset.add_sum_erase U a hw₀_mem
        dsimp [A]; linarith
      have hsum_b' : ∑ v ∈ U', b' v = A' := by
        dsimp [b', A']
        rw [Finset.sum_sub_distrib, hcol_sum]
        have := Finset.add_sum_erase U b hw₀_mem
        linarith [hsum]
      obtain ⟨ν', hν'_nn, hν'_diag, hν'_row, hν'_col⟩ := ih U' hU'_card a' b'
        (fun v hv ↦ sub_nonneg.mpr (hrow_bounds v hv).2)
        (fun v hv ↦ sub_nonneg.mpr (hcol_bounds v hv).2)
        (hsum_a'.trans hsum_b'.symm)
        (fun v hv ↦ by
          rw [hsum_a']
          have hge_da : da v ≤ row_w₀ v := by
            dsimp [row_w₀]; nlinarith [hsa_01.1, (hda_le_a v hv).2]
          have hge_db : db v ≤ col_w₀ v := by
            dsimp [col_w₀]; nlinarith [hsb_01.1, (hdb_le_b v hv).2]
          have hd_le : a v + b v - A' ≤ da v + db v := by
            have : da v + db v = d v := by dsimp [db]; ring
            rw [this]; exact le_max_right _ _
          dsimp [a', b']
          linarith)
      let ν : α → α → ℝ := fun u v ↦
        if u = w₀ then (if v ∈ U' then row_w₀ v else 0)
        else if v = w₀ then (if u ∈ U' then col_w₀ u else 0)
        else if u ∈ U' ∧ v ∈ U' then ν' u v else 0
      refine ⟨ν, ?_, ?_, ?_, ?_⟩
      · intro u v
        dsimp [ν]
        split_ifs with h1 h2 h3 h4 h5
        · exact (hrow_bounds v h2).1
        · exact le_rfl
        · exact (hcol_bounds u h4).1
        · exact le_rfl
        · exact hν'_nn u v
        · exact le_rfl
      · intro u
        dsimp [ν]
        by_cases hu : u = w₀
        · subst hu; simp [U']
        · simp [hu, hν'_diag u]
      · intro u hu
        rw [← Finset.add_sum_erase U (fun v ↦ ν u v) hw₀_mem]
        by_cases hu0 : u = w₀
        · subst hu0
          have h0 : ν u u = 0 := by simp [ν, U']
          rw [h0, zero_add]
          have hrest : ∑ v ∈ U', ν u v = ∑ v ∈ U', row_w₀ v := by
            refine Finset.sum_congr rfl fun v hv ↦ by simp [ν, hv]
          rw [hrest, hrow_sum]
        · have hu' : u ∈ U' := mem_erase.mpr ⟨hu0, hu⟩
          have hw : ν u w₀ = col_w₀ u := by simp [ν, hu0, hu']
          have hrest : ∑ v ∈ U', ν u v = ∑ v ∈ U', ν' u v := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv0 : v ≠ w₀ := (mem_erase.mp hv).1
            simp [ν, hu0, hv0, hu', hv]
          rw [hw, hrest, hν'_row u hu']
          dsimp [b']; ring
      · intro v hv
        rw [← Finset.add_sum_erase U (fun u ↦ ν u v) hw₀_mem]
        by_cases hv0 : v = w₀
        · subst hv0
          have h0 : ν v v = 0 := by simp [ν, U']
          rw [h0, zero_add]
          have hrest : ∑ u ∈ U', ν u v = ∑ u ∈ U', col_w₀ u := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu0 : u ≠ v := (mem_erase.mp hu).1
            simp [ν, hu0, hu]
          rw [hrest, hcol_sum]
        · have hv' : v ∈ U' := mem_erase.mpr ⟨hv0, hv⟩
          have hw : ν w₀ v = row_w₀ v := by simp [ν, hv']
          have hrest : ∑ u ∈ U', ν u v = ∑ u ∈ U', ν' u v := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu0 : u ≠ w₀ := (mem_erase.mp hu).1
            simp [ν, hu0, hv0, hu, hv']
          rw [hw, hrest, hν'_col v hv']
          dsimp [a']; ring

/-- **Unified `X`-Saturating Off-Diagonal Fractional Matching Theorem (`claim:matching` L576 &
`claim:matching-rho` L818)**:
On the auxiliary bipartite graph $H = (X, Y, (X \times Y) \setminus \{u_0 u_1 : u \in U\})$ with
$X = \{v_0 : v \in U\} \cup \{\zeta\}$ and $Y = \{u_1 : u \in U\}$, whenever non-negative vertex
capacities `τX : α → ℝ`, `τZeta : ℝ`, `τY : α → ℝ` satisfy the two Hall inequalities:
1. `(∑ v ∈ U, τX v) + τZeta ≤ ∑ u ∈ U, τY u`, and
2. `∀ v ∈ U, τX v ≤ (∑ u ∈ U, τY u) - τY v`,
there exist non-negative edge weights `ν : α → α → ℝ` (`ν_u(v)` on `v_0 u_1`, with `ν_u(u) = 0`)
and `νZeta : α → ℝ` (`ν_u(ζ)` on `ζ u_1`) saturating `X` and respecting `Y` capacities. -/
theorem exists_off_diag_fractional_matching {α : Type*} [DecidableEq α] (U : Finset α)
    (τX τY : α → ℝ) (τZeta : ℝ)
    (hX_nn : ∀ v ∈ U, 0 ≤ τX v)
    (hY_nn : ∀ u ∈ U, 0 ≤ τY u)
    (hZ_nn : 0 ≤ τZeta)
    (hTot : (∑ v ∈ U, τX v) + τZeta ≤ ∑ u ∈ U, τY u)
    (hSingle : ∀ v ∈ U, τX v ≤ (∑ u ∈ U, τY u) - τY v) :
    ∃ (ν : α → α → ℝ) (νZeta : α → ℝ),
      (∀ u v, 0 ≤ ν u v) ∧
      (∀ u, 0 ≤ νZeta u) ∧
      (∀ u, ν u u = 0) ∧
      (∀ u ∈ U, (∑ v ∈ U, ν u v) + νZeta u ≤ τY u) ∧
      (∀ v ∈ U, ∑ u ∈ U, ν u v = τX v) ∧
      (∑ u ∈ U, νZeta u = τZeta) := by
  set A := ∑ v ∈ U, τX v
  set B := ∑ u ∈ U, τY u
  have hA_nn : 0 ≤ A := Finset.sum_nonneg hX_nn
  have hAB : A ≤ B := by linarith
  -- Cap τY u at c u = min (τY u) (A - τX u) ≥ 0; verify C = ∑ c u ≥ A in 3 cases (0, 1, ≥2 capped)
  let c : α → ℝ := fun u ↦ min (τY u) (A - τX u)
  have hc_nn : ∀ u ∈ U, 0 ≤ c u := by
    intro u hu
    refine le_min (hY_nn u hu) (sub_nonneg.mpr ?_)
    exact Finset.single_le_sum hX_nn hu
  set C := ∑ u ∈ U, c u
  have hCA : A ≤ C := by
    let S := U.filter (fun u ↦ A - τX u < τY u)
    have hsplit : C = (∑ u ∈ S, (A - τX u)) + ∑ u ∈ U.filter (fun u ↦ ¬ A - τX u < τY u), τY u := by
      dsimp [C]
      rw [← Finset.sum_filter_add_sum_filter_not U (fun u ↦ A - τX u < τY u)]
      congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ min_eq_right (mem_filter.mp hu).2.le
      · refine Finset.sum_congr rfl fun u hu ↦ min_eq_left (not_lt.mp (mem_filter.mp hu).2)
    rw [hsplit]
    by_cases hS0 : S.card = 0
    · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
      have hSc_eq : U.filter (fun u ↦ ¬ A - τX u < τY u) = U := by
        ext u
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hu hlt
        have : u ∈ S := mem_filter.mpr ⟨hu, hlt⟩
        simp [hS_emp] at this
      rw [hS_emp, sum_empty, zero_add, hSc_eq]
      exact hAB
    · by_cases hS1 : S.card = 1
      · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hS1
        have hv₀_U : v₀ ∈ U := (mem_filter.mp (show v₀ ∈ S by rw [hv₀_eq]; simp)).1
        have hSc_eq : U.filter (fun u ↦ ¬ A - τX u < τY u) = U.erase v₀ := by
          ext u
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hu, hnot⟩
            refine ⟨fun hEq ↦ ?_, hu⟩
            subst hEq
            have : u ∈ S := by rw [hv₀_eq]; simp
            exact hnot (mem_filter.mp this).2
          · rintro ⟨hne, hu⟩
            refine ⟨hu, fun hlt ↦ ?_⟩
            have : u ∈ S := mem_filter.mpr ⟨hu, hlt⟩
            rw [hv₀_eq, mem_singleton] at this
            exact hne this
        rw [hv₀_eq, sum_singleton, hSc_eq]
        have her := Finset.add_sum_erase U τY hv₀_U
        have hsing := hSingle v₀ hv₀_U
        dsimp [B] at her hsing
        linarith
      · have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 2 ≤ S.card by omega)
        have hrest_nn : 0 ≤ ∑ u ∈ U.filter (fun u ↦ ¬ A - τX u < τY u), τY u :=
          Finset.sum_nonneg fun u hu ↦ hY_nn u (mem_filter.mp hu).1
        have hsumS : ∑ u ∈ S, (A - τX u) = (S.card : ℝ) * A - ∑ u ∈ S, τX u := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hsubA : ∑ u ∈ S, τX u ≤ A :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ ↦ hX_nn u hu
        have hmulA : 2 * A ≤ (S.card : ℝ) * A := mul_le_mul_of_nonneg_right hS2 hA_nn
        linarith
  -- Scale c down to bTilde u = (A / C) * c u so ∑ bTilde = A and τX w + bTilde w ≤ A
  let bTilde : α → ℝ := fun u ↦ if C = 0 then 0 else (A / C) * c u
  have hbT_nn : ∀ u ∈ U, 0 ≤ bTilde u := by
    intro u hu
    dsimp [bTilde]
    split_ifs with hC0
    · exact le_rfl
    · have hC_pos : 0 < C := lt_of_le_of_ne (hA_nn.trans hCA) (Ne.symm hC0)
      exact mul_nonneg (div_nonneg hA_nn hC_pos.le) (hc_nn u hu)
  have hbT_le_c : ∀ u ∈ U, bTilde u ≤ c u := by
    intro u hu
    dsimp [bTilde]
    split_ifs with hC0
    · exact hc_nn u hu
    · have hC_pos : 0 < C := lt_of_le_of_ne (hA_nn.trans hCA) (Ne.symm hC0)
      have hdiv1 : A / C ≤ 1 := (div_le_one hC_pos).mpr hCA
      nlinarith [hc_nn u hu]
  have hbT_sum : ∑ u ∈ U, bTilde u = A := by
    dsimp [bTilde]
    split_ifs with hC0
    · simp only [sum_const_zero]
      linarith
    · simp_rw [← Finset.mul_sum]
      change (A / C) * C = A
      exact div_mul_cancel₀ A hC0
  obtain ⟨ν, hν_nn, hν_diag, hν_row, hν_col⟩ := exists_zero_diag_matrix U.card U rfl τX bTilde
    hX_nn hbT_nn hbT_sum.symm
    (fun w hw ↦ by
      have h1 := hbT_le_c w hw
      have h2 : c w ≤ A - τX w := min_le_right _ _
      dsimp [A] at h2 ⊢
      linarith)
  -- Distribute τZeta across remaining Y-slack (τY u - bTilde u) whose sum is B - A ≥ τZeta!
  let νZeta : α → ℝ := fun u ↦
    if u ∈ U then (if B - A = 0 then 0 else τZeta * ((τY u - bTilde u) / (B - A))) else 0
  have hslack_nn : ∀ u ∈ U, 0 ≤ τY u - bTilde u := fun u hu ↦
    sub_nonneg.mpr ((hbT_le_c u hu).trans (min_le_left _ _))
  refine ⟨ν, νZeta, hν_nn, ?_, hν_diag, ?_, hν_col, ?_⟩
  · intro u
    dsimp [νZeta]
    split_ifs with hu hBA0
    · exact le_rfl
    · have hBA_pos : 0 < B - A := lt_of_le_of_ne (by linarith) (Ne.symm hBA0)
      exact mul_nonneg hZ_nn (div_nonneg (hslack_nn u hu) hBA_pos.le)
    · exact le_rfl
  · intro u hu
    rw [hν_row u hu]
    dsimp [νZeta]
    simp only [hu, ↓reduceIte]
    split_ifs with hBA0
    · linarith [hslack_nn u hu]
    · have hBA_pos : 0 < B - A := lt_of_le_of_ne (by linarith) (Ne.symm hBA0)
      have hle1 : τZeta / (B - A) ≤ 1 := (div_le_one hBA_pos).mpr (by linarith)
      have : τZeta * ((τY u - bTilde u) / (B - A)) = (τZeta / (B - A)) * (τY u - bTilde u) := by ring
      rw [this]
      nlinarith [hslack_nn u hu]
  · have hEqU : ∑ u ∈ U, νZeta u =
        ∑ u ∈ U, (if B - A = 0 then 0 else τZeta * ((τY u - bTilde u) / (B - A))) :=
      Finset.sum_congr rfl fun u hu ↦ by simp [νZeta, hu]
    rw [hEqU]
    split_ifs with hBA0
    · simp only [sum_const_zero]
      linarith
    · simp_rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, hbT_sum]
      change τZeta * ((B - A) / (B - A)) = τZeta
      rw [div_self hBA0, mul_one]

end ZeroDiagMatchingAndBudgets


end Erdos76
