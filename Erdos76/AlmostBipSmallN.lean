module

public import Erdos76.AlmostBipartite
public import Erdos76.Lemma1Soundness

/-!
# Small-$n$ Almost-Bipartite Induction ($18 \to 19 \to 20 \to 21 \to 22$)

Sharpens the Section 4 almost-bipartite induction of Gruslys and Letzter (`arXiv:2008.05311`)
for defect $k \le 2$, bridging $L_{18}$ ($n = 18$) directly to $n = 22$ with `0` `sorry`s and
`0` `native_decide`:

1. **`hasCoverKProperty_of_witness`**: Sufficient degree/disjointness criterion for `HasCoverKProperty`
   at $k \in \{0, 1, 2\}$ (satisfied by `658 / 658` templates of $L_{18}$).
2. **`hasCoverKProperty_of_close_two`**: Analytical proof of `HasCoverKProperty` for all
   $19 \le n \le 21$ whenever $\operatorname{pack}(H) \le n(n - 1)/4$ and $H^c$ is $2$-close to
   bipartite.
3. **`lem_almost_bip_step_of_cover`**: Unified inductive step $n \to n + 1$ for $18 \le n \le 21$
   preserving `IsCloseToBipartite _ 2` (since $8(k + m) \le n + 1 \le 22 \implies k + m \le 2$).
4. **`chain_lift_18_to_22`**: Lifts `HasCoverKProperty` on `seq 18` (or `(seq 18)ᶜ`) across
   $18 \to 19 \to 20 \to 21 \to 22$ to `IsCloseToBipartite (seq 22) 2 ∨ IsCloseToBipartite (seq 22)ᶜ 2`.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

section SmallNCoverAndStep

private lemma fpack_compl_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    fpack Gᶜ = fpack G := by
  unfold fpack; rw [compl_compl, add_comm]

private lemma sub_four_le_allow1 {c x k₁ k₂ k f : ℕ}
    (hc : x - 4 ≤ c) (hf : f ≤ x - 4 - k₁) (hk_eq : k₁ + k₂ = k) (hk2 : k ≤ 2) (hx : 7 ≤ x) :
    c - (x - 4) ≤ c - k₁ - f := by omega

private lemma sub_four_le_allow2 {c x k₁ k₂ k f : ℕ}
    (hc : x - 4 ≤ c) (hf : f ≤ x - 4 - k₂) (hk_eq : k₁ + k₂ = k) (hk2 : k ≤ 2) (hx : 7 ≤ x) :
    c - (x - 4) ≤ c - k₂ - f := by omega

private lemma sub_four_le_red1 {c g k₁ k₂ k x : ℕ}
    (htot : g + k₁ = c) (hk_eq : k₁ + k₂ = k) (hk2 : k ≤ 2) (hx : 7 ≤ x) :
    c - (x - 4) ≤ g := by omega

private lemma sub_four_le_red2 {c g k₁ k₂ k x : ℕ}
    (htot : g + k₂ = c) (hk_eq : k₁ + k₂ = k) (hk2 : k ≤ 2) (hx : 7 ≤ x) :
    c - (x - 4) ≤ g := by omega

private lemma sub_four_le_of_sum1 {c g b₁ b₂ k m x₂ x : ℕ}
    (htot : g + b₁ = c) (hb : b₁ + b₂ = k + m) (hm : m + k ≤ x₂ - 4) (hx : x₂ ≤ x) :
    c - (x - 4) ≤ g := by omega

private lemma sub_four_le_of_sum2 {c g b₁ b₂ k m x₂ x : ℕ}
    (htot : g + b₂ = c) (hb : b₁ + b₂ = k + m) (hm : m + k ≤ x₂ - 4) (hx : x₂ ≤ x) :
    c - (x - 4) ≤ g := by omega

private lemma arith_cap1 {n x₁ x₂ k₁ k₂ k m : ℕ}
    (hn19 : 19 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁) (hk_eq : k₁ + k₂ = k) (hk2 : k ≤ 2)
    (hineq : 8 * (x₁ - 4 - k₁) + 12 * m + (x₁ - x₂) ^ 2 ≤ n + 4 * k) : False := by
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

private lemma arith_cap2 {n x₁ x₂ k₁ k₂ k m : ℕ}
    (hn19 : 19 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁) (hk_eq : k₁ + k₂ = k) (hk2 : k ≤ 2) (hk1 : k₁ ≠ 0)
    (hineq : 8 * (x₂ - 4 - k₂) + 12 * m + (x₁ - x₂) ^ 2 ≤ n + 4 * k) : False := by
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

private lemma arith_both_unsat {n x₁ x₂ t : ℕ}
    (hn19 : 19 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁) (ht : n ≤ 2 * t + 12)
    (hineq : 8 * t + (x₁ - x₂) ^ 2 ≤ n + 8) : False := by
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

private lemma arith_one_m1 {n x₁ x₂ : ℕ}
    (hn19 : 19 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁)
    (hineq : 4 * x₂ + (x₁ - x₂) ^ 2 ≤ n + 16) : False := by
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

private lemma arith_one_subA {n x₁ x₂ k : ℕ}
    (hn19 : 19 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁) (hk2 : k ≤ 2)
    (hineq : 4 * x₂ + (x₁ - x₂) ^ 2 ≤ n + 4 * k + 4) : False := by
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

private lemma arith_one_subB {n x₁ x₂ k : ℕ}
    (hn19 : 19 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁) (hk2 : k ≤ 2)
    (hineq : 4 * x₂ + (x₁ - x₂) ^ 2 ≤ n + 4 * k) : False := by
  rcases (show n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

private lemma arith_full_matching {n x₁ x₂ k₁ k₂ k m f₁r f₂r f₁ f₂ : ℕ}
    (hn18 : 18 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁) (hk_eq : k₁ + k₂ = k) (hk2 : k ≤ 2)
    (hf₁_lb : x₁ ≤ 2 * f₁r + m + k₁ + 3)
    (hf₂_lb : x₂ ≤ 2 * f₂r + m + k₂ + 2)
    (hp₁ : k₁ = 0 → m = 0 → x₁ = 10 → f₁r = 4)
    (hp₂ : k₂ = 0 → m = 0 → x₂ = 9 → f₂r = 4)
    (hf₁_c : f₁ = f₁r ∨ f₁ = x₁ - 4 - k₁)
    (hf₂_c : f₂ = f₂r ∨ f₂ = x₂ - 4 - k₂)
    (hineq : 2 * (x₁ * (x₁ - 1)) + 2 * (x₂ * (x₂ - 1)) + 8 * k + 12 * m + 8 * (f₁ + f₂) ≤
      n * (n + 1)) : False := by
  rcases (show n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 9 ∨ x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hf₁_c with rfl | rfl <;>
  rcases hf₂_c with rfl | rfl <;>
  omega

private lemma arith_m_small {n x₁ x₂ k m : ℕ}
    (hn18 : 18 ≤ n) (hn21 : n ≤ 21) (hsum : x₁ + x₂ = n)
    (h7 : 7 ≤ x₂) (hle : x₂ ≤ x₁) (hk2 : k ≤ 2) (hgt : x₂ - 4 < m + k)
    (hineq : 2 * (x₁ * (x₁ - 1)) + 2 * (x₂ * (x₂ - 1)) + 8 * k + 12 * m ≤ n * (n + 1)) :
    False := by
  rcases (show n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₂ = 7 ∨ x₂ = 8 ∨ x₂ = 9 ∨ x₂ = 10 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show x₁ = 9 ∨ x₁ = 10 ∨ x₁ = 11 ∨ x₁ = 12 ∨ x₁ = 13 ∨ x₁ = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Packaged `CoverK` + balanced part-size property on `H : SimpleGraph V` with respect to
bipartition `(X₁, univ \ X₁)` and intra-part blue defect `bipartiteCutDefect Hᶜ X₁ ≤ 2`. -/
def HasCoverKProperty {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X₁ : Finset V) : Prop :=
  7 ≤ (Finset.univ \ X₁).card ∧
  (Finset.univ \ X₁).card ≤ X₁.card ∧
  bipartiteCutDefect Hᶜ X₁ ≤ 2 ∧
  ∀ M : Finset (Sym2 V), IsCrossMatching X₁ (Finset.univ \ X₁) M →
    ∃ P_B : Finset (Finset V),
      IsTrianglePacking Hᶜ P_B ∧
      (∀ T ∈ P_B, ∀ e ∈ triangleEdges T, e ∉ M) ∧
      P_B.card = bipartiteCutDefect Hᶜ X₁

/-- `HasCoverKProperty` is invariant under graph isomorphism `(φ : V ≃ W)`. -/
lemma hasCoverKProperty_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {H₁ : SimpleGraph V} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W} [DecidableRel H₂.Adj]
    (φ : V ≃ W) (hφ : ∀ x y : V, H₁.Adj x y ↔ H₂.Adj (φ x) (φ y))
    {X₂ : Finset W} (hcov : HasCoverKProperty H₂ X₂) :
    HasCoverKProperty H₁ (X₂.preimage φ φ.injective.injOn) := by
  classical
  rcases hcov with ⟨h7, hle, hk2, hM_cov⟩
  let X₁ : Finset V := X₂.preimage φ φ.injective.injOn
  have hmap_X₁ : X₁.map φ.toEmbedding = X₂ := by
    ext w
    simp only [X₁, mem_map, Function.Embedding.coeFn_mk, mem_preimage]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ ⟨φ.symm w, by simpa using hw, φ.apply_symm_apply w⟩⟩
  have hmap_compl : (Finset.univ \ X₁).map φ.toEmbedding = Finset.univ \ X₂ := by
    ext w
    simp only [X₁, mem_map, Function.Embedding.coeFn_mk, mem_sdiff, mem_univ, true_and, mem_preimage]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ ⟨φ.symm w, by simpa using hw, φ.apply_symm_apply w⟩⟩
  have hcard_X₁ : X₁.card = X₂.card := by rw [← hmap_X₁, card_map]
  have hcard_Y₁ : (Finset.univ \ X₁).card = (Finset.univ \ X₂).card := by rw [← hmap_compl, card_map]
  have hadj_c : ∀ x y : V, H₁ᶜ.Adj x y ↔ H₂ᶜ.Adj (φ x) (φ y) := by
    intro x y
    simp only [compl_adj, ne_eq, φ.injective.eq_iff, hφ x y]
  let symEmb : Sym2 V ↪ Sym2 W := ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  have hdef_eq : bipartiteCutDefect H₁ᶜ X₁ = bipartiteCutDefect H₂ᶜ X₂ := by
    rw [bipartiteCutDefect_eq_add_graphEdgesIn, bipartiteCutDefect_eq_add_graphEdgesIn]
    have hbij : ∀ (S₁ : Finset V) (S₂ : Finset W), S₁.map φ.toEmbedding = S₂ →
        (graphEdgesIn H₁ᶜ S₁).card = (graphEdgesIn H₂ᶜ S₂).card := by
      intro S₁ S₂ hS
      rw [← hS]
      refine Finset.card_bij (fun e _ ↦ symEmb e) ?_ (fun _ _ _ _ h ↦ symEmb.injective h) ?_
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hm := mem_inter.mp he
          have hin := mem_intraEdges_iff.mp hm.2
          exact mem_inter.mpr ⟨mem_edgeFinset.mpr ((hadj_c x y).mp (mem_edgeFinset.mp hm.1)),
            mem_intraEdges_iff.mpr ⟨φ.injective.ne hin.1,
              mem_map_of_mem _ hin.2.1, mem_map_of_mem _ hin.2.2⟩⟩
      · intro e₂ he₂
        induction e₂ using Sym2.ind with
        | _ w₁ w₂ =>
          have hm := mem_inter.mp he₂
          have hin := mem_intraEdges_iff.mp hm.2
          obtain ⟨x, hx, rfl⟩ := mem_map.mp hin.2.1
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hin.2.2
          have hxy : x ≠ y := fun h ↦ hin.1 (congrArg φ h)
          exact ⟨s(x, y), mem_inter.mpr ⟨mem_edgeFinset.mpr ((hadj_c x y).mpr (mem_edgeFinset.mp hm.1)),
            mem_intraEdges_iff.mpr ⟨hxy, hx, hy⟩⟩, rfl⟩
    rw [hbij X₁ X₂ hmap_X₁, hbij (Finset.univ \ X₁) (Finset.univ \ X₂) hmap_compl]
  refine ⟨by rw [hcard_Y₁]; exact h7, by rw [hcard_Y₁, hcard_X₁]; exact hle,
    hdef_eq ▸ hk2, fun M₁ hM₁ ↦ ?_⟩
  let M₂ : Finset (Sym2 W) := M₁.map symEmb
  have hM₂ : IsCrossMatching X₂ (Finset.univ \ X₂) M₂ := by
    refine ⟨?_, ?_⟩
    · intro e₂ he₂
      obtain ⟨e₁, he₁, rfl⟩ := mem_map.mp he₂
      induction e₁ using Sym2.ind with
      | _ x y =>
        rw [← hmap_compl, ← hmap_X₁]
        have hcr := (mem_crossEdges_iff disjoint_sdiff_self_right).mp (hM₁.1 he₁)
        refine (mem_crossEdges_iff (by rw [hmap_X₁, hmap_compl]; exact disjoint_sdiff_self_right)).mpr ?_
        exact hcr.elim
          (fun h ↦ Or.inl ⟨mem_map_of_mem _ h.1, mem_map_of_mem _ h.2⟩)
          (fun h ↦ Or.inr ⟨mem_map_of_mem _ h.1, mem_map_of_mem _ h.2⟩)
    · intro f₁ hf₁ f₂ hf₂ hne w ⟨hw₁, hw₂⟩
      obtain ⟨e₁, he₁, rfl⟩ := mem_map.mp hf₁
      obtain ⟨e₂, he₂, rfl⟩ := mem_map.mp hf₂
      have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg symEmb h)
      let v := φ.symm w
      have hv : ∀ e : Sym2 V, w ∈ symEmb e → v ∈ e := by
        intro e hwe
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hwe with h | h
          · exact Sym2.mem_iff.mpr (Or.inl (by dsimp [v]; rw [h, φ.symm_apply_apply]))
          · exact Sym2.mem_iff.mpr (Or.inr (by dsimp [v]; rw [h, φ.symm_apply_apply]))
      exact hM₁.2 e₁ he₁ e₂ he₂ he_ne v ⟨hv e₁ hw₁, hv e₂ hw₂⟩
  obtain ⟨P₂, hP₂_pack, hP₂_avoid, hP₂_card⟩ := hM_cov M₂ hM₂
  let pullT (T : Finset W) : Finset V := T.map φ.symm.toEmbedding
  let P₁ : Finset (Finset V) := P₂.image pullT
  have hpull_inj : Set.InjOn pullT (P₂ : Set (Finset W)) :=
    fun _ _ _ _ h ↦ Finset.map_injective φ.symm.toEmbedding h
  refine ⟨P₁, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro T₁ hT₁
    obtain ⟨T₂, hT₂, rfl⟩ := mem_image.mp hT₁
    have hcl := hP₂_pack.1 T₂ hT₂
    rw [isNClique_iff]
    refine ⟨?_, by rw [card_map, hcl.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨w₁, hw₁, rfl⟩ := mem_map.mp hx
    obtain ⟨w₂, hw₂, rfl⟩ := mem_map.mp hy
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hxy (congrArg φ.symm h)
    have hadj₂ := hcl.isClique hw₁ hw₂ hw_ne
    exact (hadj_c (φ.symm w₁) (φ.symm w₂)).mpr (by simpa using hadj₂)
  · intro A₁ hA₁ B₁ hB₁ hne
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hA₁
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hB₁
    have hAB_ne : A₂ ≠ B₂ := fun h ↦ hne (congrArg pullT h)
    have hEq : pullT A₂ ∩ pullT B₂ = (A₂ ∩ B₂).map φ.symm.toEmbedding :=
      (Finset.map_inter A₂ B₂).symm
    rw [hEq, card_map]
    exact hP₂_pack.2 hA₂ hB₂ hAB_ne
  · intro T₁ hT₁ e₁ he₁ hm₁
    obtain ⟨T₂, hT₂, rfl⟩ := mem_image.mp hT₁
    induction e₁ using Sym2.ind with
    | _ x y =>
      have hte := mem_triangleEdges_iff.mp he₁
      obtain ⟨w₁, hw₁, hx_eq⟩ := mem_map.mp hte.2.1
      obtain ⟨w₂, hw₂, hy_eq⟩ := mem_map.mp hte.2.2
      have hφx : φ x = w₁ := by dsimp at hx_eq; rw [← hx_eq, φ.apply_symm_apply]
      have hφy : φ y = w₂ := by dsimp at hy_eq; rw [← hy_eq, φ.apply_symm_apply]
      have hw_ne : w₁ ≠ w₂ := by rw [← hφx, ← hφy]; exact φ.injective.ne hte.1
      have he₂_T : s(w₁, w₂) ∈ triangleEdges T₂ :=
        mem_triangleEdges_iff.mpr ⟨hw_ne, hw₁, hw₂⟩
      have he₂_M : s(w₁, w₂) ∈ M₂ := by
        rw [← hφx, ← hφy]
        exact mem_map_of_mem symEmb hm₁
      exact hP₂_avoid T₂ hT₂ s(w₁, w₂) he₂_T he₂_M
  · rw [Finset.card_image_of_injOn hpull_inj, hP₂_card, hdef_eq]

/-- Helper picking a common neighbor in `S` avoiding `M`-partners of `u` and `v`. -/
private lemma exists_common_avoiding_matching {V : Type*} [Fintype V] [DecidableEq V]
    {X₁ : Finset V} {M : Finset (Sym2 V)} (hM : IsCrossMatching X₁ (Finset.univ \ X₁) M)
    (u v : V) {S : Finset V} (hS : 3 ≤ S.card) :
    ∃ z ∈ S, s(u, z) ∉ M ∧ s(v, z) ∉ M := by
  classical
  have hMu : (S.filter (fun z ↦ s(u, z) ∈ M)).card ≤ 1 :=
    isCrossMatching_partner_card_le_one hM u S
  have hMv : (S.filter (fun z ↦ s(v, z) ∈ M)).card ≤ 1 :=
    isCrossMatching_partner_card_le_one hM v S
  let bad := S.filter (fun z ↦ s(u, z) ∈ M) ∪ S.filter (fun z ↦ s(v, z) ∈ M)
  have hbad_sub : bad ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hbad_le : bad.card ≤ 2 := (Finset.card_union_le _ _).trans (Nat.add_le_add hMu hMv)
  have hpos : 0 < (S \ bad).card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hbad_sub
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  have hzs := mem_sdiff.mp hz
  refine ⟨z, hzs.1, ?_, ?_⟩
  · exact fun h ↦ hzs.2 (mem_union_left _ (mem_filter.mpr ⟨hzs.1, h⟩))
  · exact fun h ↦ hzs.2 (mem_union_right _ (mem_filter.mpr ⟨hzs.1, h⟩))

/-- Direct greedy witness criterion for `HasCoverKProperty` at $k \in \{0, 1, 2\}$ (used by the
pure-kernel `L_18` validator across all `658` templates of $L_{18}$). -/
theorem hasCoverKProperty_of_witness {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X₁ : Finset V)
    (h7 : 7 ≤ (Finset.univ \ X₁).card)
    (hle : (Finset.univ \ X₁).card ≤ X₁.card)
    (hwit :
      let X₂ := Finset.univ \ X₁
      let B := graphEdgesIn Hᶜ X₁ ∪ graphEdgesIn Hᶜ X₂
      (B = ∅) ∨
      (∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ B = {s(u₀, v₀)} ∧
        let opp₀ := if u₀ ∈ X₁ then X₂ else X₁
        3 ≤ (opp₀.filter (fun z ↦ Hᶜ.Adj u₀ z ∧ Hᶜ.Adj v₀ z)).card) ∨
      (∃ u₀ v₀ u₁ v₁ : V, u₀ ≠ v₀ ∧ u₁ ≠ v₁ ∧ s(u₀, v₀) ≠ s(u₁, v₁) ∧
        B = {s(u₀, v₀), s(u₁, v₁)} ∧
        let opp₀ := if u₀ ∈ X₁ then X₂ else X₁
        let opp₁ := if u₁ ∈ X₁ then X₂ else X₁
        3 ≤ ((opp₀.filter (fun z ↦ Hᶜ.Adj u₀ z ∧ Hᶜ.Adj v₀ z)) \ {u₁, v₁}).card ∧
        4 ≤ ((opp₁.filter (fun z ↦ Hᶜ.Adj u₁ z ∧ Hᶜ.Adj v₁ z)) \ {u₀, v₀}).card)) :
    HasCoverKProperty H X₁ := by
  classical
  let X₂ := Finset.univ \ X₁
  let B := graphEdgesIn Hᶜ X₁ ∪ graphEdgesIn Hᶜ X₂
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hdisj_B : Disjoint (graphEdgesIn Hᶜ X₁) (graphEdgesIn Hᶜ X₂) :=
    Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges hdisj_X)
  have hB_card : B.card = bipartiteCutDefect Hᶜ X₁ := by
    dsimp only [B, X₂]
    rw [card_union_of_disjoint hdisj_B, ← bipartiteCutDefect_eq_add_graphEdgesIn]
  have hintra_opp : ∀ {u v z : V}, s(u, v) ∈ B →
      z ∈ (if u ∈ X₁ then X₂ else X₁) →
      Hᶜ.Adj u v ∧ z ≠ u ∧ z ≠ v ∧
        ((u ∈ X₁ ∧ v ∈ X₁ ∧ z ∈ X₂) ∨ (u ∈ X₂ ∧ v ∈ X₂ ∧ z ∈ X₁)) := by
    intro u v z huv hz
    rcases mem_union.mp huv with h1 | h2
    · have hm := mem_inter.mp h1
      have hin := mem_intraEdges_iff.mp hm.2
      simp only [hin.2.1, ↓reduceIte] at hz
      exact ⟨mem_edgeFinset.mp hm.1,
        fun h ↦ Finset.disjoint_right.mp hdisj_X hz (h ▸ hin.2.1),
        fun h ↦ Finset.disjoint_right.mp hdisj_X hz (h ▸ hin.2.2),
        Or.inl ⟨hin.2.1, hin.2.2, hz⟩⟩
    · have hm := mem_inter.mp h2
      have hin := mem_intraEdges_iff.mp hm.2
      have hu_not1 : u ∉ X₁ := Finset.disjoint_right.mp hdisj_X hin.2.1
      simp only [hu_not1, ↓reduceIte] at hz
      exact ⟨mem_edgeFinset.mp hm.1,
        fun h ↦ Finset.disjoint_left.mp hdisj_X hz (h ▸ hin.2.1),
        fun h ↦ Finset.disjoint_left.mp hdisj_X hz (h ▸ hin.2.2),
        Or.inr ⟨hin.2.1, hin.2.2, hz⟩⟩
  have hintra_not_M : ∀ {u v : V} {M : Finset (Sym2 V)},
      IsCrossMatching X₁ X₂ M → s(u, v) ∈ B → s(u, v) ∉ M := by
    intro u v M hM huv hm
    have hcr := (mem_crossEdges_iff hdisj_X).mp (hM.1 hm)
    rcases mem_union.mp huv with h1 | h2
    · have hin := mem_intraEdges_iff.mp (mem_inter.mp h1).2
      exact hcr.elim (fun h ↦ Finset.disjoint_left.mp hdisj_X hin.2.2 h.2)
        (fun h ↦ Finset.disjoint_left.mp hdisj_X hin.2.1 h.1)
    · have hin := mem_intraEdges_iff.mp (mem_inter.mp h2).2
      exact hcr.elim (fun h ↦ Finset.disjoint_right.mp hdisj_X hin.2.1 h.1)
        (fun h ↦ Finset.disjoint_right.mp hdisj_X hin.2.2 h.2)
  rcases hwit with hB0 | ⟨u₀, v₀, huv₀, hB1, hcn0⟩ |
      ⟨u₀, v₀, u₁, v₁, huv₀, huv₁, hne_e, hB2, hcn0, hcn1⟩
  · have hB0' : B = ∅ := hB0
    have hk0 : bipartiteCutDefect Hᶜ X₁ = 0 := by
      rw [← hB_card, hB0']; simp
    refine ⟨h7, hle, by omega, fun M _ ↦ ⟨∅, ⟨by simp, by simp [IsEdgeDisjointFamily]⟩, by simp, by simp [hk0]⟩⟩
  · have hB1' : B = {s(u₀, v₀)} := hB1
    have hk1 : bipartiteCutDefect Hᶜ X₁ = 1 := by
      rw [← hB_card, hB1']; simp
    refine ⟨h7, hle, by omega, fun M hM ↦ ?_⟩
    obtain ⟨z₀, hz₀, hMu₀, hMv₀⟩ := exists_common_avoiding_matching hM u₀ v₀ hcn0
    have hzf := mem_filter.mp hz₀
    have he₀_in : s(u₀, v₀) ∈ B := by rw [hB1']; simp
    obtain ⟨hadj₀, hzu₀, hzv₀, _⟩ := hintra_opp he₀_in hzf.1
    let T₀ : Finset V := {u₀, v₀, z₀}
    have hT₀_cl : Hᶜ.IsNClique 3 T₀ :=
      is3Clique_iff.mpr ⟨u₀, v₀, z₀, hadj₀, hzf.2.1, hzf.2.2, rfl⟩
    have hT₀_edges : triangleEdges T₀ = {s(u₀, v₀), s(u₀, z₀), s(v₀, z₀)} :=
      triangleEdges_triple huv₀ hzu₀.symm hzv₀.symm
    refine ⟨{T₀}, ⟨?_, ?_⟩, ?_, by simp [hk1]⟩
    · intro T hT; rw [mem_singleton.mp hT]; exact hT₀_cl
    · intro A hA C hC hne; exfalso; exact hne ((mem_singleton.mp hA).trans (mem_singleton.mp hC).symm)
    · intro T hT e he
      rw [mem_singleton.mp hT, hT₀_edges] at he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hintra_not_M hM he₀_in
      · exact hMu₀
      · exact hMv₀
  · have hB2' : B = {s(u₀, v₀), s(u₁, v₁)} := hB2
    have hk2 : bipartiteCutDefect Hᶜ X₁ = 2 := by
      rw [← hB_card, hB2']; exact card_pair hne_e
    refine ⟨h7, hle, by omega, fun M hM ↦ ?_⟩
    obtain ⟨z₀, hz₀, hMu₀, hMv₀⟩ := exists_common_avoiding_matching hM u₀ v₀ hcn0
    have hz₀_sd := mem_sdiff.mp hz₀
    have hz₀_f := mem_filter.mp hz₀_sd.1
    let S₁ := ((if u₁ ∈ X₁ then X₂ else X₁).filter (fun z ↦ Hᶜ.Adj u₁ z ∧ Hᶜ.Adj v₁ z)) \ {u₀, v₀}
    have hS₁_er : 3 ≤ (S₁.erase z₀).card := by
      by_cases hmem : z₀ ∈ S₁
      · have h := card_erase_add_one hmem
        change (S₁.erase z₀).card + 1 = S₁.card at h
        have h4 : 4 ≤ S₁.card := hcn1
        omega
      · rw [erase_eq_of_notMem hmem]; exact le_trans (by decide) hcn1
    obtain ⟨z₁, hz₁, hMu₁, hMv₁⟩ := exists_common_avoiding_matching hM u₁ v₁ hS₁_er
    have hz₁_er := mem_erase.mp hz₁
    have hz₁_sd := mem_sdiff.mp hz₁_er.2
    have hz₁_f := mem_filter.mp hz₁_sd.1
    have he₀_in : s(u₀, v₀) ∈ B := by rw [hB2']; simp
    have he₁_in : s(u₁, v₁) ∈ B := by rw [hB2']; simp
    obtain ⟨hadj₀, hzu₀, hzv₀, _⟩ := hintra_opp he₀_in hz₀_f.1
    obtain ⟨hadj₁, hzu₁, hzv₁, _⟩ := hintra_opp he₁_in hz₁_f.1
    let T₀ : Finset V := {u₀, v₀, z₀}
    let T₁ : Finset V := {u₁, v₁, z₁}
    have hT₀_cl : Hᶜ.IsNClique 3 T₀ :=
      is3Clique_iff.mpr ⟨u₀, v₀, z₀, hadj₀, hz₀_f.2.1, hz₀_f.2.2, rfl⟩
    have hT₁_cl : Hᶜ.IsNClique 3 T₁ :=
      is3Clique_iff.mpr ⟨u₁, v₁, z₁, hadj₁, hz₁_f.2.1, hz₁_f.2.2, rfl⟩
    have hinter_le1 : (T₀ ∩ T₁).card ≤ 1 := by
      have hsub : T₀ ∩ T₁ ⊆ ({u₀, v₀} : Finset V) ∩ {u₁, v₁} := by
        intro x hx
        rcases mem_inter.mp hx with ⟨hx₀, hx₁⟩
        have hxz₀ : x ≠ z₀ := by
          intro h; subst h
          simp only [T₁, mem_insert, mem_singleton] at hx₁
          rcases hx₁ with h | h | h
          · exact hz₀_sd.2 (by simp [h])
          · exact hz₀_sd.2 (by simp [h])
          · exact hz₁_er.1 h.symm
        have hxz₁ : x ≠ z₁ := by
          intro h; subst h
          simp only [T₀, mem_insert, mem_singleton] at hx₀
          rcases hx₀ with h | h | h
          · exact hz₁_sd.2 (by simp [h])
          · exact hz₁_sd.2 (by simp [h])
          · exact hz₁_er.1 h
        have hin0 : x ∈ ({u₀, v₀} : Finset V) := by
          simp only [T₀, mem_insert, mem_singleton] at hx₀
          rcases hx₀ with rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (hxz₀ rfl)
        have hin1 : x ∈ ({u₁, v₁} : Finset V) := by
          simp only [T₁, mem_insert, mem_singleton] at hx₁
          rcases hx₁ with rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (hxz₁ rfl)
        exact mem_inter.mpr ⟨hin0, hin1⟩
      by_contra! hgt1
      have hge2 : 2 ≤ (({u₀, v₀} : Finset V) ∩ {u₁, v₁}).card :=
        lt_of_lt_of_le hgt1 (Finset.card_le_card hsub)
      have hsub01 : ({u₀, v₀} : Finset V) ⊆ {u₁, v₁} := by
        have hEq := Finset.eq_of_subset_of_card_le inter_subset_left
          (by rw [card_pair huv₀]; exact hge2)
        rw [← hEq]; exact inter_subset_right
      have hpair_eq : ({u₀, v₀} : Finset V) = {u₁, v₁} :=
        Finset.eq_of_subset_of_card_le hsub01 (by rw [card_pair huv₀, card_pair huv₁])
      have hu₀_in : u₀ ∈ ({u₁, v₁} : Finset V) := hpair_eq ▸ by simp
      have hv₀_in : v₀ ∈ ({u₁, v₁} : Finset V) := hpair_eq ▸ by simp
      simp only [mem_insert, mem_singleton] at hu₀_in hv₀_in
      rcases hu₀_in with rfl | rfl <;> rcases hv₀_in with rfl | rfl
      · exact huv₀ rfl
      · exact hne_e rfl
      · exact hne_e Sym2.eq_swap
      · exact huv₀ rfl
    have hT_ne : T₀ ≠ T₁ := by
      intro hEq
      rw [← hEq, inter_self, hT₀_cl.card_eq] at hinter_le1
      omega
    have hT₀_edges : triangleEdges T₀ = {s(u₀, v₀), s(u₀, z₀), s(v₀, z₀)} :=
      triangleEdges_triple huv₀ hzu₀.symm hzv₀.symm
    have hT₁_edges : triangleEdges T₁ = {s(u₁, v₁), s(u₁, z₁), s(v₁, z₁)} :=
      triangleEdges_triple huv₁ hzu₁.symm hzv₁.symm
    refine ⟨{T₀, T₁}, ⟨?_, ?_⟩, ?_, by rw [card_pair hT_ne, hk2]⟩
    · intro T hT
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact hT₀_cl
      · exact hT₁_cl
    · intro A hA C hC hne
      have hA' : A ∈ ({T₀, T₁} : Finset (Finset V)) := hA
      have hC' : C ∈ ({T₀, T₁} : Finset (Finset V)) := hC
      simp only [mem_insert, mem_singleton] at hA' hC'
      rcases hA' with rfl | rfl <;> rcases hC' with rfl | rfl
      · exact False.elim (hne rfl)
      · exact hinter_le1
      · rw [inter_comm]; exact hinter_le1
      · exact False.elim (hne rfl)
    · intro T hT e he
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl
      · rw [hT₀_edges] at he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hintra_not_M hM he₀_in
        · exact hMu₀
        · exact hMv₀
      · rw [hT₁_edges] at he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hintra_not_M hM he₁_in
        · exact hMu₁
        · exact hMv₁

/-- Core rational cross-red packing inequality for $19 \le |V| \le 21$ and $k \le 2$. -/
private lemma rational_cross_packing_bound_two_small {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn19 : 19 ≤ Fintype.card V) (hn21 : Fintype.card V ≤ 21)
    (hfpack : fpack H ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 4)
    (X₁ : Finset V) (hX₂_le_X₁ : (Finset.univ \ X₁).card ≤ X₁.card)
    (hk2 : bipartiteCutDefect Hᶜ X₁ ≤ 2)
    {m : ℕ} (hm_nu : (m : ℝ) ≤ nuStar Hᶜ) (_hm_le2 : m ≤ 2)
    {r : ℕ} (hr : 1 ≤ r) (num : Finset V → ℕ)
    (hsupp : ∀ T, num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ (Finset.univ \ X₁) T)
    (hload : ∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ r)
    (hguard : (graphEdgesIn Hᶜ X₁).card = 0 →
      (∑ T : Finset V with (T ∩ X₁).card ≠ 2, num T) ≤ r) :
    2 * (∑ T : Finset V, (num T : ℝ)) ≤
      (r : ℝ) * ((Fintype.card V : ℝ) / 4 - 3 * (m : ℝ) + (bipartiteCutDefect Hᶜ X₁ : ℝ) -
        (((X₁.card : ℝ) - ((Finset.univ \ X₁).card : ℝ)) ^ 2) / 4) := by
  classical
  let X₂ := Finset.univ \ X₁
  let n := Fintype.card V
  let k := bipartiteCutDefect Hᶜ X₁
  let k₁ := (graphEdgesIn Hᶜ X₁).card
  let k₂ := (graphEdgesIn Hᶜ X₂).card
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have huniv_X : X₁ ∪ X₂ = Finset.univ := by ext v; simp [X₂]
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ] at h; change X₂.card + X₁.card = n at h; omega
  have hk_eq : k₁ + k₂ = k := (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  have hk_n8 : (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ (Fintype.card V : ℝ) / 8 := by
    have hkR : (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ 2 := by exact_mod_cast hk2
    have hnR : (19 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn19
    linarith
  obtain ⟨_, hk4_X₁, hk4_X₂, h7_X₁, h7_X₂⟩ :=
    prop_min_four_applicable (@thm_n_four_proved) H hn19 hfpack X₁ hk_n8
  change X₂.card ≤ X₁.card at hX₂_le_X₁
  change k + 4 ≤ X₁.card at hk4_X₁
  change k + 4 ≤ X₂.card at hk4_X₂
  change 7 ≤ X₂.card at h7_X₂
  let num₁ : Finset V → ℕ := fun T ↦ if (T ∩ X₁).card = 2 then num T else 0
  let num₂ : Finset V → ℕ := fun T ↦ if (T ∩ X₁).card ≠ 2 then num T else 0
  let S₁ : ℕ := ∑ T : Finset V, num₁ T
  let S₂ : ℕ := ∑ T : Finset V, num₂ T
  let L₁ : ℕ := X₁.card - 4 - k₁
  let L₂ : ℕ := X₂.card - 4 - k₂
  have hL₁_cast : (L₁ : ℝ) = (X₁.card : ℝ) - 4 - (k₁ : ℝ) := by
    dsimp only [L₁]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  have hL₂_cast : (L₂ : ℝ) = (X₂.card : ℝ) - 4 - (k₂ : ℝ) := by
    dsimp only [L₂]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  let p₁ : ℕ := if r * L₁ < S₁ then r * L₁ else 1
  let q₁ : ℕ := if r * L₁ < S₁ then S₁ else 1
  let p₂ : ℕ := if r * L₂ < S₂ then r * L₂ else 1
  let q₂ : ℕ := if r * L₂ < S₂ then S₂ else 1
  have hpq₁ : p₁ ≤ q₁ ∧ 1 ≤ q₁ ∧ p₁ * S₁ ≤ r * q₁ * L₁ := by
    dsimp only [p₁, q₁]; split_ifs with h1
    · exact ⟨le_of_lt h1, by omega, by linarith⟩
    · exact ⟨le_rfl, le_rfl, by linarith [le_of_not_gt h1]⟩
  have hpq₂ : p₂ ≤ q₂ ∧ 1 ≤ q₂ ∧ p₂ * S₂ ≤ r * q₂ * L₂ := by
    dsimp only [p₂, q₂]; split_ifs with h2
    · exact ⟨le_of_lt h2, by omega, by linarith⟩
    · exact ⟨le_rfl, le_rfl, by linarith [le_of_not_gt h2]⟩
  let R : ℕ := r * q₁ * q₂
  have hR1 : 1 ≤ R := by
    have : 1 * 1 * 1 ≤ r * q₁ * q₂ := Nat.mul_le_mul (Nat.mul_le_mul hr hpq₁.2.1) hpq₂.2.1
    omega
  let G_num : Finset V → ℕ := fun T ↦ (p₁ * q₂) * num₁ T + (q₁ * p₂) * num₂ T
  have hG_supp : ∀ T, G_num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ X₂ T :=
    fun T hne ↦ hsupp T (fun h0 ↦ by simp [G_num, num₁, num₂, h0] at hne)
  have hG_load : ∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, G_num T) ≤ R := by
    intro e
    calc
      (∑ T : Finset V with e ∈ triangleEdges T, G_num T)
        ≤ ∑ T : Finset V with e ∈ triangleEdges T, (q₁ * q₂) * num T := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          dsimp only [G_num, num₁, num₂]
          by_cases hc : (T ∩ X₁).card = 2
          · simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false, mul_zero, add_zero]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpq₁.1)
          · simp only [hc, ↓reduceIte, ne_eq, not_false_eq_true, mul_zero, zero_add]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpq₂.1)
      _ = (q₁ * q₂) * ∑ T : Finset V with e ∈ triangleEdges T, num T := (Finset.mul_sum _ _ _).symm
      _ ≤ (q₁ * q₂) * r := Nat.mul_le_mul_left _ (hload e)
      _ = R := by dsimp only [R]; ring
  let used₁ : Sym2 V → ℕ := fun e ↦ ∑ T : Finset V with e ∈ triangleEdges T, G_num T
  have hsum_used₁ : ∑ e ∈ graphEdgesIn H X₁, used₁ e = (p₁ * q₂) * S₁ := by
    dsimp only [used₁, S₁]
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h0 : num T = 0
    · simp [G_num, num₁, num₂, h0]
    · obtain ⟨hcl, hcr⟩ := hsupp T h0
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq hcr with
        ⟨hc2, _, ⟨e₀, ⟨he₀T, he₀I⟩, he_uniq⟩, hn2⟩ | ⟨_, _, _, hn1⟩
      · have he₀_in : e₀ ∈ graphEdgesIn H X₁ := by
          rcases he₀I with h1 | h2
          · refine mem_inter.mpr ⟨?_, h1⟩
            induction e₀ using Sym2.ind with
            | _ u v =>
              have hte := mem_triangleEdges_iff.mp he₀T
              exact mem_edgeFinset.mpr (hcl.isClique hte.2.1 hte.2.2 hte.1)
          · exact False.elim (hn2 e₀ he₀T h2)
        have hsingle : ∀ e ∈ graphEdgesIn H X₁,
            (if e ∈ triangleEdges T then G_num T else 0) =
              if e = e₀ then (p₁ * q₂) * num₁ T else 0 := by
          intro e he
          by_cases heT : e ∈ triangleEdges T
          · have heq : e = e₀ := he_uniq e ⟨heT, Or.inl (mem_inter.mp he).2⟩
            subst heq; simp [G_num, num₁, num₂, hc2, he₀T]
          · have hne : e ≠ e₀ := fun h ↦ heT (h ▸ he₀T)
            simp [heT, hne]
        rw [Finset.sum_congr rfl hsingle]; simp [he₀_in]
      · have hnc2 : (T ∩ X₁).card ≠ 2 := by omega
        have hzero : ∀ e ∈ graphEdgesIn H X₁,
            (if e ∈ triangleEdges T then G_num T else 0) = 0 := by
          intro e he
          have hnot : e ∉ triangleEdges T := fun heT ↦ hn1 e heT (mem_inter.mp he).2
          simp [hnot]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; simp [num₁, hnc2]
  have hsum_used₂ : ∑ e ∈ graphEdgesIn H X₂, used₁ e = (q₁ * p₂) * S₂ := by
    dsimp only [used₁, S₂]
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h0 : num T = 0
    · simp [G_num, num₁, num₂, h0]
    · obtain ⟨hcl, hcr⟩ := hsupp T h0
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq hcr with
        ⟨hc2, _, _, hn2⟩ | ⟨hc1, _, ⟨e₀, ⟨he₀T, he₀I⟩, he_uniq⟩, hn1⟩
      · have hzero : ∀ e ∈ graphEdgesIn H X₂,
            (if e ∈ triangleEdges T then G_num T else 0) = 0 := by
          intro e he
          have hnot : e ∉ triangleEdges T := fun heT ↦ hn2 e heT (mem_inter.mp he).2
          simp [hnot]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; simp [num₂, hc2]
      · have hnc2 : (T ∩ X₁).card ≠ 2 := by omega
        have he₀_in : e₀ ∈ graphEdgesIn H X₂ := by
          rcases he₀I with h1 | h2
          · exact False.elim (hn1 e₀ he₀T h1)
          · refine mem_inter.mpr ⟨?_, h2⟩
            induction e₀ using Sym2.ind with
            | _ u v =>
              have hte := mem_triangleEdges_iff.mp he₀T
              exact mem_edgeFinset.mpr (hcl.isClique hte.2.1 hte.2.2 hte.1)
        have hsingle : ∀ e ∈ graphEdgesIn H X₂,
            (if e ∈ triangleEdges T then G_num T else 0) =
              if e = e₀ then (q₁ * p₂) * num₂ T else 0 := by
          intro e he
          by_cases heT : e ∈ triangleEdges T
          · have heq : e = e₀ := he_uniq e ⟨heT, Or.inr (mem_inter.mp he).2⟩
            subst heq; simp [G_num, num₁, num₂, hnc2, he₀T]
          · have hne : e ≠ e₀ := fun h ↦ heT (h ▸ he₀T)
            simp [heT, hne]
        rw [Finset.sum_congr rfl hsingle]; simp [he₀_in]
  have hmiss₁ : R * k₁ + ∑ e ∈ graphEdgesIn H X₁, used₁ e ≤ R * (X₁.card - 4) := by
    rw [hsum_used₁]
    have h1 : (p₁ * q₂) * S₁ ≤ R * L₁ := by
      dsimp only [R]; have := Nat.mul_le_mul_right q₂ hpq₁.2.2; linarith
    calc
      R * k₁ + (p₁ * q₂) * S₁ ≤ R * k₁ + R * L₁ := Nat.add_le_add_left h1 _
      _ = R * (k₁ + L₁) := (Nat.mul_add R k₁ L₁).symm
      _ = R * (X₁.card - 4) := by congr 1; dsimp only [L₁]; omega
  have hmiss₂ : R * k₂ + ∑ e ∈ graphEdgesIn H X₂, used₁ e ≤ R * (X₂.card - 4) := by
    rw [hsum_used₂]
    have h1 : (q₁ * p₂) * S₂ ≤ R * L₂ := by
      dsimp only [R]; have := Nat.mul_le_mul_left q₁ hpq₂.2.2; linarith
    calc
      R * k₂ + (q₁ * p₂) * S₂ ≤ R * k₂ + R * L₂ := Nat.add_le_add_left h1 _
      _ = R * (k₂ + L₂) := (Nat.mul_add R k₂ L₂).symm
      _ = R * (X₂.card - 4) := by congr 1; dsimp only [L₂]; omega
  let W_R : ℝ := ((p₁ * q₂) * S₁ + (q₁ * p₂) * S₂ : ℕ) / (R : ℝ)
  have heq_packing :
      2 * W_R - (n : ℝ) / 4 + 3 * (m : ℝ) - (k : ℝ) +
        (((X₁.card : ℝ) - (X₂.card : ℝ)) ^ 2) / 4 ≤ 0 := by
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) - (k : ℝ) +
          2 * W_R + 3 * (m : ℝ) - 2 * ε ≤ fpack H := by
      intro ε hε
      obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_cap, hw₁_wt⟩ :=
        exists_rational_blob_completion (@thm_n_four_proved) H X₁ h7_X₁ hR1 used₁
          (fun e _ ↦ hG_load e) hmiss₁ hε
      obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_cap, hw₂_wt⟩ :=
        exists_rational_blob_completion (@thm_n_four_proved) H X₂ h7_X₂ hR1 used₁
          (fun e _ ↦ hG_load e) hmiss₂ hε
      let wC : Finset V → ℝ≥0 := fun T ↦ (G_num T : ℝ≥0) / (R : ℝ≥0)
      have hwC_load : ∀ e : Sym2 V, edgeLoad wC e = (used₁ e : ℝ≥0) / (R : ℝ≥0) := by
        intro e; unfold edgeLoad wC used₁; rw [← Finset.sum_div]; push_cast; rfl
      have hw_red : IsFractionalTrianglePacking H (fun T ↦ wC T + (w₁ T + w₂ T)) := by
        refine isFractionalTrianglePacking_add
          (fun T hne ↦ (hG_supp T (fun h0 ↦ by simp [wC, h0] at hne)).1)
          (fun T hne ↦ by
            by_cases h1 : w₁ T = 0
            · simp [h1] at hne; exact (hw₂_supp T hne).2
            · exact (hw₁_supp T h1).2)
          (fun e ↦ ?_)
        rw [edgeLoad_add, hwC_load]
        have hdisj_12 : Disjoint (graphEdgesIn H X₁) (graphEdgesIn H X₂) :=
          Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges hdisj_X)
        by_cases he1 : e ∈ graphEdgesIn H X₁
        · rw [hw₂_zero e (Finset.disjoint_left.mp hdisj_12 he1), add_zero]
          exact hw₁_cap e he1
        · by_cases he2 : e ∈ graphEdgesIn H X₂
          · rw [hw₁_zero e he1, zero_add]
            exact hw₂_cap e he2
          · rw [hw₁_zero e he1, hw₂_zero e he2, add_zero, add_zero]
            have hR_pos_NN : (0 : ℝ≥0) < (R : ℝ≥0) := by exact_mod_cast (show 0 < R by omega)
            rw [div_le_iff₀ hR_pos_NN, one_mul]
            exact_mod_cast hG_load e
      have hfwC : fractionalWeight wC = W_R := by
        unfold fractionalWeight wC W_R
        simp_rw [NNReal.coe_div, NNReal.coe_natCast, ← Finset.sum_div]
        congr 1
        have hsumG : ∑ T : Finset V, G_num T = (p₁ * q₂) * S₁ + (q₁ * p₂) * S₂ := by
          dsimp only [G_num, S₁, S₂]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact_mod_cast hsumG
      have hused₁_R : ∑ e ∈ graphEdgesIn H X₁, (used₁ e : ℝ) / (R : ℝ) =
          (((p₁ * q₂) * S₁ : ℕ) : ℝ) / (R : ℝ) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum_used₁]
      have hused₂_R : ∑ e ∈ graphEdgesIn H X₂, (used₁ e : ℝ) / (R : ℝ) =
          (((q₁ * p₂) * S₂ : ℕ) : ℝ) / (R : ℝ) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum_used₂]
      have hred_nu : fractionalWeight wC + (fractionalWeight w₁ + fractionalWeight w₂) ≤
          nuStar H := by
        rw [← fractionalWeight_add, ← fractionalWeight_add]
        exact hw_red.fractionalWeight_le_nuStar
      unfold fpack
      rw [hused₁_R] at hw₁_wt
      rw [hused₂_R] at hw₂_wt
      rw [hfwC] at hred_nu
      have hWR_split : W_R =
          (((p₁ * q₂) * S₁ : ℕ) : ℝ) / (R : ℝ) + (((q₁ * p₂) * S₂ : ℕ) : ℝ) / (R : ℝ) := by
        dsimp only [W_R]; rw [← add_div]; push_cast; rfl
      have hk_cast : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      change ((X₁.card.choose 2 : ℝ) - (k₁ : ℝ) - _) - ε ≤ _ at hw₁_wt
      change ((X₂.card.choose 2 : ℝ) - (k₂ : ℝ) - _) - ε ≤ _ at hw₂_wt
      linarith only [hw₁_wt, hw₂_wt, hred_nu, hm_nu, hWR_split, hk_cast]
    have h0 : (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) - (k : ℝ) +
        2 * W_R + 3 * (m : ℝ) ≤ fpack H := by
      by_contra! hgt
      let δ := ((X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) - (k : ℝ) +
        2 * W_R + 3 * (m : ℝ) - fpack H) / 4
      have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
      dsimp only [δ] at hle; linarith only [hle, hgt]
    have hch := add_choose_two_eq_sq_diff hsum_X
    change fpack H ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 at hfpack
    linarith only [h0, hch, hfpack]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hpq₁.2.1
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hpq₂.2.1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  by_cases hcap1 : r * L₁ < S₁
  · exfalso
    have hWR_ge : (L₁ : ℝ) ≤ W_R := by
      dsimp only [W_R]; rw [le_div_iff₀ hR_pos]; dsimp only [R, p₁, q₁]
      simp only [hcap1, ↓reduceIte]
      have hS₁_pos : (0 : ℝ) < (S₁ : ℝ) := by exact_mod_cast (show 0 < S₁ by omega)
      have hnonneg : (0 : ℝ) ≤ ((S₁ * p₂) * S₂ : ℕ) := Nat.cast_nonneg _
      push_cast at hnonneg ⊢
      nlinarith only [hnonneg, hr_pos, hS₁_pos, hq₂_pos]
    have hnat_ineq : 8 * L₁ + 12 * m + (X₁.card - X₂.card) ^ 2 ≤ n + 4 * k := by
      have hreal : ((8 * L₁ + 12 * m + (X₁.card - X₂.card) ^ 2 : ℕ) : ℝ) ≤ ((n + 4 * k : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_sub hX₂_le_X₁]
        push_cast
        linarith only [heq_packing, hWR_ge]
      exact Nat.cast_le.mp hreal
    exact arith_cap1 hn19 hn21 hsum_X h7_X₂ hX₂_le_X₁ hk_eq hk2 hnat_ineq
  · by_cases hcap2 : r * L₂ < S₂
    · exfalso
      by_cases hk1_zero : k₁ = 0
      · have hS₂_le : S₂ ≤ r := by
          have hS₂_eq : S₂ = ∑ T : Finset V with (T ∩ X₁).card ≠ 2, num T := by
            dsimp only [S₂, num₂]; rw [← Finset.sum_filter]
          rw [hS₂_eq]; exact hguard hk1_zero
        have hL₂_ge1 : 1 ≤ L₂ := by dsimp only [L₂]; change k ≤ 2 at hk2; omega
        have hr_le : r * 1 ≤ r * L₂ := Nat.mul_le_mul_left r hL₂_ge1
        omega
      · have hWR_ge : (L₂ : ℝ) ≤ W_R := by
          dsimp only [W_R]; rw [le_div_iff₀ hR_pos]; dsimp only [R, p₂, q₂]
          simp only [hcap2, ↓reduceIte]
          have hS₂_pos : (0 : ℝ) < (S₂ : ℝ) := by exact_mod_cast (show 0 < S₂ by omega)
          have hnonneg : (0 : ℝ) ≤ ((p₁ * S₂) * S₁ : ℕ) := Nat.cast_nonneg _
          push_cast at hnonneg ⊢
          nlinarith only [hnonneg, hr_pos, hq₁_pos, hS₂_pos]
        have hnat_ineq : 8 * L₂ + 12 * m + (X₁.card - X₂.card) ^ 2 ≤ n + 4 * k := by
          have hreal : ((8 * L₂ + 12 * m + (X₁.card - X₂.card) ^ 2 : ℕ) : ℝ) ≤
              ((n + 4 * k : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_pow, Nat.cast_sub hX₂_le_X₁]
            push_cast
            linarith only [heq_packing, hWR_ge]
          exact Nat.cast_le.mp hreal
        exact arith_cap2 hn19 hn21 hsum_X h7_X₂ hX₂_le_X₁ hk_eq hk2 hk1_zero hnat_ineq
    · have hWR_eq : W_R = (∑ T : Finset V, (num T : ℝ)) / (r : ℝ) := by
        dsimp only [W_R, R, p₁, q₁, p₂, q₂]
        simp only [hcap1, hcap2, ↓reduceIte, mul_one, one_mul]
        congr 1
        have hsplit : S₁ + S₂ = ∑ T : Finset V, num T := by
          dsimp only [S₁, S₂, num₁, num₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases hc : (T ∩ X₁).card = 2 <;> simp [hc]
        rw [hsplit, Nat.cast_sum]
      rw [hWR_eq] at heq_packing
      have hmul := mul_le_mul_of_nonneg_left heq_packing (le_of_lt hr_pos)
      have hcancel : (r : ℝ) * (2 * ((∑ T : Finset V, (num T : ℝ)) / (r : ℝ))) =
          2 * ∑ T : Finset V, (num T : ℝ) := by
        rw [← mul_assoc, mul_comm (r : ℝ) 2, mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
      linarith only [hmul, hcancel]

/-- Analytical proof of `HasCoverKProperty` for $19 \le |V| \le 21$ and $k \le 2$. -/
theorem hasCoverKProperty_of_close_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn19 : 19 ≤ Fintype.card V) (hn21 : Fintype.card V ≤ 21)
    (hfpack : fpack H ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 4)
    (hbip : IsCloseToBipartite Hᶜ 2) :
    ∃ X₁ : Finset V, HasCoverKProperty H X₁ := by
  classical
  obtain ⟨X₀, hk₀R⟩ := hbip
  have hk₀ : bipartiteCutDefect Hᶜ X₀ ≤ 2 := by exact_mod_cast hk₀R
  have hex_X₁ : ∃ X₁ : Finset V,
      (Finset.univ \ X₁).card ≤ X₁.card ∧ bipartiteCutDefect Hᶜ X₁ ≤ 2 := by
    by_cases hle : (Finset.univ \ X₀).card ≤ X₀.card
    · exact ⟨X₀, hle, hk₀⟩
    · refine ⟨Finset.univ \ X₀, ?_, by rwa [bipartiteCutDefect_compl_set]⟩
      have hc : Finset.univ \ (Finset.univ \ X₀) = X₀ := by ext v; simp
      rw [hc]; omega
  obtain ⟨X₁, hX₂_le_X₁, hk2⟩ := hex_X₁
  let X₂ := Finset.univ \ X₁
  let n := Fintype.card V
  let B₁_edges := graphEdgesIn Hᶜ X₁
  let B₂_edges := graphEdgesIn Hᶜ X₂
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have huniv_X : X₁ ∪ X₂ = Finset.univ := by ext v; simp [X₂]
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ] at h; change X₂.card + X₁.card = n at h; omega
  have hk_n8 : (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ (Fintype.card V : ℝ) / 8 := by
    have hkR : (bipartiteCutDefect Hᶜ X₁ : ℝ) ≤ 2 := by exact_mod_cast hk2
    have hnR : (19 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn19
    linarith
  obtain ⟨_, _, _, _, h7_X₂⟩ :=
    prop_min_four_applicable (@thm_n_four_proved) H hn19 hfpack X₁ hk_n8
  refine ⟨X₁, h7_X₂, hX₂_le_X₁, hk2, fun M hM ↦ ?_⟩
  change 7 ≤ X₂.card at h7_X₂
  change X₂.card ≤ X₁.card at hX₂_le_X₁
  let isValidBluePacking (P : Finset (Finset V)) : Prop :=
    IsTrianglePacking Hᶜ P ∧
    (∀ T ∈ P, IsCrossTriangle X₁ X₂ T) ∧
    (∀ T ∈ P, ∀ e ∈ triangleEdges T, e ∉ M)
  let validSet : Finset (Finset (Finset V)) := Finset.univ.filter (fun P ↦ isValidBluePacking P)
  obtain ⟨P_B, hPB_mem, hPB_max⟩ := validSet.exists_max_image Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, ⟨by simp, by simp [IsEdgeDisjointFamily]⟩, by simp, by simp⟩⟩
  have hPB_valid : isValidBluePacking P_B := (mem_filter.mp hPB_mem).2
  let P_B1 := P_B.filter (fun T ↦ (T ∩ X₁).card = 2)
  let P_B2 := P_B.filter (fun T ↦ (T ∩ X₁).card ≠ 2)
  let m₁ := P_B1.card
  let m₂ := P_B2.card
  have hm_eq : m₁ + m₂ = P_B.card := by
    have hd : Disjoint P_B1 P_B2 := by
      rw [Finset.disjoint_left]; intro T h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hd]
    congr 1; ext T; simp only [P_B1, P_B2, mem_union, mem_filter]; tauto
  have hPB_intra : ∀ T ∈ P_B,
      ∃! e : Sym2 V, e ∈ triangleEdges T ∧ e ∈ B₁_edges ∪ B₂_edges := by
    intro T hT
    have hcl := hPB_valid.1.1 T hT
    have hblue_of_mem : ∀ e ∈ triangleEdges T, e ∈ Hᶜ.edgeFinset := by
      intro e he; induction e using Sym2.ind with
      | _ u v =>
        have hte := mem_triangleEdges_iff.mp he
        exact mem_edgeFinset.mpr (hcl.isClique hte.2.1 hte.2.2 hte.1)
    rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hT) with
      ⟨_, _, ⟨e₀, ⟨he₀T, he₀I⟩, huniq⟩, _⟩ | ⟨_, _, ⟨e₀, ⟨he₀T, he₀I⟩, huniq⟩, _⟩
    · refine ⟨e₀, ⟨he₀T, ?_⟩, fun e ⟨heT, heB⟩ ↦ huniq e ⟨heT, ?_⟩⟩
      · exact he₀I.elim (fun h ↦ mem_union_left _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
          (fun h ↦ mem_union_right _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
      · exact (mem_union.mp heB).elim (fun h ↦ Or.inl (mem_inter.mp h).2)
          (fun h ↦ Or.inr (mem_inter.mp h).2)
    · refine ⟨e₀, ⟨he₀T, ?_⟩, fun e ⟨heT, heB⟩ ↦ huniq e ⟨heT, ?_⟩⟩
      · exact he₀I.elim (fun h ↦ mem_union_left _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
          (fun h ↦ mem_union_right _ (mem_inter.mpr ⟨hblue_of_mem e₀ he₀T, h⟩))
      · exact (mem_union.mp heB).elim (fun h ↦ Or.inl (mem_inter.mp h).2)
          (fun h ↦ Or.inr (mem_inter.mp h).2)
  let covB₁ := B₁_edges.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  let covB₂ := B₂_edges.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
  have hcovB₁_card : covB₁.card = m₁ := by
    symm
    refine Finset.card_bij (fun T hT ↦ (hPB_intra T (mem_filter.mp hT).1).choose) ?_ ?_ ?_
    · intro T hT
      have hf := mem_filter.mp hT
      have hspec := (hPB_intra T hf.1).choose_spec.1
      have hcl := hPB_valid.1.1 T hf.1
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hf.1) with
        ⟨_, _, _, hn2⟩ | ⟨hc1, _, _, _⟩
      · exact mem_filter.mpr ⟨(mem_union.mp hspec.2).resolve_right
          (fun h2 ↦ hn2 _ hspec.1 (mem_inter.mp h2).2), T, hf.1, hspec.1⟩
      · omega
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hs₁ := (hPB_intra T₁ (mem_filter.mp hT₁).1).choose_spec.1.1
      have hs₂ := (hPB_intra T₂ (mem_filter.mp hT₂).1).choose_spec.1.1
      rw [hEq] at hs₁; by_contra hne
      exact Finset.disjoint_left.mp (card_inter_le_one_iff_disjoint_triangleEdges.mp
        (hPB_valid.1.2 (mem_filter.mp hT₁).1 (mem_filter.mp hT₂).1 hne)) hs₁ hs₂
    · intro e he
      have hf := mem_filter.mp he
      obtain ⟨T, hTP, heT⟩ := hf.2
      have hcl := hPB_valid.1.1 T hTP
      have hc2 : (T ∩ X₁).card = 2 := by
        rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hTP) with
          ⟨hc, _, _, _⟩ | ⟨_, _, _, hn1⟩
        · exact hc
        · exact False.elim (hn1 e heT (mem_inter.mp hf.1).2)
      exact ⟨T, mem_filter.mpr ⟨hTP, hc2⟩,
        ((hPB_intra T hTP).choose_spec.2 e ⟨heT, mem_union_left _ hf.1⟩).symm⟩
  have hcovB₂_card : covB₂.card = m₂ := by
    symm
    refine Finset.card_bij (fun T hT ↦ (hPB_intra T (mem_filter.mp hT).1).choose) ?_ ?_ ?_
    · intro T hT
      have hf := mem_filter.mp hT
      have hspec := (hPB_intra T hf.1).choose_spec.1
      have hcl := hPB_valid.1.1 T hf.1
      rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hf.1) with
        ⟨hc2, _, _, _⟩ | ⟨_, _, _, hn1⟩
      · exact False.elim (hf.2 hc2)
      · exact mem_filter.mpr ⟨(mem_union.mp hspec.2).resolve_left
          (fun h1 ↦ hn1 _ hspec.1 (mem_inter.mp h1).2), T, hf.1, hspec.1⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hs₁ := (hPB_intra T₁ (mem_filter.mp hT₁).1).choose_spec.1.1
      have hs₂ := (hPB_intra T₂ (mem_filter.mp hT₂).1).choose_spec.1.1
      rw [hEq] at hs₁; by_contra hne
      exact Finset.disjoint_left.mp (card_inter_le_one_iff_disjoint_triangleEdges.mp
        (hPB_valid.1.2 (mem_filter.mp hT₁).1 (mem_filter.mp hT₂).1 hne)) hs₁ hs₂
    · intro e he
      have hf := mem_filter.mp he
      obtain ⟨T, hTP, heT⟩ := hf.2
      have hcl := hPB_valid.1.1 T hTP
      have hnc2 : (T ∩ X₁).card ≠ 2 := by
        rcases crossTriangle_unique_intra_edge hdisj_X huniv_X hcl.card_eq (hPB_valid.2.1 T hTP) with
          ⟨_, _, _, hn2⟩ | ⟨hc1, _, _, _⟩
        · exact False.elim (hn2 e heT (mem_inter.mp hf.1).2)
        · omega
      exact ⟨T, mem_filter.mpr ⟨hTP, hnc2⟩,
        ((hPB_intra T hTP).choose_spec.2 e ⟨heT, mem_union_right _ hf.1⟩).symm⟩
  have hm₁_le : m₁ ≤ B₁_edges.card := hcovB₁_card ▸ Finset.card_filter_le _ _
  have hm₂_le : m₂ ≤ B₂_edges.card := hcovB₂_card ▸ Finset.card_filter_le _ _
  have hk_sum : B₁_edges.card + B₂_edges.card = bipartiteCutDefect Hᶜ X₁ :=
    (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  by_cases hmk : P_B.card = bipartiteCutDefect Hᶜ X₁
  · exact ⟨P_B, hPB_valid.1, hPB_valid.2.2, hmk⟩
  exfalso
  have hno_common_gen : ∀ {S₁' S₂' : Finset V},
      ((S₁' = X₁ ∧ S₂' = X₂) ∨ (S₁' = X₂ ∧ S₂' = X₁)) →
      ∀ {a b : V}, s(a, b) ∈ graphEdgesIn Hᶜ S₁' →
      (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
      ∀ v ∈ S₂' \ S₂'.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T),
        s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v := by
    intro S₁' S₂' hpair a b hab_blue hnot_cov v hv hMa hMb
    by_contra! hboth_blue
    have hvs := mem_sdiff.mp hv
    have hdisj' : Disjoint S₁' S₂' := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj_X; exact hdisj_X.symm
    have hab_intra := mem_intraEdges_iff.mp (mem_inter.mp hab_blue).2
    have hab_adj : Hᶜ.Adj a b := mem_edgeFinset.mp (mem_inter.mp hab_blue).1
    have hva : v ≠ a := fun h ↦ Finset.disjoint_right.mp hdisj' hvs.1 (h ▸ hab_intra.2.1)
    have hvb : v ≠ b := fun h ↦ Finset.disjoint_right.mp hdisj' hvs.1 (h ▸ hab_intra.2.2)
    let T₀ : Finset V := {a, b, v}
    have hT₀_cl : Hᶜ.IsNClique 3 T₀ := is3Clique_iff.mpr ⟨a, b, v, hab_adj,
      (compl_adj H a v).mpr ⟨hva.symm, hboth_blue.1⟩,
      (compl_adj H b v).mpr ⟨hvb.symm, hboth_blue.2⟩, rfl⟩
    have hT₀_notMem : T₀ ∉ P_B := fun hmem ↦
      hnot_cov ⟨T₀, hmem, mem_triangleEdges_iff.mpr ⟨hab_intra.1, by simp [T₀], by simp [T₀]⟩⟩
    have hT₀_cross : IsCrossTriangle X₁ X₂ T₀ := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨a, mem_inter.mpr ⟨by simp [T₀], hab_intra.2.1⟩⟩,
          ⟨v, mem_inter.mpr ⟨by simp [T₀], hvs.1⟩⟩⟩
      · exact ⟨⟨v, mem_inter.mpr ⟨by simp [T₀], hvs.1⟩⟩,
          ⟨a, mem_inter.mpr ⟨by simp [T₀], hab_intra.2.1⟩⟩⟩
    have hT₀_edges : triangleEdges T₀ = {s(a, b), s(a, v), s(b, v)} :=
      triangleEdges_triple hab_intra.1 hva.symm hvb.symm
    have hT₀_avoid : ∀ e ∈ triangleEdges T₀, e ∉ M := by
      rw [hT₀_edges]; intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · intro hm
        have hcr := (mem_crossEdges_iff hdisj_X).mp (hM.1 hm)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcr.elim (fun h ↦ Finset.disjoint_left.mp hdisj_X hab_intra.2.2 h.2)
            (fun h ↦ Finset.disjoint_left.mp hdisj_X hab_intra.2.1 h.1)
        · exact hcr.elim (fun h ↦ Finset.disjoint_right.mp hdisj_X hab_intra.2.1 h.1)
            (fun h ↦ Finset.disjoint_right.mp hdisj_X hab_intra.2.2 h.2)
      · exact hMa
      · exact hMb
    have hT₀_disj : ∀ T ∈ P_B, Disjoint (triangleEdges T₀) (triangleEdges T) := by
      intro T hT; rw [hT₀_edges, Finset.disjoint_left]; intro e he heT
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hnot_cov ⟨T, hT, heT⟩
      · exact hvs.2 (mem_filter.mpr ⟨hvs.1, T, hT, (mem_triangleEdges_iff.mp heT).2.2⟩)
      · exact hvs.2 (mem_filter.mpr ⟨hvs.1, T, hT, (mem_triangleEdges_iff.mp heT).2.2⟩)
    have hvalid_ins : insert T₀ P_B ∈ validSet := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro T hT; rcases mem_insert.mp hT with rfl | hTP; exact hT₀_cl; exact hPB_valid.1.1 T hTP
      · intro T₁ h₁ T₂ h₂ hne
        rw [card_inter_le_one_iff_disjoint_triangleEdges]
        rcases mem_insert.mp h₁ with rfl | h1P <;> rcases mem_insert.mp h₂ with rfl | h2P
        · exact False.elim (hne rfl)
        · exact hT₀_disj T₂ h2P
        · exact (hT₀_disj T₁ h1P).symm
        · exact card_inter_le_one_iff_disjoint_triangleEdges.mp (hPB_valid.1.2 h1P h2P hne)
      · intro T hT; rcases mem_insert.mp hT with rfl | hTP; exact hT₀_cross; exact hPB_valid.2.1 T hTP
      · intro T hT; rcases mem_insert.mp hT with rfl | hTP; exact hT₀_avoid; exact hPB_valid.2.2 T hTP
    have hle_max := hPB_max (insert T₀ P_B) hvalid_ins
    rw [card_insert_of_notMem hT₀_notMem] at hle_max
    omega
  -- Since `P_B.card < k ≤ 2`, either `B₁_edges.card = 1 ∧ B₂_edges.card = 1 ∧ P_B = ∅`
  -- or one side is saturated (`m_σ = B_σ.card`).
  by_cases hboth : m₁ < B₁_edges.card ∧ m₂ < B₂_edges.card
  · -- Forced: `B₁_edges.card = 1`, `B₂_edges.card = 1`, `m₁ = 0`, `m₂ = 0`, `P_B = ∅`!
    have hk1_1 : B₁_edges.card = 1 := by omega
    have hk2_1 : B₂_edges.card = 1 := by omega
    have hPB0 : P_B.card = 0 := by omega
    have hPB_emp : P_B = ∅ := Finset.card_eq_zero.mp hPB0
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < B₁_edges.card)
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (by omega : 0 < B₂_edges.card)
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hab₁ := mem_intraEdges_iff.mp (mem_inter.mp he₁).2
        have hab₂ := mem_intraEdges_iff.mp (mem_inter.mp he₂).2
        have hnot1 : ¬ ∃ T ∈ P_B, s(a₁, b₁) ∈ triangleEdges T := by simp [hPB_emp]
        have hnot2 : ¬ ∃ T ∈ P_B, s(a₂, b₂) ∈ triangleEdges T := by simp [hPB_emp]
        let U₁ := X₁ \ {a₁, b₁}
        let U₂ := X₂ \ {a₂, b₂}
        have hU₁_cl : ∀ u ∈ U₁, ∀ v ∈ U₁, u ≠ v → H.Adj u v := by
          intro u hu v hv huv
          by_contra hnr
          have hbl : s(u, v) ∈ B₁_edges :=
            mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨huv, hnr⟩),
              mem_intraEdges_iff.mpr ⟨huv, (mem_sdiff.mp hu).1, (mem_sdiff.mp hv).1⟩⟩
          have hEq : s(u, v) = s(a₁, b₁) := Finset.card_le_one.mp (by omega) _ hbl _ he₁
          have hu_not := (mem_sdiff.mp hu).2
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hu_not
        have hU₂_cl : ∀ u ∈ U₂, ∀ v ∈ U₂, u ≠ v → H.Adj u v := by
          intro u hu v hv huv
          by_contra hnr
          have hbl : s(u, v) ∈ B₂_edges :=
            mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨huv, hnr⟩),
              mem_intraEdges_iff.mpr ⟨huv, (mem_sdiff.mp hu).1, (mem_sdiff.mp hv).1⟩⟩
          have hEq : s(u, v) = s(a₂, b₂) := Finset.card_le_one.mp (by omega) _ hbl _ he₂
          have hu_not := (mem_sdiff.mp hu).2
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hu_not
        let A₁ := U₁.filter (fun v ↦ H.Adj a₂ v ∧ s(a₂, v) ∉ M)
        let B₁ := (U₁ \ A₁).filter (fun v ↦ H.Adj b₂ v ∧ s(b₂, v) ∉ M)
        let A₂ := U₂.filter (fun v ↦ H.Adj a₁ v ∧ s(a₁, v) ∉ M)
        let B₂ := (U₂ \ A₂).filter (fun v ↦ H.Adj b₁ v ∧ s(b₁, v) ∉ M)
        have hAB₁_nat : X₁.card ≤ A₁.card + B₁.card + 4 := by
          have hrem : U₁ \ (A₁ ∪ B₁) ⊆
              U₁.filter (fun v ↦ s(a₂, v) ∈ M) ∪ U₁.filter (fun v ↦ s(b₂, v) ∈ M) := by
            intro v hv
            have hvs := mem_sdiff.mp hv
            by_cases hMa : s(a₂, v) ∈ M
            · exact mem_union_left _ (mem_filter.mpr ⟨hvs.1, hMa⟩)
            · by_cases hMb : s(b₂, v) ∈ M
              · exact mem_union_right _ (mem_filter.mpr ⟨hvs.1, hMb⟩)
              · exfalso
                have hv_ut : v ∈ X₁ \ X₁.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T) := by
                  simp [hPB_emp, (mem_sdiff.mp hvs.1).1]
                rcases hno_common_gen (Or.inr ⟨rfl, rfl⟩) he₂ hnot2 v hv_ut hMa hMb with ha | hb
                · exact hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, ha, hMa⟩))
                · exact hvs.2 (mem_union_right _ (mem_filter.mpr
                    ⟨mem_sdiff.mpr ⟨hvs.1, fun hA ↦ hvs.2 (mem_union_left _ hA)⟩, hb, hMb⟩))
          have hr2 : (U₁ \ (A₁ ∪ B₁)).card ≤ 2 :=
            (Finset.card_le_card hrem).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add (isCrossMatching_partner_card_le_one hM a₂ U₁)
                (isCrossMatching_partner_card_le_one hM b₂ U₁)))
          have hd : Disjoint A₁ B₁ := Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
          have hs := Finset.card_sdiff_add_card_eq_card
            (union_subset (filter_subset _ _) (Subset.trans (filter_subset _ _) sdiff_subset) : A₁ ∪ B₁ ⊆ U₁)
          rw [card_union_of_disjoint hd] at hs
          have hc3 : X₁.card ≤ U₁.card + ({a₁, b₁} : Finset V).card := Finset.card_le_card_sdiff_add_card
          have hc4 : ({a₁, b₁} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        have hAB₂_nat : X₂.card ≤ A₂.card + B₂.card + 4 := by
          have hM_symm : IsCrossMatching X₂ X₁ M := ⟨crossEdges_comm X₁ X₂ ▸ hM.1, hM.2⟩
          have hrem : U₂ \ (A₂ ∪ B₂) ⊆
              U₂.filter (fun v ↦ s(a₁, v) ∈ M) ∪ U₂.filter (fun v ↦ s(b₁, v) ∈ M) := by
            intro v hv
            have hvs := mem_sdiff.mp hv
            by_cases hMa : s(a₁, v) ∈ M
            · exact mem_union_left _ (mem_filter.mpr ⟨hvs.1, hMa⟩)
            · by_cases hMb : s(b₁, v) ∈ M
              · exact mem_union_right _ (mem_filter.mpr ⟨hvs.1, hMb⟩)
              · exfalso
                have hv_ut : v ∈ X₂ \ X₂.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T) := by
                  simp [hPB_emp, (mem_sdiff.mp hvs.1).1]
                rcases hno_common_gen (Or.inl ⟨rfl, rfl⟩) he₁ hnot1 v hv_ut hMa hMb with ha | hb
                · exact hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, ha, hMa⟩))
                · exact hvs.2 (mem_union_right _ (mem_filter.mpr
                    ⟨mem_sdiff.mpr ⟨hvs.1, fun hA ↦ hvs.2 (mem_union_left _ hA)⟩, hb, hMb⟩))
          have hr2 : (U₂ \ (A₂ ∪ B₂)).card ≤ 2 :=
            (Finset.card_le_card hrem).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add (isCrossMatching_partner_card_le_one hM_symm a₁ U₂)
                (isCrossMatching_partner_card_le_one hM_symm b₁ U₂)))
          have hd : Disjoint A₂ B₂ := Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
          have hs := Finset.card_sdiff_add_card_eq_card
            (union_subset (filter_subset _ _) (Subset.trans (filter_subset _ _) sdiff_subset) : A₂ ∪ B₂ ⊆ U₂)
          rw [card_union_of_disjoint hd] at hs
          have hc3 : X₂.card ≤ U₂.card + ({a₂, b₂} : Finset V).card := Finset.card_le_card_sdiff_add_card
          have hc4 : ({a₂, b₂} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨EA₁, hEA₁_sub, hEA₁_card, hEA₁_disj⟩ := exists_disjoint_pairs A₁
        obtain ⟨EB₁, hEB₁_sub, hEB₁_card, hEB₁_disj⟩ := exists_disjoint_pairs B₁
        obtain ⟨EA₂, hEA₂_sub, hEA₂_card, hEA₂_disj⟩ := exists_disjoint_pairs A₂
        obtain ⟨EB₂, hEB₂_sub, hEB₂_card, hEB₂_disj⟩ := exists_disjoint_pairs B₂
        have hA₁_U₁ : A₁ ⊆ U₁ := filter_subset _ _
        have hB₁_U₁ : B₁ ⊆ U₁ := Subset.trans (filter_subset _ _) sdiff_subset
        have hA₂_U₂ : A₂ ⊆ U₂ := filter_subset _ _
        have hB₂_U₂ : B₂ ⊆ U₂ := Subset.trans (filter_subset _ _) sdiff_subset
        have hred_of_sub : ∀ {W : Finset V}, (∀ u ∈ W, ∀ v ∈ W, u ≠ v → H.Adj u v) →
            ∀ {E : Finset (Sym2 V)}, E ⊆ intraEdges W → ∀ e ∈ E, e ∈ H.edgeFinset := by
          intro W hcl E hsub e he
          induction e using Sym2.ind with
          | _ u v =>
            have hin := mem_intraEdges_iff.mp (hsub he)
            exact mem_edgeFinset.mpr (hcl u hin.2.1 v hin.2.2 hin.1)
        have hsp₁ := attach_pairs_trianglePacking H
          (fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂.2.1 ((mem_sdiff.mp (hA₁_U₁ h)).1))
          hEA₁_sub hEA₁_disj (hred_of_sub (fun u hu v hv ↦ hU₁_cl u (hA₁_U₁ hu) v (hA₁_U₁ hv)) hEA₁_sub)
          (fun u hu ↦ (mem_filter.mp hu).2.1)
        have hsp₂ := attach_pairs_trianglePacking H
          (fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂.2.2 ((mem_sdiff.mp (hB₁_U₁ h)).1))
          hEB₁_sub hEB₁_disj (hred_of_sub (fun u hu v hv ↦ hU₁_cl u (hB₁_U₁ hu) v (hB₁_U₁ hv)) hEB₁_sub)
          (fun u hu ↦ (mem_filter.mp hu).2.1)
        have hsp₃ := attach_pairs_trianglePacking H
          (fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁.2.1 ((mem_sdiff.mp (hA₂_U₂ h)).1))
          hEA₂_sub hEA₂_disj (hred_of_sub (fun u hu v hv ↦ hU₂_cl u (hA₂_U₂ hu) v (hA₂_U₂ hv)) hEA₂_sub)
          (fun u hu ↦ (mem_filter.mp hu).2.1)
        have hsp₄ := attach_pairs_trianglePacking H
          (fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁.2.2 ((mem_sdiff.mp (hB₂_U₂ h)).1))
          hEB₂_sub hEB₂_disj (hred_of_sub (fun u hu v hv ↦ hU₂_cl u (hB₂_U₂ hu) v (hB₂_U₂ hv)) hEB₂_sub)
          (fun u hu ↦ (mem_filter.mp hu).2.1)
        let P₁ := EA₁.image (fun e ↦ Finset.univ.filter (fun z ↦ z = a₂ ∨ z ∈ e))
        let P₂ := EB₁.image (fun e ↦ Finset.univ.filter (fun z ↦ z = b₂ ∨ z ∈ e))
        let P₃ := EA₂.image (fun e ↦ Finset.univ.filter (fun z ↦ z = a₁ ∨ z ∈ e))
        let P₄ := EB₂.image (fun e ↦ Finset.univ.filter (fun z ↦ z = b₁ ∨ z ∈ e))
        let W₁ := insert a₂ A₁
        let W₂ := insert b₂ B₁
        let W₃ := insert a₁ A₂
        let W₄ := insert b₁ B₂
        have hdisj_W12 : Disjoint W₁ W₂ := by
          rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or, Finset.disjoint_insert_right]
          exact ⟨⟨hab₂.1, fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂.2.1 (mem_sdiff.mp (hB₁_U₁ h)).1⟩,
            fun h ↦ Finset.disjoint_right.mp hdisj_X hab₂.2.2 (mem_sdiff.mp (hA₁_U₁ h)).1,
            Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right⟩
        have hdisj_W34 : Disjoint W₃ W₄ := by
          rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or, Finset.disjoint_insert_right]
          exact ⟨⟨hab₁.1, fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁.2.1 (mem_sdiff.mp (hB₂_U₂ h)).1⟩,
            fun h ↦ Finset.disjoint_left.mp hdisj_X hab₁.2.2 (mem_sdiff.mp (hA₂_U₂ h)).1,
            Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right⟩
        have hdisj_W12_34 : Disjoint (W₁ ∪ W₂) (W₃ ∪ W₄) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          have ha₁_not : a₁ ∉ U₁ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
          have hb₁_not : b₁ ∉ U₁ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
          have ha₂_not : a₂ ∉ U₂ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
          have hb₂_not : b₂ ∉ U₂ := fun h ↦ (mem_sdiff.mp h).2 (by simp)
          simp only [W₁, W₂, W₃, W₄, mem_union, mem_insert] at hz1 hz2
          rcases hz1 with (rfl | hzA1) | (rfl | hzB1) <;>
            rcases hz2 with (h | hzA2) | (h | hzB2)
          · exact Finset.disjoint_right.mp hdisj_X hab₂.2.1 (h ▸ hab₁.2.1)
          · exact ha₂_not (hA₂_U₂ hzA2)
          · exact Finset.disjoint_right.mp hdisj_X hab₂.2.1 (h ▸ hab₁.2.2)
          · exact ha₂_not (hB₂_U₂ hzB2)
          · exact ha₁_not (h ▸ hA₁_U₁ hzA1)
          · exact Finset.disjoint_left.mp hdisj_X (mem_sdiff.mp (hA₁_U₁ hzA1)).1 (mem_sdiff.mp (hA₂_U₂ hzA2)).1
          · exact hb₁_not (h ▸ hA₁_U₁ hzA1)
          · exact Finset.disjoint_left.mp hdisj_X (mem_sdiff.mp (hA₁_U₁ hzA1)).1 (mem_sdiff.mp (hB₂_U₂ hzB2)).1
          · exact Finset.disjoint_right.mp hdisj_X hab₂.2.2 (h ▸ hab₁.2.1)
          · exact hb₂_not (hA₂_U₂ hzA2)
          · exact Finset.disjoint_right.mp hdisj_X hab₂.2.2 (h ▸ hab₁.2.2)
          · exact hb₂_not (hB₂_U₂ hzB2)
          · exact ha₁_not (h ▸ hB₁_U₁ hzB1)
          · exact Finset.disjoint_left.mp hdisj_X (mem_sdiff.mp (hB₁_U₁ hzB1)).1 (mem_sdiff.mp (hA₂_U₂ hzA2)).1
          · exact hb₁_not (h ▸ hB₁_U₁ hzB1)
          · exact Finset.disjoint_left.mp hdisj_X (mem_sdiff.mp (hB₁_U₁ hzB1)).1 (mem_sdiff.mp (hB₂_U₂ hzB2)).1
        have hunion_vdisj : ∀ {Q₁ Q₂ : Finset (Finset V)} {Z₁ Z₂ : Finset V},
            IsTrianglePacking H Q₁ → IsTrianglePacking H Q₂ →
            (∀ T ∈ Q₁, T ⊆ Z₁ ∧ T.Nonempty) → (∀ T ∈ Q₂, T ⊆ Z₂ ∧ T.Nonempty) →
            Disjoint Z₁ Z₂ → IsTrianglePacking H (Q₁ ∪ Q₂) ∧ (Q₁ ∪ Q₂).card = Q₁.card + Q₂.card := by
          intro Q₁ Q₂ Z₁ Z₂ hq₁ hq₂ hz₁ hz₂ hdZ
          have hdQ : Disjoint Q₁ Q₂ := by
            rw [Finset.disjoint_left]; intro T h1 h2
            obtain ⟨v, hv⟩ := (hz₁ T h1).2
            exact Finset.disjoint_left.mp hdZ ((hz₁ T h1).1 hv) ((hz₂ T h2).1 hv)
          refine ⟨⟨fun T hT ↦ (mem_union.mp hT).elim (hq₁.1 T) (hq₂.1 T), ?_⟩, card_union_of_disjoint hdQ⟩
          intro T₁ h₁ T₂ h₂ hne
          rcases mem_union.mp h₁ with h1a | h1b <;> rcases mem_union.mp h₂ with h2a | h2b
          · exact hq₁.2 h1a h2a hne
          · rw [Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono (hz₁ T₁ h1a).1 (hz₂ T₂ h2b).1 hdZ)]; simp
          · rw [Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono (hz₂ T₁ h1b).1 (hz₁ T₂ h2a).1 hdZ.symm)]; simp
          · exact hq₂.2 h1b h2b hne
        have hp12 := hunion_vdisj hsp₁.2.1 hsp₂.2.1
          (fun T hT ↦ ⟨(hsp₁.2.2 T hT).2.1, ⟨a₂, (hsp₁.2.2 T hT).1⟩⟩)
          (fun T hT ↦ ⟨(hsp₂.2.2 T hT).2.1, ⟨b₂, (hsp₂.2.2 T hT).1⟩⟩) hdisj_W12
        have hp34 := hunion_vdisj hsp₃.2.1 hsp₄.2.1
          (fun T hT ↦ ⟨(hsp₃.2.2 T hT).2.1, ⟨a₁, (hsp₃.2.2 T hT).1⟩⟩)
          (fun T hT ↦ ⟨(hsp₄.2.2 T hT).2.1, ⟨b₁, (hsp₄.2.2 T hT).1⟩⟩) hdisj_W34
        have hp_all := hunion_vdisj hp12.1 hp34.1
          (fun T hT ↦ (mem_union.mp hT).elim
            (fun h ↦ ⟨Subset.trans (hsp₁.2.2 T h).2.1 subset_union_left, ⟨a₂, (hsp₁.2.2 T h).1⟩⟩)
            (fun h ↦ ⟨Subset.trans (hsp₂.2.2 T h).2.1 subset_union_right, ⟨b₂, (hsp₂.2.2 T h).1⟩⟩))
          (fun T hT ↦ (mem_union.mp hT).elim
            (fun h ↦ ⟨Subset.trans (hsp₃.2.2 T h).2.1 subset_union_left, ⟨a₁, (hsp₃.2.2 T h).1⟩⟩)
            (fun h ↦ ⟨Subset.trans (hsp₄.2.2 T h).2.1 subset_union_right, ⟨b₁, (hsp₄.2.2 T h).1⟩⟩))
          hdisj_W12_34
        let T_all := (P₁ ∪ P₂) ∪ (P₃ ∪ P₄)
        let num : Finset V → ℕ := fun T ↦ if T ∈ T_all then 1 else 0
        have hsupp : ∀ T, num T ≠ 0 → H.IsNClique 3 T ∧ IsCrossTriangle X₁ X₂ T := by
          intro T hne
          have hmem : T ∈ T_all := by by_contra hnot; simp [num, hnot] at hne
          refine ⟨hp_all.1.1 T hmem, ?_⟩
          rcases mem_union.mp hmem with h12 | h34
          · rcases mem_union.mp h12 with h1 | h2
            · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₁.2.2 T h1).2.2]; decide)
              exact ⟨⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp (hA₁_U₁ (mem_inter.mp hv).2)).1⟩⟩,
                ⟨a₂, mem_inter.mpr ⟨(hsp₁.2.2 T h1).1, hab₂.2.1⟩⟩⟩
            · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₂.2.2 T h2).2.2]; decide)
              exact ⟨⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp (hB₁_U₁ (mem_inter.mp hv).2)).1⟩⟩,
                ⟨b₂, mem_inter.mpr ⟨(hsp₂.2.2 T h2).1, hab₂.2.2⟩⟩⟩
          · rcases mem_union.mp h34 with h3 | h4
            · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₃.2.2 T h3).2.2]; decide)
              exact ⟨⟨a₁, mem_inter.mpr ⟨(hsp₃.2.2 T h3).1, hab₁.2.1⟩⟩,
                ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp (hA₂_U₂ (mem_inter.mp hv).2)).1⟩⟩⟩
            · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(hsp₄.2.2 T h4).2.2]; decide)
              exact ⟨⟨b₁, mem_inter.mpr ⟨(hsp₄.2.2 T h4).1, hab₁.2.2⟩⟩,
                ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp (hB₂_U₂ (mem_inter.mp hv).2)).1⟩⟩⟩
        have hload : ∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ 1 := by
          intro e
          simp only [num, ← Finset.sum_filter]
          have hEq : ((Finset.univ : Finset (Finset V)).filter (fun T ↦ e ∈ triangleEdges T)).filter
              (fun T ↦ T ∈ T_all) = T_all.filter (fun T ↦ e ∈ triangleEdges T) := by
            ext T; simp [and_comm]
          rw [hEq, Finset.sum_const, smul_eq_mul, mul_one]
          exact Finset.card_le_one.mpr fun T₁ h₁ T₂ h₂ ↦ by
            by_contra hne
            exact Finset.disjoint_left.mp
              (card_inter_le_one_iff_disjoint_triangleEdges.mp
                (hp_all.1.2 (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hne))
              (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
        have hsum_num : ∑ T : Finset V, num T = T_all.card := by
          simp only [num, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter,
            Finset.sum_const, smul_eq_mul, mul_one]
        have hT_card_lb : n ≤ 2 * T_all.card + 12 := by
          have hc : T_all.card = EA₁.card + EB₁.card + (EA₂.card + EB₂.card) := by
            dsimp only [T_all]; rw [hp_all.2, hp12.2, hp34.2, hsp₁.1, hsp₂.1, hsp₃.1, hsp₄.1]
          rw [hc, hEA₁_card, hEB₁_card, hEA₂_card, hEB₂_card]
          omega
        have hle_pack := rational_cross_packing_bound_two_small H hn19 hn21 hfpack X₁ hX₂_le_X₁ hk2
          (m := 0) (by simpa using nuStar_nonneg Hᶜ) (by decide) le_rfl num hsupp hload
          (fun h0 ↦ by change B₁_edges.card = 0 at h0; omega)
        rw [Nat.cast_one, one_mul, ← Nat.cast_sum, hsum_num] at hle_pack
        have hk_eq2 : bipartiteCutDefect Hᶜ X₁ = 2 := by omega
        have hnat_ineq : 8 * T_all.card + (X₁.card - X₂.card) ^ 2 ≤ n + 8 := by
          have hreal : ((8 * T_all.card + (X₁.card - X₂.card) ^ 2 : ℕ) : ℝ) ≤ ((n + 8 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hX₂_le_X₁]
            rw [hk_eq2] at hle_pack
            push_cast at hle_pack ⊢
            linarith only [hle_pack]
          exact Nat.cast_le.mp hreal
        exact arith_both_unsat hn19 hn21 hsum_X h7_X₂ hX₂_le_X₁ hT_card_lb hnat_ineq
  · -- One side is saturated!
    have hone : (m₁ = B₁_edges.card ∧ m₂ < B₂_edges.card) ∨
        (m₂ = B₂_edges.card ∧ m₁ < B₁_edges.card) := by omega
    let X_σ := if m₁ = B₁_edges.card then X₁ else X₂
    let X_τ := if m₁ = B₁_edges.card then X₂ else X₁
    let B_σ := graphEdgesIn Hᶜ X_σ
    let B_τ := graphEdgesIn Hᶜ X_τ
    let cov_σ := B_σ.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
    let cov_τ := B_τ.filter (fun e ↦ ∃ T ∈ P_B, e ∈ triangleEdges T)
    let used_σ := X_σ.filter (fun z ↦ ∃ T ∈ P_B, z ∈ T)
    have hpair_στ : (X_τ = X₁ ∧ X_σ = X₂) ∨ (X_τ = X₂ ∧ X_σ = X₁) := by
      dsimp only [X_τ, X_σ]; split_ifs <;> simp
    have hdisj_στ : Disjoint X_τ X_σ := by
      rcases hpair_στ with ⟨hτ, hσ⟩ | ⟨hτ, hσ⟩ <;> rw [hτ, hσ]
      · exact hdisj_X
      · exact hdisj_X.symm
    have hX₂_le_σ : X₂.card ≤ X_σ.card := by
      rcases hpair_στ with ⟨_, hσ⟩ | ⟨_, hσ⟩
      · rw [hσ]
      · rw [hσ]; exact hX₂_le_X₁
    have hcov_σ_eq : cov_σ = B_σ := by
      dsimp only [cov_σ, B_σ, X_σ]
      by_cases h1 : m₁ = B₁_edges.card
      · simp only [h1, ↓reduceIte]
        exact Finset.eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcovB₁_card, h1])
      · simp only [h1, ↓reduceIte]
        have h2 : m₂ = B₂_edges.card := (hone.resolve_left fun h ↦ h1 h.1).1
        exact Finset.eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcovB₂_card, h2])
    have huncov_τ_pos : 0 < (B_τ \ cov_τ).card := by
      have hcov_τ_sub : cov_τ ⊆ B_τ := filter_subset _ _
      have h1 := Finset.card_sdiff_add_card_eq_card hcov_τ_sub
      dsimp only [cov_τ, B_τ, X_τ] at h1 ⊢
      by_cases hm1_eq : m₁ = B₁_edges.card
      · simp only [hm1_eq, ↓reduceIte] at h1 ⊢
        have hlt : m₂ < B₂_edges.card := (hone.resolve_right fun h ↦ by omega).2
        rw [hcovB₂_card] at h1; change m₂ < (graphEdgesIn Hᶜ X₂).card at hlt; omega
      · simp only [hm1_eq, ↓reduceIte] at h1 ⊢
        have hlt : m₁ < B₁_edges.card := (hone.resolve_left fun h ↦ hm1_eq h.1).2
        rw [hcovB₁_card] at h1; change m₁ < (graphEdgesIn Hᶜ X₁).card at hlt; omega
    have hX_σ_clean : ∀ u ∈ X_σ \ used_σ, ∀ v ∈ X_σ \ used_σ, u ≠ v → H.Adj u v := by
      intro u hu v hv huv; by_contra hnr
      have hbl : s(u, v) ∈ B_σ :=
        mem_inter.mpr ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨huv, hnr⟩),
          mem_intraEdges_iff.mpr ⟨huv, (mem_sdiff.mp hu).1, (mem_sdiff.mp hv).1⟩⟩
      rw [← hcov_σ_eq, mem_filter] at hbl
      obtain ⟨T, hTP, heT⟩ := hbl.2
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, T, hTP,
        (mem_triangleEdges_iff.mp heT).2.1⟩)
    have hused_σ_sub : used_σ ⊆ X_σ := filter_subset _ _
    have hused_σ_le : used_σ.card ≤ 2 * P_B.card := by
      have hsub : used_σ ⊆ P_B.biUnion (fun T ↦ T ∩ X_σ) := by
        intro v hv; obtain ⟨T, hTP, hvT⟩ := (mem_filter.mp hv).2
        exact mem_biUnion.mpr ⟨T, hTP, mem_inter.mpr ⟨hvT, (mem_filter.mp hv).1⟩⟩
      calc
        used_σ.card ≤ (P_B.biUnion (fun T ↦ T ∩ X_σ)).card := Finset.card_le_card hsub
        _ ≤ ∑ T ∈ P_B, (T ∩ X_σ).card := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ P_B, 2 := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            have hcr := crossTriangle_unique_intra_edge hdisj_X huniv_X
              (hPB_valid.1.1 T hT).card_eq (hPB_valid.2.1 T hT)
            rcases hpair_στ with ⟨_, hσ⟩ | ⟨_, hσ⟩ <;> rw [hσ] <;>
              (rcases hcr with ⟨hc1, hc2, _, _⟩ | ⟨hc1, hc2, _, _⟩ <;> omega)
        _ = 2 * P_B.card := by simp [mul_comm]
    have hno_common_στ : ∀ {a b : V}, s(a, b) ∈ B_τ →
        (¬ ∃ T ∈ P_B, s(a, b) ∈ triangleEdges T) →
        ∀ v ∈ X_σ \ used_σ, s(a, v) ∉ M → s(b, v) ∉ M → H.Adj a v ∨ H.Adj b v := by
      intro a b hab hnot v hv hMa hMb
      dsimp only [B_τ, X_τ, X_σ, used_σ] at hab hv
      by_cases h1 : m₁ = B₁_edges.card
      · simp only [h1, ↓reduceIte] at hab hv
        exact hno_common_gen (Or.inr ⟨rfl, rfl⟩) hab hnot v hv hMa hMb
      · simp only [h1, ↓reduceIte] at hab hv
        exact hno_common_gen (Or.inl ⟨rfl, rfl⟩) hab hnot v hv hMa hMb
    obtain ⟨e₀, he₀_mem⟩ := Finset.card_pos.mp huncov_τ_pos
    have he₀ := mem_sdiff.mp he₀_mem
    induction e₀ using Sym2.ind with
    | _ a₀ b₀ =>
      have hab₀ := mem_intraEdges_iff.mp (mem_inter.mp he₀.1).2
      have hnot₀ : ¬ ∃ T ∈ P_B, s(a₀, b₀) ∈ triangleEdges T :=
        fun h ↦ he₀.2 (mem_filter.mpr ⟨he₀.1, h⟩)
      -- Full red neighborhoods inside `X_σ \ used_σ` (without excluding `M`!)
      let A := (X_σ \ used_σ).filter (fun v ↦ H.Adj a₀ v)
      let B := ((X_σ \ used_σ).filter (fun v ↦ H.Adj b₀ v)) \ A
      have hA_sub : A ⊆ X_σ \ used_σ := filter_subset _ _
      have hB_sub : B ⊆ X_σ \ used_σ := Subset.trans sdiff_subset (filter_subset _ _)
      have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
      have hrem_sub_M : (X_σ \ used_σ) \ (A ∪ B) ⊆
          (X_σ \ used_σ).filter (fun v ↦ s(a₀, v) ∈ M) ∪
          (X_σ \ used_σ).filter (fun v ↦ s(b₀, v) ∈ M) := by
        intro v hv
        have hvs := mem_sdiff.mp hv
        by_cases hMa : s(a₀, v) ∈ M
        · exact mem_union_left _ (mem_filter.mpr ⟨hvs.1, hMa⟩)
        · by_cases hMb : s(b₀, v) ∈ M
          · exact mem_union_right _ (mem_filter.mpr ⟨hvs.1, hMb⟩)
          · exfalso
            rcases hno_common_στ he₀.1 hnot₀ v hvs.1 hMa hMb with ha | hb
            · exact hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, ha⟩))
            · exact hvs.2 (mem_union_right _ (mem_sdiff.mpr
                ⟨mem_filter.mpr ⟨hvs.1, hb⟩, fun hA ↦ hvs.2 (mem_union_left _ hA)⟩))
      have hrem_le2 : ((X_σ \ used_σ) \ (A ∪ B)).card ≤ 2 :=
        (Finset.card_le_card hrem_sub_M).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (isCrossMatching_partner_card_le_one hM a₀ _)
            (isCrossMatching_partner_card_le_one hM b₀ _)))
      have hcard_AB : X_σ.card ≤ A.card + B.card + used_σ.card + 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (union_subset hA_sub hB_sub)
        rw [card_union_of_disjoint hdisj_AB] at h1
        have h2 := Finset.card_sdiff_add_card_eq_card hused_σ_sub
        omega
      have ha_notA : a₀ ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj_στ hab₀.2.1 (mem_sdiff.mp (hA_sub h)).1
      have hb_notB : b₀ ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj_στ hab₀.2.2 (mem_sdiff.mp (hB_sub h)).1
      obtain ⟨r₁, num₁, hr₁, hsupp₁, hload₁, _, hwt₁, _⟩ :=
        exists_clique_star_rational_packing H ha_notA
          (fun u hu v hv ↦ hX_σ_clean u (hA_sub hu) v (hA_sub hv))
          (fun u hu ↦ (mem_filter.mp hu).2)
      obtain ⟨r₂, num₂, hr₂, hsupp₂, hload₂, _, hwt₂, _⟩ :=
        exists_clique_star_rational_packing H hb_notB
          (fun u hu v hv ↦ hX_σ_clean u (hB_sub hu) v (hB_sub hv))
          (fun u hu ↦ (mem_filter.mp (mem_sdiff.mp hu).1).2)
      have hdisj_verts : Disjoint (insert a₀ A) (insert b₀ B) := by
        rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or, Finset.disjoint_insert_right]
        exact ⟨⟨hab₀.1, fun h ↦ Finset.disjoint_left.mp hdisj_στ hab₀.2.1 (mem_sdiff.mp (hB_sub h)).1⟩,
          fun h ↦ Finset.disjoint_left.mp hdisj_στ hab₀.2.2 (mem_sdiff.mp (hA_sub h)).1, hdisj_AB⟩
      let r := r₁ * r₂
      let num : Finset V → ℕ := fun T ↦ r₂ * num₁ T + r₁ * num₂ T
      have hcross_of_star : ∀ {ap : V} {U_sub : Finset V} {u v : V},
          ap ∈ X_τ → U_sub ⊆ X_σ \ used_σ → u ∈ U_sub → v ∈ U_sub → u ≠ v →
          IsCrossTriangle X₁ X₂ ({ap, u, v} : Finset V) ∧ (({ap, u, v} : Finset V) ∩ X_σ).card = 2 := by
        intro ap U_sub u v hapX hU hu hv huv
        have huσ : u ∈ X_σ := (mem_sdiff.mp (hU hu)).1
        have hvσ : v ∈ X_σ := (mem_sdiff.mp (hU hv)).1
        have hap_not : ap ∉ X_σ := Finset.disjoint_left.mp hdisj_στ hapX
        have hinter_eq : ({ap, u, v} : Finset V) ∩ X_σ = {u, v} := by
          ext z; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl | rfl, hz⟩; exact False.elim (hap_not hz); exact Or.inl rfl; exact Or.inr rfl,
            by rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), huσ⟩; exact ⟨Or.inr (Or.inr rfl), hvσ⟩⟩
        refine ⟨?_, by rw [hinter_eq, card_pair huv]⟩
        rcases hpair_στ with ⟨hτ1, hσ2⟩ | ⟨hτ2, hσ1⟩
        · rw [← hτ1, ← hσ2]; exact ⟨⟨ap, mem_inter.mpr ⟨by simp, hapX⟩⟩, ⟨u, mem_inter.mpr ⟨by simp, huσ⟩⟩⟩
        · rw [← hσ1, ← hτ2]; exact ⟨⟨u, mem_inter.mpr ⟨by simp, huσ⟩⟩, ⟨ap, mem_inter.mpr ⟨by simp, hapX⟩⟩⟩
      have hsupp : ∀ T, num T ≠ 0 →
          H.IsNClique 3 T ∧ IsCrossTriangle X₁ X₂ T ∧ (T ∩ X_σ).card = 2 := by
        intro T hne
        by_cases h1 : num₁ T = 0
        · have h2 : num₂ T ≠ 0 := fun h0 ↦ by simp [num, h1, h0] at hne
          obtain ⟨u, hu, v, hv, huv, rfl, hcl⟩ := hsupp₂ T h2
          exact ⟨hcl, (hcross_of_star hab₀.2.2 hB_sub hu hv huv).1,
            (hcross_of_star hab₀.2.2 hB_sub hu hv huv).2⟩
        · obtain ⟨u, hu, v, hv, huv, rfl, hcl⟩ := hsupp₁ T h1
          exact ⟨hcl, (hcross_of_star hab₀.2.1 hA_sub hu hv huv).1,
            (hcross_of_star hab₀.2.1 hA_sub hu hv huv).2⟩
      have hload : ∀ e : Sym2 V, (∑ T : Finset V with e ∈ triangleEdges T, num T) ≤ r := by
        intro e; dsimp only [num, r]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        by_cases h1 : (∑ T : Finset V with e ∈ triangleEdges T, num₁ T) = 0
        · rw [h1, mul_zero, zero_add]; exact Nat.mul_le_mul_left r₁ (hload₂ e)
        · have h2 : (∑ T : Finset V with e ∈ triangleEdges T, num₂ T) = 0 := by
            obtain ⟨T₁, hT₁f, hT₁ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨u₁, hu₁, v₁, hv₁, _, rfl, _⟩ := hsupp₁ T₁ hT₁ne
            refine Finset.sum_eq_zero fun T₂ hT₂f ↦ ?_
            by_contra hT₂ne
            obtain ⟨u₂, hu₂, v₂, hv₂, _, rfl, _⟩ := hsupp₂ T₂ hT₂ne
            induction e using Sym2.ind with
            | _ x y =>
              have hte₁ := mem_triangleEdges_iff.mp (mem_filter.mp hT₁f).2
              have hte₂ := mem_triangleEdges_iff.mp (mem_filter.mp hT₂f).2
              have hx1 : x ∈ insert a₀ A := by
                have h := hte₁.2.1; simp only [mem_insert, mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem hu₁
                · exact mem_insert_of_mem hv₁
              have hx2 : x ∈ insert b₀ B := by
                have h := hte₂.2.1; simp only [mem_insert, mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem hu₂
                · exact mem_insert_of_mem hv₂
              exact Finset.disjoint_left.mp hdisj_verts hx1 hx2
          rw [h2, mul_zero, add_zero, mul_comm r₁ r₂]; exact Nat.mul_le_mul_left r₂ (hload₁ e)
      have hguard : B₁_edges.card = 0 → (∑ T : Finset V with (T ∩ X₁).card ≠ 2, num T) ≤ r := by
        intro hk1_0
        have hm1_eq : m₁ = B₁_edges.card := by omega
        have hσ1 : X_σ = X₁ := by dsimp only [X_σ]; simp only [hm1_eq, ↓reduceIte]
        have h0 : (∑ T : Finset V with (T ∩ X₁).card ≠ 2, num T) = 0 := by
          refine Finset.sum_eq_zero fun T hTf ↦ ?_
          by_contra hne
          have hc := (hsupp T hne).2.2; rw [hσ1] at hc
          exact (mem_filter.mp hTf).2 hc
        rw [h0]; omega
      have hwt_num : 2 * (∑ T : Finset V, (num T : ℝ)) =
          (r : ℝ) * ((A.card : ℝ) + (B.card : ℝ) -
            (if A.card = 1 then (1 : ℝ) else 0) - (if B.card = 1 then (1 : ℝ) else 0)) := by
        dsimp only [num, r]
        simp_rw [Nat.cast_add, Nat.cast_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        nlinarith only [hwt₁, hwt₂]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.mul_pos hr₁ hr₂)
      by_cases hm1 : P_B.card = 1
      · -- `P_B.card = 1`, `k = 2`: `A.card + B.card ≥ X₂.card - 4 ≥ 3`, so `2 * wt / r ≥ X₂.card - 5`!
        have hk_eq2 : bipartiteCutDefect Hᶜ X₁ = 2 := by omega
        have hm_nu : ((1 : ℕ) : ℝ) ≤ nuStar Hᶜ := by
          rw [← hm1, ← fractionalWeight_indicatorPacking P_B]
          exact hPB_valid.1.isFractionalTrianglePacking.fractionalWeight_le_nuStar
        have hle_pack := rational_cross_packing_bound_two_small H hn19 hn21 hfpack X₁ hX₂_le_X₁ hk2
          hm_nu (by decide) (Nat.mul_pos hr₁ hr₂) num
          (fun T h ↦ ⟨(hsupp T h).1, (hsupp T h).2.1⟩) hload hguard
        rw [hwt_num] at hle_pack
        have hdiv := le_of_mul_le_mul_left hle_pack hr_pos
        have hge3 : 3 ≤ A.card + B.card := by omega
        have hpen : (if A.card = 1 then (1 : ℝ) else 0) + (if B.card = 1 then (1 : ℝ) else 0) ≤ 1 := by
          by_cases ha1 : A.card = 1 <;> by_cases hb1 : B.card = 1
          · omega
          · simp [ha1, hb1]
          · simp [ha1, hb1]
          · simp [ha1, hb1]
        have hlb : (X₂.card : ℝ) - 5 ≤ (A.card : ℝ) + (B.card : ℝ) -
            (if A.card = 1 then (1 : ℝ) else 0) - (if B.card = 1 then (1 : ℝ) else 0) := by
          have hc := Nat.cast_le (α := ℝ).mpr (show X₂.card ≤ A.card + B.card + 4 by omega)
          push_cast at hc; linarith only [hc, hpen]
        have hnat_ineq : 4 * X₂.card + (X₁.card - X₂.card) ^ 2 ≤ n + 16 := by
          have hreal : ((4 * X₂.card + (X₁.card - X₂.card) ^ 2 : ℕ) : ℝ) ≤ ((n + 16 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hX₂_le_X₁]
            rw [hk_eq2] at hdiv
            push_cast at hdiv ⊢
            linarith only [hdiv, hlb]
          exact Nat.cast_le.mp hreal
        exact arith_one_m1 hn19 hn21 hsum_X h7_X₂ hX₂_le_X₁ hnat_ineq
      · -- `P_B.card = 0`, `k ∈ {1, 2}` (`used_σ = ∅`)!
        have hm0 : P_B.card = 0 := by omega
        have hused0 : used_σ.card = 0 := by omega
        have hge5 : 5 ≤ A.card + B.card := by omega
        have hpen : (if A.card = 1 then (1 : ℝ) else 0) + (if B.card = 1 then (1 : ℝ) else 0) ≤ 1 := by
          by_cases ha1 : A.card = 1 <;> by_cases hb1 : B.card = 1
          · omega
          · simp [ha1, hb1]
          · simp [ha1, hb1]
          · simp [ha1, hb1]
        by_cases hfull : ((X_σ \ used_σ) \ (A ∪ B)).card = 0
        · -- Subcase A: `A ∪ B = X_σ`, so `A.card + B.card = X_σ.card ≥ X₂.card` (`2 * wt / r ≥ X₂.card - 1`)!
          have hAB_full : X₂.card ≤ A.card + B.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card (union_subset hA_sub hB_sub)
            rw [card_union_of_disjoint hdisj_AB, hfull] at h1
            have h2 := Finset.card_sdiff_add_card_eq_card hused_σ_sub
            omega
          have hle_pack := rational_cross_packing_bound_two_small H hn19 hn21 hfpack X₁ hX₂_le_X₁ hk2
            (m := 0) (by simpa using nuStar_nonneg Hᶜ) (by decide) (Nat.mul_pos hr₁ hr₂) num
            (fun T h ↦ ⟨(hsupp T h).1, (hsupp T h).2.1⟩) hload hguard
          rw [hwt_num] at hle_pack
          have hdiv := le_of_mul_le_mul_left hle_pack hr_pos
          have hlb : (X₂.card : ℝ) - 1 ≤ (A.card : ℝ) + (B.card : ℝ) -
              (if A.card = 1 then (1 : ℝ) else 0) - (if B.card = 1 then (1 : ℝ) else 0) := by
            have hc := Nat.cast_le (α := ℝ).mpr hAB_full
            push_cast at hc; linarith only [hc, hpen]
          have hnat_ineq : 4 * X₂.card + (X₁.card - X₂.card) ^ 2 ≤ n + 4 * bipartiteCutDefect Hᶜ X₁ + 4 := by
            have hreal : ((4 * X₂.card + (X₁.card - X₂.card) ^ 2 : ℕ) : ℝ) ≤
                ((n + 4 * bipartiteCutDefect Hᶜ X₁ + 4 : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_pow, Nat.cast_sub hX₂_le_X₁]
              push_cast at hdiv ⊢
              linarith only [hdiv, hlb]
            exact Nat.cast_le.mp hreal
          exact arith_one_subA hn19 hn21 hsum_X h7_X₂ hX₂_le_X₁ hk2 hnat_ineq
        · -- Subcase B: `∃ v ∈ (X_σ \ used_σ) \ (A ∪ B)` -> `{a₀, b₀, v}` is a blue 3-clique in `Hᶜ` (`1 ≤ nuStar Hᶜ`)!
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hfull)
          have hvs := mem_sdiff.mp hv
          have hvσ : v ∈ X_σ := (mem_sdiff.mp hvs.1).1
          have hnot_av : ¬ H.Adj a₀ v := fun h ↦ hvs.2 (mem_union_left _ (mem_filter.mpr ⟨hvs.1, h⟩))
          have hnot_bv : ¬ H.Adj b₀ v := fun h ↦ hvs.2 (mem_union_right _
            (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvs.1, h⟩, fun hA ↦ hvs.2 (mem_union_left _ hA)⟩))
          have ha_ne_v : a₀ ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj_στ hab₀.2.1 (h ▸ hvσ)
          have hb_ne_v : b₀ ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj_στ hab₀.2.2 (h ▸ hvσ)
          have hblue_cl : Hᶜ.IsNClique 3 ({a₀, b₀, v} : Finset V) :=
            is3Clique_iff.mpr ⟨a₀, b₀, v, mem_edgeFinset.mp (mem_inter.mp he₀.1).1,
              (compl_adj H a₀ v).mpr ⟨ha_ne_v, hnot_av⟩,
              (compl_adj H b₀ v).mpr ⟨hb_ne_v, hnot_bv⟩, rfl⟩
          have h1_nu : ((1 : ℕ) : ℝ) ≤ nuStar Hᶜ := by
            have hpack1 : IsTrianglePacking Hᶜ ({{a₀, b₀, v}} : Finset (Finset V)) :=
              ⟨fun T hT ↦ (mem_singleton.mp hT) ▸ hblue_cl,
               fun _ h1 _ h2 hne ↦ False.elim (hne ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm))⟩
            have hw := hpack1.isFractionalTrianglePacking.fractionalWeight_le_nuStar
            rw [fractionalWeight_indicatorPacking, card_singleton] at hw
            exact_mod_cast hw
          have hle_pack := rational_cross_packing_bound_two_small H hn19 hn21 hfpack X₁ hX₂_le_X₁ hk2
            h1_nu (by decide) (Nat.mul_pos hr₁ hr₂) num
            (fun T h ↦ ⟨(hsupp T h).1, (hsupp T h).2.1⟩) hload hguard
          rw [hwt_num] at hle_pack
          have hdiv := le_of_mul_le_mul_left hle_pack hr_pos
          have hlb : (X₂.card : ℝ) - 3 ≤ (A.card : ℝ) + (B.card : ℝ) -
              (if A.card = 1 then (1 : ℝ) else 0) - (if B.card = 1 then (1 : ℝ) else 0) := by
            have hc := Nat.cast_le (α := ℝ).mpr (show X₂.card ≤ A.card + B.card + 2 by omega)
            push_cast at hc; linarith only [hc, hpen]
          have hnat_ineq : 4 * X₂.card + (X₁.card - X₂.card) ^ 2 ≤ n + 4 * bipartiteCutDefect Hᶜ X₁ := by
            have hreal : ((4 * X₂.card + (X₁.card - X₂.card) ^ 2 : ℕ) : ℝ) ≤
                ((n + 4 * bipartiteCutDefect Hᶜ X₁ : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_pow, Nat.cast_sub hX₂_le_X₁]
              push_cast at hdiv ⊢
              linarith only [hdiv, hlb]
            exact Nat.cast_le.mp hreal
          exact arith_one_subB hn19 hn21 hsum_X h7_X₂ hX₂_le_X₁ hk2 hnat_ineq

/-! ### Unified Inductive Step $n \to n + 1$ for $18 \le n \le 21$ from `HasCoverKProperty` -/

private lemma union_trianglePacking_of_inter_le_one' {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {Q₁ Q₂ : Finset (Finset V)} {Z₁ Z₂ : Finset V}
    (hq₁ : IsTrianglePacking G Q₁) (hq₂ : IsTrianglePacking G Q₂)
    (hz₁ : ∀ T ∈ Q₁, T ⊆ Z₁) (hz₂ : ∀ T ∈ Q₂, T ⊆ Z₂)
    (hint : (Z₁ ∩ Z₂).card ≤ 1) :
    IsTrianglePacking G (Q₁ ∪ Q₂) ∧ (Q₁ ∪ Q₂).card = Q₁.card + Q₂.card := by
  have hdQ : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]; intro T h1 h2
    have hc3 : T.card = 3 := (hq₁.1 T h1).card_eq
    have hle := (Finset.card_le_card (subset_inter (hz₁ T h1) (hz₂ T h2))).trans hint
    omega
  refine ⟨⟨fun T hT ↦ (mem_union.mp hT).elim (hq₁.1 T) (hq₂.1 T), ?_⟩, card_union_of_disjoint hdQ⟩
  intro T₁ h₁ T₂ h₂ hne
  rcases mem_union.mp h₁ with h1a | h1b <;> rcases mem_union.mp h₂ with h2a | h2b
  · exact hq₁.2 h1a h2a hne
  · exact (Finset.card_le_card (inter_subset_inter (hz₁ T₁ h1a) (hz₂ T₂ h2b))).trans hint
  · rw [inter_comm]; exact (Finset.card_le_card (inter_subset_inter (hz₁ T₂ h2a) (hz₂ T₁ h1b))).trans hint
  · exact hq₂.2 h1b h2b hne

private lemma card_graphEdgesIn_map_succAbove' {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (u : Fin (n + 1)) (S : Finset (Fin n)) :
    (graphEdgesIn G (S.map u.succAboveEmb)).card =
      (graphEdgesIn (deleteVertex G u) S).card := by
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map u.succAboveEmb e) ?_ ?_ ?_
  · intro e he
    have hm := mem_inter.mp he
    induction e using Sym2.ind with
    | _ i j =>
      have hin := mem_intraEdges_iff.mp hm.2
      have hadj : G.Adj (u.succAbove i) (u.succAbove j) := mem_edgeFinset.mp hm.1
      exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨u.succAboveEmb.injective.ne hin.1,
          mem_map_of_mem _ hin.2.1, mem_map_of_mem _ hin.2.2⟩⟩
  · intro e₁ _ e₂ _ hEq; exact Sym2.map.injective u.succAboveEmb.injective hEq
  · intro e he
    have hm := mem_inter.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have hin := mem_intraEdges_iff.mp hm.2
      obtain ⟨i, hiS, rfl⟩ := mem_map.mp hin.2.1
      obtain ⟨j, hjS, rfl⟩ := mem_map.mp hin.2.2
      have hij : i ≠ j := fun h ↦ hin.1 (congrArg u.succAboveEmb h)
      have hadj : (deleteVertex G u).Adj i j := mem_edgeFinset.mp hm.1
      exact ⟨s(i, j), mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨hij, hiS, hjS⟩⟩, rfl⟩

private lemma card_graphEdgesIn_insert_map_succAbove' {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (u : Fin (n + 1)) (S : Finset (Fin n)) :
    (graphEdgesIn G (insert u (S.map u.succAboveEmb))).card =
      (graphEdgesIn (deleteVertex G u) S).card +
        (S.filter (fun i ↦ G.Adj u (u.succAbove i))).card := by
  classical
  let E_all := graphEdgesIn G (insert u (S.map u.succAboveEmb))
  let E_no_u := graphEdgesIn G (S.map u.succAboveEmb)
  let E_u := E_all.filter (fun e ↦ u ∈ e)
  have hpart : E_all = E_no_u ∪ E_u := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [E_all, E_no_u, E_u, graphEdgesIn, mem_union, mem_filter, mem_inter,
        mem_intraEdges_iff, mem_insert, Sym2.mem_iff]
      constructor
      · rintro ⟨hedge, hxy, hx, hy⟩
        by_cases hu : u = x ∨ u = y
        · exact Or.inr ⟨⟨hedge, hxy, hx, hy⟩, hu⟩
        · simp only [not_or] at hu
          exact Or.inl ⟨hedge, hxy, hx.resolve_left (Ne.symm hu.1), hy.resolve_left (Ne.symm hu.2)⟩
      · rintro (⟨hedge, hxy, hx, hy⟩ | ⟨h, _⟩)
        · exact ⟨hedge, hxy, Or.inr hx, Or.inr hy⟩
        · exact h
  have hdisj : Disjoint E_no_u E_u := by
    rw [Finset.disjoint_left]; intro e hno hu
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := mem_intraEdges_iff.mp (mem_inter.mp hno).2
      rcases Sym2.mem_iff.mp (mem_filter.mp hu).2 with rfl | rfl
      · exact notMem_map_succAbove u S hxy.2.1
      · exact notMem_map_succAbove u S hxy.2.2
  have hEu_card : E_u.card = (S.filter (fun i ↦ G.Adj u (u.succAbove i))).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ s(u, u.succAbove i)) ?_ ?_ ?_
    · intro i hi
      have hf := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_edgeFinset.mpr hf.2,
        mem_intraEdges_iff.mpr ⟨(Fin.succAbove_ne u i).symm, mem_insert_self _ _,
          mem_insert_of_mem (mem_map_of_mem _ hf.1)⟩⟩, by simp⟩
    · intro i₁ _ i₂ _ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact u.succAboveEmb.injective h
      · exact False.elim ((Fin.succAbove_ne u i₂) h.symm)
    · intro e he
      have hf := mem_filter.mp he
      have hm := mem_inter.mp hf.1
      induction e using Sym2.ind with
      | _ x y =>
        have hin := mem_intraEdges_iff.mp hm.2
        have hadj := mem_edgeFinset.mp hm.1
        rcases Sym2.mem_iff.mp hf.2 with rfl | rfl
        · rcases mem_insert.mp hin.2.2 with rfl | hyS
          · exact False.elim (hin.1 rfl)
          · obtain ⟨i, hiS, rfl⟩ := mem_map.mp hyS
            exact ⟨i, mem_filter.mpr ⟨hiS, hadj⟩, rfl⟩
        · rcases mem_insert.mp hin.2.1 with rfl | hxS
          · exact False.elim (hin.1 rfl)
          · obtain ⟨i, hiS, rfl⟩ := mem_map.mp hxS
            exact ⟨i, mem_filter.mpr ⟨hiS, hadj.symm⟩, Sym2.eq_swap⟩
  change E_all.card = _
  rw [hpart, card_union_of_disjoint hdisj, hEu_card, card_graphEdgesIn_map_succAbove']

private lemma blue_lifting_nuStar_ge_of_cover {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (u : Fin (n + 1))
    {X : Finset (Fin n)} (hcov : HasCoverKProperty (deleteVertex G u) X)
    (M₀ : Finset (Sym2 (Fin n)))
    (hM₀_cross : IsCrossMatching X (Finset.univ \ X) M₀)
    (hM₀_blue : ∀ e ∈ M₀, e ∈ (deleteVertex G u)ᶜ.edgeFinset)
    (hM₀_u : ∀ e ∈ M₀, ∀ i ∈ e, Gᶜ.Adj u (u.succAbove i)) :
    (((bipartiteCutDefect (deleteVertex G u)ᶜ X + M₀.card : ℕ)) : ℝ) ≤ nuStar Gᶜ := by
  classical
  let H := deleteVertex G u
  obtain ⟨P_B0, hPB0_pack, hPB0_avoid, hPB0_card⟩ := hcov.2.2.2 M₀ hM₀_cross
  let pushT (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map u.succAboveEmb
  let P_B : Finset (Finset (Fin (n + 1))) := P_B0.image pushT
  have hpush_inj : Set.InjOn pushT (P_B0 : Set (Finset (Fin n))) :=
    fun _ _ _ _ h ↦ Finset.map_injective u.succAboveEmb h
  have hPB_card : P_B.card = bipartiteCutDefect Hᶜ X :=
    (Finset.card_image_of_injOn hpush_inj).trans hPB0_card
  have hPB_pack : IsTrianglePacking Gᶜ P_B := by
    refine ⟨?_, ?_⟩
    · intro T hT
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
      have hcl := hPB0_pack.1 S hS
      rw [isNClique_iff]
      refine ⟨?_, by rw [card_map, hcl.card_eq]⟩
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      have hij : i ≠ j := fun h ↦ hxy (congrArg u.succAboveEmb h)
      have hadj : (deleteVertex Gᶜ u).Adj i j := by
        rw [deleteVertex_compl]; exact hcl.isClique hi hj hij
      exact hadj
    · intro T₁ h₁ T₂ h₂ hne
      obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp h₁
      obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp h₂
      have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg pushT h)
      have hEq : pushT S₁ ∩ pushT S₂ = (S₁ ∩ S₂).map u.succAboveEmb := (Finset.map_inter S₁ S₂).symm
      rw [hEq, card_map]
      exact hPB0_pack.2 hS₁ hS₂ hSne
  let N_B : Finset (Fin (n + 1)) :=
    (Finset.univ.filter (fun i : Fin n ↦ Gᶜ.Adj u (u.succAbove i))).map u.succAboveEmb
  let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
    ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
  let M_lift : Finset (Sym2 (Fin (n + 1))) := M₀.map symEmb
  have hM_sub : M_lift ⊆ intraEdges N_B := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hne_ij : i ≠ j := ((deleteVertex G u)ᶜ.ne_of_adj (mem_edgeFinset.mp (hM₀_blue _ he₀)))
      exact mem_intraEdges_iff.mpr ⟨u.succAboveEmb.injective.ne hne_ij,
        mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hM₀_u s(i, j) he₀ i (by simp)⟩),
        mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hM₀_u s(i, j) he₀ j (by simp)⟩)⟩
  have hM_disj : ∀ e₁ ∈ M_lift, ∀ e₂ ∈ M_lift, e₁ ≠ e₂ →
      ∀ v : Fin (n + 1), ¬ (v ∈ e₁ ∧ v ∈ e₂) := by
    intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    obtain ⟨f₁, hf₁, rfl⟩ := mem_map.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := mem_map.mp he₂
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (congrArg symEmb h)
    have hv_ne_u : v ≠ u := by
      induction f₁ using Sym2.ind with
      | _ i j => rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> exact Fin.succAbove_ne u _
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hv_ne_u
    have hk₁ : k ∈ f₁ := by
      induction f₁ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₁ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    have hk₂ : k ∈ f₂ := by
      induction f₂ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₂ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    exact hM₀_cross.2 f₁ hf₁ f₂ hf₂ hfne k ⟨hk₁, hk₂⟩
  have hM_blue_lift : ∀ e ∈ M_lift, e ∈ Gᶜ.edgeFinset := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hadj : (deleteVertex Gᶜ u).Adj i j := by
        rw [deleteVertex_compl]; exact mem_edgeFinset.mp (hM₀_blue _ he₀)
      exact mem_edgeFinset.mpr hadj
  have hu_adj_NB : ∀ v ∈ N_B, Gᶜ.Adj u v := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := mem_map.mp hv; exact (mem_filter.mp hi).2
  have hsp := attach_pairs_trianglePacking Gᶜ (notMem_map_succAbove u _)
    hM_sub hM_disj hM_blue_lift hu_adj_NB
  let P_M := M_lift.image (fun e ↦ Finset.univ.filter (fun z ↦ z = u ∨ z ∈ e))
  have hdisj_BM : Disjoint P_B P_M := by
    rw [Finset.disjoint_left]; intro T hB hM
    obtain ⟨S, _, rfl⟩ := mem_image.mp hB
    exact notMem_map_succAbove u S (hsp.2.2 _ hM).1
  have hunion_pack : IsTrianglePacking Gᶜ (P_B ∪ P_M) := by
    refine ⟨fun T hT ↦ (mem_union.mp hT).elim (hPB_pack.1 T) (hsp.2.1.1 T), ?_⟩
    intro T₁ h₁ T₂ h₂ hne
    have hcross_disj : ∀ {TB TM : Finset (Fin (n + 1))}, TB ∈ P_B → TM ∈ P_M →
        (TB ∩ TM).card ≤ 1 := by
      intro TB TM hTB hTM
      rw [card_inter_le_one_iff_disjoint_triangleEdges, Finset.disjoint_left]
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hTB
      obtain ⟨e_l, he_l, rfl⟩ := mem_image.mp hTM
      obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he_l
      intro e he1 he2
      induction e₀ using Sym2.ind with
      | _ i₀ j₀ =>
        induction e using Sym2.ind with
        | _ x y =>
          have hte1 := mem_triangleEdges_iff.mp he1
          have hte2 := mem_triangleEdges_iff.mp he2
          obtain ⟨i, hiS, rfl⟩ := mem_map.mp hte1.2.1
          obtain ⟨j, hjS, rfl⟩ := mem_map.mp hte1.2.2
          have hij : i ≠ j := fun h ↦ hte1.1 (congrArg u.succAboveEmb h)
          have hx_in : u.succAbove i ∈ s(u.succAbove i₀, u.succAbove j₀) :=
            ((mem_filter.mp hte2.2.1).2).resolve_left (Fin.succAbove_ne u i)
          have hy_in : u.succAbove j ∈ s(u.succAbove i₀, u.succAbove j₀) :=
            ((mem_filter.mp hte2.2.2).2).resolve_left (Fin.succAbove_ne u j)
          have heq_s : s(i, j) = s(i₀, j₀) := by
            rcases Sym2.mem_iff.mp hx_in with hxi | hxj <;>
              rcases Sym2.mem_iff.mp hy_in with hyi | hyj
            · exact False.elim (hij ((u.succAboveEmb.injective hxi).trans
                (u.succAboveEmb.injective hyi).symm))
            · rw [u.succAboveEmb.injective hxi, u.succAboveEmb.injective hyj]
            · rw [u.succAboveEmb.injective hxj, u.succAboveEmb.injective hyi, Sym2.eq_swap]
            · exact False.elim (hij ((u.succAboveEmb.injective hxj).trans
                (u.succAboveEmb.injective hyj).symm))
          exact hPB0_avoid S hS s(i, j) (mem_triangleEdges_iff.mpr ⟨hij, hiS, hjS⟩) (heq_s ▸ he₀)
    rcases mem_union.mp h₁ with h1B | h1M <;> rcases mem_union.mp h₂ with h2B | h2M
    · exact hPB_pack.2 h1B h2B hne
    · exact hcross_disj h1B h2M
    · rw [inter_comm]; exact hcross_disj h2B h1M
    · exact hsp.2.1.2 h1M h2M hne
  have hcard_union : (P_B ∪ P_M).card = bipartiteCutDefect Hᶜ X + M₀.card := by
    rw [card_union_of_disjoint hdisj_BM, hPB_card, hsp.1, card_map]
  rw [← hcard_union, ← fractionalWeight_indicatorPacking (P_B ∪ P_M)]
  exact hunion_pack.isFractionalTrianglePacking.fractionalWeight_le_nuStar

private lemma graphEdgesIn_mono' {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {W S : Finset V} (hWS : W ⊆ S) :
    graphEdgesIn H W ⊆ graphEdgesIn H S := by
  intro e he
  have hm := mem_inter.mp he
  induction e using Sym2.ind with
  | _ x y =>
    have hin := mem_intraEdges_iff.mp hm.2
    exact mem_inter.mpr ⟨hm.1, mem_intraEdges_iff.mpr ⟨hin.1, hWS hin.2.1, hWS hin.2.2⟩⟩

private lemma lift_pairs_succAbove' {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (u : Fin (n + 1))
    {W : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hsub : E ⊆ graphEdgesIn (deleteVertex G u) W)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂)) :
    let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
      ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
    E.map symEmb ⊆ graphEdgesIn G (W.map u.succAboveEmb) ∧
    (∀ e₁ ∈ E.map symEmb, ∀ e₂ ∈ E.map symEmb, e₁ ≠ e₂ →
      ∀ v : Fin (n + 1), ¬ (v ∈ e₁ ∧ v ∈ e₂)) := by
  let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
    ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hm := mem_inter.mp (hsub he₀)
      have hin := mem_intraEdges_iff.mp hm.2
      have hadj : G.Adj (u.succAbove i) (u.succAbove j) := mem_edgeFinset.mp hm.1
      exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨u.succAboveEmb.injective.ne hin.1,
          mem_map_of_mem _ hin.2.1, mem_map_of_mem _ hin.2.2⟩⟩
  · intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
    obtain ⟨f₁, hf₁, rfl⟩ := mem_map.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := mem_map.mp he₂
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (congrArg symEmb h)
    have hv_ne_u : v ≠ u := by
      induction f₁ using Sym2.ind with
      | _ i j => rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> exact Fin.succAbove_ne u _
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hv_ne_u
    have hq₁ : q ∈ f₁ := by
      induction f₁ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₁ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    have hq₂ : q ∈ f₂ := by
      induction f₂ using Sym2.ind with
      | _ i j =>
        rcases Sym2.mem_iff.mp hv₂ with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (u.succAboveEmb.injective h))
        · exact Sym2.mem_iff.mpr (Or.inr (u.succAboveEmb.injective h))
    exact hdisj f₁ hf₁ f₂ hf₂ hfne q ⟨hq₁, hq₂⟩

/-- Red matching inside `W` with exact half-size `W.card / 2` when `W` has zero blue edges. -/
private lemma exists_red_matching_in_subset_exact {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V) :
    ∃ E : Finset (Sym2 V),
      E ⊆ graphEdgesIn H W ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) ∧
      W.card ≤ 2 * E.card + (graphEdgesIn Hᶜ W).card + 1 ∧
      ((graphEdgesIn Hᶜ W).card = 0 → E.card = W.card / 2) := by
  classical
  obtain ⟨C, hCW, hC_card, hC_cov⟩ :=
    exists_vertex_cover_le_card W (graphEdgesIn Hᶜ W) inter_subset_right
  obtain ⟨E, hE_intra, hE_card, hE_disj⟩ := exists_disjoint_pairs (W \ C)
  have hE_red : E ⊆ graphEdgesIn H W := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hm := mem_intraEdges_iff.mp (hE_intra he)
      have hadj : H.Adj u v := by
        by_contra hnot
        exact hC_cov u hm.2.1 v hm.2.2 (mem_inter.mpr
          ⟨mem_edgeFinset.mpr ((compl_adj H u v).mpr ⟨hm.1, hnot⟩),
            mem_intraEdges_iff.mpr ⟨hm.1, (mem_sdiff.mp hm.2.1).1, (mem_sdiff.mp hm.2.2).1⟩⟩)
      exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
        mem_intraEdges_iff.mpr ⟨hm.1, (mem_sdiff.mp hm.2.1).1, (mem_sdiff.mp hm.2.2).1⟩⟩
  have hadd := Finset.card_sdiff_add_card_eq_card hCW
  refine ⟨E, hE_red, hE_disj, by omega, fun h0 ↦ ?_⟩
  have hC0 : C.card = 0 := by omega
  have hWC : (W \ C).card = W.card := by omega
  rw [hE_card, hWC]

/-- Claim 4.3 (`claim:full-matching`) for $18 \le n \le 21$ from `HasCoverKProperty`. -/
private lemma claim_full_matching_of_cover {n : ℕ} (hn18 : 18 ≤ n) (hn21 : n ≤ 21)
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (u : Fin (n + 1))
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    {X₁ : Finset (Fin n)} (hcov : HasCoverKProperty (deleteVertex G u) X₁) :
    let H := deleteVertex G u
    let X₂ := Finset.univ \ X₁
    let B₁ := X₁.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
    let B₂ := X₂.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
    ∃ M₀ : Finset (Sym2 (Fin n)),
      M₀ ⊆ crossEdges B₁ B₂ ∧
      (∀ e ∈ M₀, e ∈ Hᶜ.edgeFinset) ∧
      (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂)) ∧
      M₀.card = min B₁.card B₂.card := by
  classical
  let H := deleteVertex G u
  let X₂ := Finset.univ \ X₁
  let k := bipartiteCutDefect Hᶜ X₁
  let k₁ := (graphEdgesIn Hᶜ X₁).card
  let k₂ := (graphEdgesIn Hᶜ X₂).card
  let R₁ := X₁.filter (fun i ↦ G.Adj u (u.succAbove i))
  let B₁ := X₁.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  let R₂ := X₂.filter (fun i ↦ G.Adj u (u.succAbove i))
  let B₂ := X₂.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  have h7_2 : 7 ≤ X₂.card := hcov.1
  have hX₂_le_X₁ : X₂.card ≤ X₁.card := hcov.2.1
  have hk2 : k ≤ 2 := hcov.2.2.1
  have h7_1 : 7 ≤ X₁.card := le_trans h7_2 hX₂_le_X₁
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hdisj_B : Disjoint B₁ B₂ := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_X
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ, Fintype.card_fin] at h; change X₂.card + X₁.card = n at h; omega
  have hk_eq : k₁ + k₂ = k := (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  have hRB_part : ∀ (S : Finset (Fin n)),
      (S.filter (fun i ↦ G.Adj u (u.succAbove i))).card +
        (S.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))).card = S.card ∧
      Disjoint (S.filter (fun i ↦ G.Adj u (u.succAbove i)))
        (S.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))) := by
    intro S
    have hdisj_S : Disjoint (S.filter (fun i ↦ G.Adj u (u.succAbove i)))
        (S.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      exact ((compl_adj G u (u.succAbove i)).mp (mem_filter.mp hi2).2).2 (mem_filter.mp hi1).2
    refine ⟨?_, hdisj_S⟩
    rw [← card_union_of_disjoint hdisj_S]; congr 1; ext i
    simp only [mem_union, mem_filter, compl_adj]
    refine ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi, fun hi ↦ ?_⟩
    by_cases hadj : G.Adj u (u.succAbove i)
    · exact Or.inl ⟨hi, hadj⟩
    · exact Or.inr ⟨hi, (Fin.succAbove_ne u i).symm, hadj⟩
  have hRB₁ := hRB_part X₁
  have hRB₂ := hRB_part X₂
  change R₁.card + B₁.card = X₁.card ∧ Disjoint R₁ B₁ at hRB₁
  change R₂.card + B₂.card = X₂.card ∧ Disjoint R₂ B₂ at hRB₂
  let isValidM (M : Finset (Sym2 (Fin n))) : Prop :=
    M ⊆ crossEdges B₁ B₂ ∧
    (∀ e ∈ M, e ∈ Hᶜ.edgeFinset) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : Fin n, ¬ (v ∈ e₁ ∧ v ∈ e₂))
  let validMs : Finset (Finset (Sym2 (Fin n))) := Finset.univ.filter isValidM
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := validMs.exists_max_image Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty_subset _, by simp, by simp⟩⟩
  have hM₀ : isValidM M₀ := (mem_filter.mp hM₀_mem).2
  let m := M₀.card
  let U_M1 := B₁.filter (fun x ↦ ∃ e ∈ M₀, x ∈ e)
  let U_M2 := B₂.filter (fun y ↦ ∃ e ∈ M₀, y ∈ e)
  have hUM_card : U_M1.card = m ∧ U_M2.card = m := by
    have h1 : ∀ (B_side B_other : Finset (Fin n)),
        Disjoint B_side B_other → M₀ ⊆ crossEdges B_side B_other →
        (B_side.filter (fun x ↦ ∃ e ∈ M₀, x ∈ e)).card = M₀.card := by
      intro B_side B_other hd hsub_c
      have hex_u : ∀ e ∈ M₀, ∃! x : Fin n, x ∈ B_side ∧ x ∈ e := by
        intro e he; induction e using Sym2.ind with
        | _ a b =>
          rcases (mem_crossEdges_iff hd).mp (hsub_c he) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · refine ⟨a, ⟨ha, by simp⟩, fun z ⟨hzB, hze⟩ ↦ ?_⟩
            rcases Sym2.mem_iff.mp hze with rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hd hzB hb)
          · refine ⟨b, ⟨hb, by simp⟩, fun z ⟨hzB, hze⟩ ↦ ?_⟩
            rcases Sym2.mem_iff.mp hze with rfl | rfl
            · exact False.elim (Finset.disjoint_left.mp hd hzB ha)
            · rfl
      symm
      refine Finset.card_bij (fun e he ↦ (hex_u e he).choose)
        (fun e he ↦ mem_filter.mpr ⟨(hex_u e he).choose_spec.1.1, e, he, (hex_u e he).choose_spec.1.2⟩)
        (fun e₁ he₁ e₂ he₂ hEq ↦ by
          by_contra hne
          have hs₁ := (hex_u e₁ he₁).choose_spec.1.2
          rw [hEq] at hs₁
          exact hM₀.2.2 e₁ he₁ e₂ he₂ hne _ ⟨hs₁, (hex_u e₂ he₂).choose_spec.1.2⟩)
        (fun x hx ↦ by
          obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
          exact ⟨e, he, ((hex_u e he).choose_spec.2 x ⟨(mem_filter.mp hx).1, hxe⟩).symm⟩)
    exact ⟨h1 B₁ B₂ hdisj_B hM₀.1, h1 B₂ B₁ hdisj_B.symm (crossEdges_comm B₁ B₂ ▸ hM₀.1)⟩
  have hm_le_min : m ≤ min B₁.card B₂.card :=
    le_min (hUM_card.1 ▸ Finset.card_filter_le _ _) (hUM_card.2 ▸ Finset.card_filter_le _ _)
  by_cases hm_eq : m = min B₁.card B₂.card
  · exact ⟨M₀, hM₀.1, hM₀.2.1, hM₀.2.2, hm_eq⟩
  exfalso
  have hm_lt1 : m < B₁.card := lt_of_lt_of_le (lt_of_le_of_ne hm_le_min hm_eq) (min_le_left _ _)
  have hm_lt2 : m < B₂.card := lt_of_lt_of_le (lt_of_le_of_ne hm_le_min hm_eq) (min_le_right _ _)
  let A₁ := B₁ \ U_M1
  let A₂ := B₂ \ U_M2
  have hA₁_add : A₁.card + m = B₁.card := by
    have hsub1 : U_M1 ⊆ B₁ := filter_subset _ _
    have hadd := Finset.card_sdiff_add_card_eq_card hsub1
    have hu1 : U_M1.card = m := hUM_card.1
    change A₁.card + U_M1.card = B₁.card at hadd; omega
  have hA₂_add : A₂.card + m = B₂.card := by
    have hsub2 : U_M2 ⊆ B₂ := filter_subset _ _
    have hadd := Finset.card_sdiff_add_card_eq_card hsub2
    have hu2 : U_M2.card = m := hUM_card.2
    change A₂.card + U_M2.card = B₂.card at hadd; omega
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (show 0 < A₁.card by omega)
  obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (show 0 < A₂.card by omega)
  have hall_A_red : ∀ x ∈ A₁, ∀ y ∈ A₂, H.Adj x y := by
    intro x hx y hy; by_contra hnot_red
    have hxB := (mem_sdiff.mp hx).1
    have hyB := (mem_sdiff.mp hy).1
    have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj_B hxB (h ▸ hyB)
    have hblue : s(x, y) ∈ Hᶜ.edgeFinset :=
      mem_edgeFinset.mpr ((compl_adj H x y).mpr ⟨hxy_ne, hnot_red⟩)
    have hnot_M : s(x, y) ∉ M₀ := fun hm ↦
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxB, s(x, y), hm, by simp⟩)
    have hvalid_ins : isValidM (insert s(x, y) M₀) := by
      refine ⟨insert_subset_iff.mpr ⟨(mem_crossEdges_iff hdisj_B).mpr (Or.inl ⟨hxB, hyB⟩), hM₀.1⟩,
        fun e he ↦ (mem_insert.mp he).elim (fun h ↦ h ▸ hblue) (hM₀.2.1 e), ?_⟩
      intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
      have hdisj_new : ∀ e ∈ M₀, ¬ (v ∈ s(x, y) ∧ v ∈ e) := by
        rintro e he ⟨hvxy, hve⟩
        rcases Sym2.mem_iff.mp hvxy with rfl | rfl
        · exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxB, e, he, hve⟩)
        · exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyB, e, he, hve⟩)
      rcases mem_insert.mp he₁ with rfl | h1M <;> rcases mem_insert.mp he₂ with rfl | h2M
      · exact hne rfl
      · exact hdisj_new e₂ h2M ⟨hv₁, hv₂⟩
      · exact hdisj_new e₁ h1M ⟨hv₂, hv₁⟩
      · exact hM₀.2.2 e₁ h1M e₂ h2M hne v ⟨hv₁, hv₂⟩
    have hle := hM₀_max (insert s(x, y) M₀) (mem_filter.mpr ⟨mem_univ _, hvalid_ins⟩)
    rw [card_insert_of_notMem hnot_M] at hle; omega
  have hM₀_cross_X : IsCrossMatching X₁ X₂ M₀ :=
    ⟨Subset.trans hM₀.1 fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_crossEdges_iff hdisj_B] at he
        rw [mem_crossEdges_iff hdisj_X]
        exact he.elim (fun h ↦ Or.inl ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩)
          (fun h ↦ Or.inr ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩), hM₀.2.2⟩
  have hM₀_u : ∀ e ∈ M₀, ∀ i ∈ e, Gᶜ.Adj u (u.succAbove i) := by
    intro e he i hi
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff hdisj_B).mp (hM₀.1 he) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.mem_iff.mp hi with rfl | rfl
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
  have hnu_blue : ((k + m : ℕ) : ℝ) ≤ nuStar Gᶜ :=
    blue_lifting_nuStar_ge_of_cover G u hcov M₀ hM₀_cross_X hM₀.2.1 hM₀_u
  let A₁' := A₁.erase a₁
  obtain ⟨ER₁_raw, hER₁_sub, hER₁_disj, hER₁_lb, hER₁_ex⟩ := exists_red_matching_in_subset_exact H R₁
  obtain ⟨EA₁_raw, hEA₁_sub, hEA₁_disj, hEA₁_lb, hEA₁_ex⟩ := exists_red_matching_in_subset_exact H A₁'
  obtain ⟨ER₂_raw, hER₂_sub, hER₂_disj, hER₂_lb, hER₂_ex⟩ := exists_red_matching_in_subset_exact H R₂
  obtain ⟨EA₂_raw, hEA₂_sub, hEA₂_disj, hEA₂_lb, hEA₂_ex⟩ := exists_red_matching_in_subset_exact H A₂
  have hblue_split : ∀ {S W₁ W₂ : Finset (Fin n)},
      W₁ ⊆ S → W₂ ⊆ S → Disjoint W₁ W₂ →
      (graphEdgesIn Hᶜ W₁).card + (graphEdgesIn Hᶜ W₂).card ≤ (graphEdgesIn Hᶜ S).card := by
    intro S W₁ W₂ h1 h2 hd
    have hd_e : Disjoint (graphEdgesIn Hᶜ W₁) (graphEdgesIn Hᶜ W₂) :=
      Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges hd)
    rw [← card_union_of_disjoint hd_e]
    exact Finset.card_le_card (union_subset (graphEdgesIn_mono' Hᶜ h1) (graphEdgesIn_mono' Hᶜ h2))
  have hR₁_sub : R₁ ⊆ X₁ := filter_subset _ _
  have hR₂_sub : R₂ ⊆ X₂ := filter_subset _ _
  have hA₁'_sub : A₁' ⊆ X₁ := Subset.trans (erase_subset _ _) (Subset.trans sdiff_subset (filter_subset _ _))
  have hA₂_sub : A₂ ⊆ X₂ := Subset.trans sdiff_subset (filter_subset _ _)
  have hdisj_RA₁ : Disjoint R₁ A₁' :=
    Disjoint.mono_right (Subset.trans (erase_subset _ _) sdiff_subset) hRB₁.2
  have hdisj_RA₂ : Disjoint R₂ A₂ := Disjoint.mono_right sdiff_subset hRB₂.2
  have hblue_1 := hblue_split hR₁_sub hA₁'_sub hdisj_RA₁
  have hblue_2 := hblue_split hR₂_sub hA₂_sub hdisj_RA₂
  have hA₁'_card : A₁'.card + 1 = A₁.card := card_erase_add_one ha₁
  have hF₁_raw_lb : X₁.card ≤ 2 * (ER₁_raw.card + EA₁_raw.card) + m + k₁ + 3 := by
    change (graphEdgesIn Hᶜ R₁).card + (graphEdgesIn Hᶜ A₁').card ≤ k₁ at hblue_1; omega
  have hF₂_raw_lb : X₂.card ≤ 2 * (ER₂_raw.card + EA₂_raw.card) + m + k₂ + 2 := by
    change (graphEdgesIn Hᶜ R₂).card + (graphEdgesIn Hᶜ A₂).card ≤ k₂ at hblue_2; omega
  have hF₁_parity : k₁ = 0 → m = 0 → X₁.card = 10 → ER₁_raw.card + EA₁_raw.card = 4 := by
    intro hk1_0 hm0 hx10
    change (graphEdgesIn Hᶜ R₁).card + (graphEdgesIn Hᶜ A₁').card ≤ k₁ at hblue_1
    rw [hER₁_ex (by omega), hEA₁_ex (by omega)]
    omega
  have hF₂_parity : k₂ = 0 → m = 0 → X₂.card = 9 → ER₂_raw.card + EA₂_raw.card = 4 := by
    intro hk2_0 hm0 hx9
    change (graphEdgesIn Hᶜ R₂).card + (graphEdgesIn Hᶜ A₂).card ≤ k₂ at hblue_2
    rw [hER₂_ex (by omega), hEA₂_ex (by omega)]
    omega
  -- Cap both sides at `L₁ = X₁.card - 4 - k₁` and `L₂ = X₂.card - 4 - k₂`
  let L₁ := X₁.card - 4 - k₁
  let cR₁ := min L₁ ER₁_raw.card
  obtain ⟨ER₁, hER₁_sub_raw, hER₁_card⟩ := Finset.exists_subset_card_eq (min_le_right L₁ ER₁_raw.card)
  let cA₁ := min (L₁ - cR₁) EA₁_raw.card
  obtain ⟨EA₁, hEA₁_sub_raw, hEA₁_card⟩ :=
    Finset.exists_subset_card_eq (min_le_right (L₁ - cR₁) EA₁_raw.card)
  have hF₁_cap : ER₁.card + EA₁.card ≤ L₁ := by
    rw [hER₁_card, hEA₁_card]; dsimp only [cR₁, cA₁]; omega
  have hF₁_cases : ER₁.card + EA₁.card = ER₁_raw.card + EA₁_raw.card ∨
      ER₁.card + EA₁.card = L₁ := by
    rw [hER₁_card, hEA₁_card]; dsimp only [cR₁, cA₁]; omega
  let L₂ := X₂.card - 4 - k₂
  let cR₂ := min L₂ ER₂_raw.card
  obtain ⟨ER₂, hER₂_sub_raw, hER₂_card⟩ := Finset.exists_subset_card_eq (min_le_right L₂ ER₂_raw.card)
  let cA₂ := min (L₂ - cR₂) EA₂_raw.card
  obtain ⟨EA₂, hEA₂_sub_raw, hEA₂_card⟩ :=
    Finset.exists_subset_card_eq (min_le_right (L₂ - cR₂) EA₂_raw.card)
  have hF₂_cap : ER₂.card + EA₂.card ≤ L₂ := by
    rw [hER₂_card, hEA₂_card]; dsimp only [cR₂, cA₂]; omega
  have hF₂_cases : ER₂.card + EA₂.card = ER₂_raw.card + EA₂_raw.card ∨
      ER₂.card + EA₂.card = L₂ := by
    rw [hER₂_card, hEA₂_card]; dsimp only [cR₂, cA₂]; omega
  let symEmb : Sym2 (Fin n) ↪ Sym2 (Fin (n + 1)) :=
    ⟨Sym2.map u.succAboveEmb, Sym2.map.injective u.succAboveEmb.injective⟩
  have hL_ER₁ := lift_pairs_succAbove' G u (Subset.trans hER₁_sub_raw hER₁_sub)
    (fun e₁ h1 e₂ h2 ↦ hER₁_disj e₁ (hER₁_sub_raw h1) e₂ (hER₁_sub_raw h2))
  have hL_EA₁ := lift_pairs_succAbove' G u (Subset.trans hEA₁_sub_raw hEA₁_sub)
    (fun e₁ h1 e₂ h2 ↦ hEA₁_disj e₁ (hEA₁_sub_raw h1) e₂ (hEA₁_sub_raw h2))
  have hL_ER₂ := lift_pairs_succAbove' G u (Subset.trans hER₂_sub_raw hER₂_sub)
    (fun e₁ h1 e₂ h2 ↦ hER₂_disj e₁ (hER₂_sub_raw h1) e₂ (hER₂_sub_raw h2))
  have hL_EA₂ := lift_pairs_succAbove' G u (Subset.trans hEA₂_sub_raw hEA₂_sub)
    (fun e₁ h1 e₂ h2 ↦ hEA₂_disj e₁ (hEA₂_sub_raw h1) e₂ (hEA₂_sub_raw h2))
  have hsp1 := attach_pairs_trianglePacking G (notMem_map_succAbove u R₁)
    (Subset.trans hL_ER₁.1 inter_subset_right) hL_ER₁.2
    (fun _ he ↦ (mem_inter.mp (hL_ER₁.1 he)).1)
    (fun _ hv ↦ by obtain ⟨i, hi, rfl⟩ := mem_map.mp hv; exact (mem_filter.mp hi).2)
  have hsp2 := attach_pairs_trianglePacking G (notMem_map_succAbove u R₂)
    (Subset.trans hL_ER₂.1 inter_subset_right) hL_ER₂.2
    (fun _ he ↦ (mem_inter.mp (hL_ER₂.1 he)).1)
    (fun _ hv ↦ by obtain ⟨i, hi, rfl⟩ := mem_map.mp hv; exact (mem_filter.mp hi).2)
  have ha₂_not_A₁' : u.succAbove a₂ ∉ A₁'.map u.succAboveEmb := by
    intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
    have := u.succAboveEmb.injective hEq; subst this
    exact Finset.disjoint_left.mp hdisj_X (hA₁'_sub hi) (hA₂_sub ha₂)
  have ha₁_not_A₂ : u.succAbove a₁ ∉ A₂.map u.succAboveEmb := by
    intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
    have := u.succAboveEmb.injective hEq; subst this
    exact Finset.disjoint_left.mp hdisj_X (Subset.trans sdiff_subset (filter_subset _ _) ha₁) (hA₂_sub hi)
  have hsp3 := attach_pairs_trianglePacking G ha₂_not_A₁'
    (Subset.trans hL_EA₁.1 inter_subset_right) hL_EA₁.2
    (fun _ he ↦ (mem_inter.mp (hL_EA₁.1 he)).1)
    (fun _ hv ↦ by obtain ⟨i, hi, rfl⟩ := mem_map.mp hv; exact (hall_A_red i (erase_subset _ _ hi) a₂ ha₂).symm)
  have hsp4 := attach_pairs_trianglePacking G ha₁_not_A₂
    (Subset.trans hL_EA₂.1 inter_subset_right) hL_EA₂.2
    (fun _ he ↦ (mem_inter.mp (hL_EA₂.1 he)).1)
    (fun _ hv ↦ by obtain ⟨i, hi, rfl⟩ := mem_map.mp hv; exact hall_A_red a₁ ha₁ i hi)
  let Z₁ := insert u (R₁.map u.succAboveEmb)
  let Z₂ := insert u (R₂.map u.succAboveEmb)
  let Z₃ := insert (u.succAbove a₂) (A₁'.map u.succAboveEmb)
  let Z₄ := insert (u.succAbove a₁) (A₂.map u.succAboveEmb)
  have hint_12 : (Z₁ ∩ Z₂).card ≤ 1 := by
    have hsub : Z₁ ∩ Z₂ ⊆ {u} := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hz1, hz2⟩
      rcases mem_insert.mp hz1 with rfl | hr1
      · exact mem_singleton_self _
      · rcases mem_insert.mp hz2 with rfl | hr2
        · exact mem_singleton_self _
        · obtain ⟨i₁, hi₁, rfl⟩ := mem_map.mp hr1
          obtain ⟨i₂, hi₂, hEq⟩ := mem_map.mp hr2
          have := u.succAboveEmb.injective hEq; subst this
          exact False.elim (Finset.disjoint_left.mp hdisj_X (mem_filter.mp hi₁).1 (mem_filter.mp hi₂).1)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hint_34 : (Z₃ ∩ Z₄).card ≤ 1 := by
    have hsub : Z₃ ∩ Z₄ ⊆ {u.succAbove a₂} := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hz3, hz4⟩
      rcases mem_insert.mp hz3 with rfl | h3
      · exact mem_singleton_self _
      · obtain ⟨i₁, hi₁, rfl⟩ := mem_map.mp h3
        rcases mem_insert.mp hz4 with hEq1 | h4
        · have := u.succAboveEmb.injective hEq1; subst this
          exact False.elim ((mem_erase.mp hi₁).1 rfl)
        · obtain ⟨i₂, hi₂, hEq2⟩ := mem_map.mp h4
          have := u.succAboveEmb.injective hEq2; subst this
          exact False.elim (Finset.disjoint_left.mp hdisj_X (hA₁'_sub hi₁) (hA₂_sub hi₂))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdisj_12_34 : Disjoint (Z₁ ∪ Z₂) (Z₃ ∪ Z₄) := by
    rw [Finset.disjoint_left]; intro z hz12 hz34
    have hz_not_u : z ≠ u := by
      rcases mem_union.mp hz34 with hz3 | hz4
      · rcases mem_insert.mp hz3 with rfl | h3
        · exact Fin.succAbove_ne u a₂
        · exact fun h ↦ notMem_map_succAbove u A₁' (h ▸ h3)
      · rcases mem_insert.mp hz4 with rfl | h4
        · exact Fin.succAbove_ne u a₁
        · exact fun h ↦ notMem_map_succAbove u A₂ (h ▸ h4)
    have hz_in_R : ∃ i ∈ R₁ ∪ R₂, z = u.succAbove i := by
      rcases mem_union.mp hz12 with hz1 | hz2
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_insert.mp hz1).resolve_left hz_not_u)
        exact ⟨i, mem_union_left _ hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_insert.mp hz2).resolve_left hz_not_u)
        exact ⟨i, mem_union_right _ hi, rfl⟩
    have hz_in_B : ∃ j ∈ B₁ ∪ B₂, z = u.succAbove j := by
      rcases mem_union.mp hz34 with hz3 | hz4
      · rcases mem_insert.mp hz3 with rfl | h3
        · exact ⟨a₂, mem_union_right _ (mem_sdiff.mp ha₂).1, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := mem_map.mp h3
          exact ⟨j, mem_union_left _ (mem_sdiff.mp (erase_subset _ _ hj)).1, rfl⟩
      · rcases mem_insert.mp hz4 with rfl | h4
        · exact ⟨a₁, mem_union_left _ (mem_sdiff.mp ha₁).1, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := mem_map.mp h4
          exact ⟨j, mem_union_right _ (mem_sdiff.mp hj).1, rfl⟩
    obtain ⟨i, hiR, rfl⟩ := hz_in_R
    obtain ⟨j, hjB, hEq⟩ := hz_in_B
    have := u.succAboveEmb.injective hEq; subst this
    rcases mem_union.mp hiR with hi1 | hi2 <;> rcases mem_union.mp hjB with hj1 | hj2
    · exact Finset.disjoint_left.mp hRB₁.2 hi1 hj1
    · exact Finset.disjoint_left.mp hdisj_X (mem_filter.mp hi1).1 (mem_filter.mp hj2).1
    · exact Finset.disjoint_right.mp hdisj_X (mem_filter.mp hi2).1 (mem_filter.mp hj1).1
    · exact Finset.disjoint_left.mp hRB₂.2 hi2 hj2
  have hp12 := union_trianglePacking_of_inter_le_one' hsp1.2.1 hsp2.2.1
    (fun T hT ↦ (hsp1.2.2 T hT).2.1) (fun T hT ↦ (hsp2.2.2 T hT).2.1) hint_12
  have hp34 := union_trianglePacking_of_inter_le_one' hsp3.2.1 hsp4.2.1
    (fun T hT ↦ (hsp3.2.2 T hT).2.1) (fun T hT ↦ (hsp4.2.2 T hT).2.1) hint_34
  have hp_red := union_trianglePacking_of_inter_le_one' hp12.1 hp34.1
    (fun T hT ↦ (mem_union.mp hT).elim
      (fun h ↦ Subset.trans (hsp1.2.2 T h).2.1 subset_union_left)
      (fun h ↦ Subset.trans (hsp2.2.2 T h).2.1 subset_union_right))
    (fun T hT ↦ (mem_union.mp hT).elim
      (fun h ↦ Subset.trans (hsp3.2.2 T h).2.1 subset_union_left)
      (fun h ↦ Subset.trans (hsp4.2.2 T h).2.1 subset_union_right))
    (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_12_34]; simp)
  let P_red := ((ER₁.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u ∨ z ∈ e)) ∪
      (ER₂.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u ∨ z ∈ e))) ∪
      ((EA₁.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u.succAbove a₂ ∨ z ∈ e)) ∪
      (EA₂.map symEmb).image (fun e ↦ Finset.univ.filter (fun z ↦ z = u.succAbove a₁ ∨ z ∈ e)))
  let t_red := (ER₁.card + EA₁.card) + (ER₂.card + EA₂.card)
  have hPred_card : P_red.card = t_red := by
    change _ = (ER₁.card + EA₁.card) + (ER₂.card + EA₂.card)
    rw [hp_red.2, hp12.2, hp34.2, hsp1.1, hsp2.1, hsp3.1, hsp4.1,
      card_map, card_map, card_map, card_map]; omega
  let X₁_G := X₁.map u.succAboveEmb
  let X₂_G := X₂.map u.succAboveEmb
  let F₁_G := ER₁.map symEmb ∪ EA₁.map symEmb
  let F₂_G := ER₂.map symEmb ∪ EA₂.map symEmb
  have hF₁_sub_X₁ : F₁_G ⊆ graphEdgesIn G X₁_G :=
    union_subset (Subset.trans hL_ER₁.1 (graphEdgesIn_mono' G (map_subset_map.mpr (filter_subset _ _))))
      (Subset.trans hL_EA₁.1 (graphEdgesIn_mono' G (map_subset_map.mpr hA₁'_sub)))
  have hF₂_sub_X₂ : F₂_G ⊆ graphEdgesIn G X₂_G :=
    union_subset (Subset.trans hL_ER₂.1 (graphEdgesIn_mono' G (map_subset_map.mpr (filter_subset _ _))))
      (Subset.trans hL_EA₂.1 (graphEdgesIn_mono' G (map_subset_map.mpr hA₂_sub)))
  have hdisj_F₁ : Disjoint (ER₁.map symEmb) (EA₁.map symEmb) :=
    Disjoint.mono (Subset.trans hL_ER₁.1 inter_subset_right) (Subset.trans hL_EA₁.1 inter_subset_right)
      (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_RA₁))
  have hdisj_F₂ : Disjoint (ER₂.map symEmb) (EA₂.map symEmb) :=
    Disjoint.mono (Subset.trans hL_ER₂.1 inter_subset_right) (Subset.trans hL_EA₂.1 inter_subset_right)
      (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_RA₂))
  have hF₁_G_card : F₁_G.card = ER₁.card + EA₁.card := by
    rw [card_union_of_disjoint hdisj_F₁, card_map, card_map]
  have hF₂_G_card : F₂_G.card = ER₂.card + EA₂.card := by
    rw [card_union_of_disjoint hdisj_F₂, card_map, card_map]
  let E_allow1 := graphEdgesIn G X₁_G \ F₁_G
  let E_allow2 := graphEdgesIn G X₂_G \ F₂_G
  have hE1_card_eq : E_allow1.card = X₁.card.choose 2 - k₁ - (ER₁.card + EA₁.card) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hF₁_sub_X₁
    have h2 := card_graphEdgesIn_map_succAbove' G u X₁
    have h3 := card_graphEdgesIn_add_compl H X₁
    change E_allow1.card + F₁_G.card = (graphEdgesIn G X₁_G).card at h1
    change (graphEdgesIn G X₁_G).card = (graphEdgesIn H X₁).card at h2
    change (graphEdgesIn H X₁).card + k₁ = X₁.card.choose 2 at h3
    rw [hF₁_G_card, h2] at h1; omega
  have hE2_card_eq : E_allow2.card = X₂.card.choose 2 - k₂ - (ER₂.card + EA₂.card) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hF₂_sub_X₂
    have h2 := card_graphEdgesIn_map_succAbove' G u X₂
    have h3 := card_graphEdgesIn_add_compl H X₂
    change E_allow2.card + F₂_G.card = (graphEdgesIn G X₂_G).card at h1
    change (graphEdgesIn G X₂_G).card = (graphEdgesIn H X₂).card at h2
    change (graphEdgesIn H X₂).card + k₂ = X₂.card.choose 2 at h3
    rw [hF₂_G_card, h2] at h1; omega
  have hPred_avoid_allow : ∀ T ∈ P_red, ∀ e ∈ triangleEdges T,
      e ∉ E_allow1 ∧ e ∉ E_allow2 := by
    intro T hT e heT
    have hin_pair : ∀ {ap : Fin (n + 1)} {E_m S_G : Finset (Sym2 (Fin (n + 1)))} {V_G : Finset (Fin (n + 1))},
        ap ∉ V_G → E_m ⊆ S_G →
        T ∈ E_m.image (fun f ↦ Finset.univ.filter (fun z ↦ z = ap ∨ z ∈ f)) →
        e ∈ intraEdges V_G → e ∈ S_G := by
      intro ap E_m S_G V_G hap hEm hTim heV
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hTim
      induction f using Sym2.ind with
      | _ p q =>
        induction e using Sym2.ind with
        | _ x y =>
          have hte := mem_triangleEdges_iff.mp heT
          have hinV := mem_intraEdges_iff.mp heV
          have hx_pq : x ∈ s(p, q) := ((mem_filter.mp hte.2.1).2).resolve_left (fun h ↦ hap (h ▸ hinV.2.1))
          have hy_pq : y ∈ s(p, q) := ((mem_filter.mp hte.2.2).2).resolve_left (fun h ↦ hap (h ▸ hinV.2.2))
          have heq_f : s(x, y) = s(p, q) := by
            rcases Sym2.mem_iff.mp hx_pq with rfl | rfl <;> rcases Sym2.mem_iff.mp hy_pq with rfl | rfl
            · exact False.elim (hte.1 rfl)
            · rfl
            · exact Sym2.eq_swap
            · exact False.elim (hte.1 rfl)
          exact heq_f ▸ hEm hf
    have hno_cross : ∀ {ap : Fin (n + 1)} {W_G V_G : Finset (Fin (n + 1))} {E_m : Finset (Sym2 (Fin (n + 1)))},
        Disjoint W_G V_G → E_m ⊆ intraEdges W_G →
        T ∈ E_m.image (fun f ↦ Finset.univ.filter (fun z ↦ z = ap ∨ z ∈ f)) →
        e ∉ intraEdges V_G := by
      intro ap W_G V_G E_m hdWV hEm hTim heV
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hTim
      induction f using Sym2.ind with
      | _ p q =>
        induction e using Sym2.ind with
        | _ x y =>
          have hte := mem_triangleEdges_iff.mp heT
          have hinV := mem_intraEdges_iff.mp heV
          have hinW := mem_intraEdges_iff.mp (hEm hf)
          rcases (mem_filter.mp hte.2.1).2 with rfl | hxpq
          · rcases (mem_filter.mp hte.2.2).2 with rfl | hypq
            · exact hte.1 rfl
            · rcases Sym2.mem_iff.mp hypq with rfl | rfl
              · exact Finset.disjoint_left.mp hdWV hinW.2.1 hinV.2.2
              · exact Finset.disjoint_left.mp hdWV hinW.2.2 hinV.2.2
          · rcases Sym2.mem_iff.mp hxpq with rfl | rfl
            · exact Finset.disjoint_left.mp hdWV hinW.2.1 hinV.2.1
            · exact Finset.disjoint_left.mp hdWV hinW.2.2 hinV.2.1
    have hd_X12_G : Disjoint X₁_G X₂_G := Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X
    refine ⟨fun he1 ↦ ?_, fun he2 ↦ ?_⟩
    · have he1_s := mem_sdiff.mp he1
      have he1_in := (mem_inter.mp he1_s.1).2
      rcases mem_union.mp hT with h12 | h34
      · rcases mem_union.mp h12 with h1 | h2
        · exact he1_s.2 (hin_pair (notMem_map_succAbove u X₁) subset_union_left h1 he1_in)
        · exact hno_cross hd_X12_G.symm
            (Subset.trans hL_ER₂.1 (Subset.trans (graphEdgesIn_mono' G (map_subset_map.mpr (filter_subset _ _))) inter_subset_right))
            h2 he1_in
      · rcases mem_union.mp h34 with h3 | h4
        · have ha₂_not_X₁ : u.succAbove a₂ ∉ X₁_G := by
            intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
            have := u.succAboveEmb.injective hEq; subst this
            exact Finset.disjoint_right.mp hdisj_X (hA₂_sub ha₂) hi
          exact he1_s.2 (hin_pair ha₂_not_X₁ subset_union_right h3 he1_in)
        · exact hno_cross hd_X12_G.symm
            (Subset.trans hL_EA₂.1 (Subset.trans (graphEdgesIn_mono' G (map_subset_map.mpr hA₂_sub)) inter_subset_right))
            h4 he1_in
    · have he2_s := mem_sdiff.mp he2
      have he2_in := (mem_inter.mp he2_s.1).2
      rcases mem_union.mp hT with h12 | h34
      · rcases mem_union.mp h12 with h1 | h2
        · exact hno_cross hd_X12_G
            (Subset.trans hL_ER₁.1 (Subset.trans (graphEdgesIn_mono' G (map_subset_map.mpr (filter_subset _ _))) inter_subset_right))
            h1 he2_in
        · exact he2_s.2 (hin_pair (notMem_map_succAbove u X₂) subset_union_left h2 he2_in)
      · rcases mem_union.mp h34 with h3 | h4
        · exact hno_cross hd_X12_G
            (Subset.trans hL_EA₁.1 (Subset.trans (graphEdgesIn_mono' G (map_subset_map.mpr hA₁'_sub)) inter_subset_right))
            h3 he2_in
        · have ha₁_not_X₂ : u.succAbove a₁ ∉ X₂_G := by
            intro h; obtain ⟨i, hi, hEq⟩ := mem_map.mp h
            have := u.succAboveEmb.injective hEq; subst this
            exact Finset.disjoint_left.mp hdisj_X (Subset.trans sdiff_subset (filter_subset _ _) ha₁) hi
          exact he2_s.2 (hin_pair ha₁_not_X₂ subset_union_right h4 he2_in)
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) +
        2 * (t_red : ℝ) - 2 * ε ≤ fpack G := by
    intro ε hε
    have hE1_allow : X₁_G.card.choose 2 - (X₁_G.card - 4) ≤ E_allow1.card := by
      rw [card_map, hE1_card_eq]
      exact sub_four_le_allow1 (choose_two_ge_sub_four h7_1) hF₁_cap hk_eq hk2 h7_1
    have hE2_allow : X₂_G.card.choose 2 - (X₂_G.card - 4) ≤ E_allow2.card := by
      rw [card_map, hE2_card_eq]
      exact sub_four_le_allow2 (choose_two_ge_sub_four h7_2) hF₂_cap hk_eq hk2 h7_2
    obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_le, hw₁_wt⟩ :=
      exists_blob_decomposition (@thm_n_four_proved) G X₁_G (by rw [card_map]; exact h7_1)
        E_allow1 sdiff_subset hE1_allow hε
    obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_le, hw₂_wt⟩ :=
      exists_blob_decomposition (@thm_n_four_proved) G X₂_G (by rw [card_map]; exact h7_2)
        E_allow2 sdiff_subset hE2_allow hε
    let wP := indicatorPacking P_red
    have hwP_pack : IsFractionalTrianglePacking G wP := hp_red.1.isFractionalTrianglePacking
    have hw_all : IsFractionalTrianglePacking G (fun T ↦ wP T + (w₁ T + w₂ T)) := by
      refine isFractionalTrianglePacking_add hwP_pack.1
        (fun T hne ↦ by
          by_cases h1 : w₁ T = 0
          · simp [h1] at hne; exact (hw₂_supp T hne).2
          · exact (hw₁_supp T h1).2)
        (fun e ↦ ?_)
      rw [edgeLoad_add]
      have hd_allow : Disjoint E_allow1 E_allow2 :=
        Disjoint.mono (Subset.trans sdiff_subset inter_subset_right)
          (Subset.trans sdiff_subset inter_subset_right)
          (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X))
      have hwP_zero_of_allow : e ∈ E_allow1 ∨ e ∈ E_allow2 → edgeLoad wP e = 0 := by
        intro hmem; unfold edgeLoad wP indicatorPacking
        refine Finset.sum_eq_zero fun T hTf ↦ ?_
        have heT := (mem_filter.mp hTf).2
        by_cases hTP : T ∈ P_red
        · exact False.elim (hmem.elim (hPred_avoid_allow T hTP e heT).1 (hPred_avoid_allow T hTP e heT).2)
        · simp [hTP]
      by_cases he1 : e ∈ E_allow1
      · rw [hwP_zero_of_allow (Or.inl he1), hw₂_zero e (Finset.disjoint_left.mp hd_allow he1),
          zero_add, add_zero]; exact hw₁_le e
      · by_cases he2 : e ∈ E_allow2
        · rw [hwP_zero_of_allow (Or.inr he2), hw₁_zero e he1, zero_add, zero_add]; exact hw₂_le e
        · rw [hw₁_zero e he1, hw₂_zero e he2, add_zero, add_zero]; exact hwP_pack.2 e
    have hnu_red : (t_red : ℝ) + (fractionalWeight w₁ + fractionalWeight w₂) ≤ nuStar G := by
      have hfwP : fractionalWeight wP = (t_red : ℝ) := by
        rw [fractionalWeight_indicatorPacking, hPred_card]
      rw [← hfwP, ← fractionalWeight_add, ← fractionalWeight_add]
      exact hw_all.fractionalWeight_le_nuStar
    have hE1_R : (E_allow1.card : ℝ) =
        (X₁.card.choose 2 : ℝ) - (k₁ : ℝ) - ((ER₁.card + EA₁.card : ℕ) : ℝ) := by
      have hle1 : k₁ ≤ X₁.card.choose 2 :=
        (card_graphEdgesIn_add_compl H X₁) ▸ Nat.le_add_left k₁ _
      have hle2 : ER₁.card + EA₁.card ≤ X₁.card.choose 2 - k₁ :=
        hF₁_cap.trans (Nat.sub_le_sub_right (choose_two_ge_sub_four h7_1) k₁)
      rw [hE1_card_eq, Nat.cast_sub hle2, Nat.cast_sub hle1]
    have hE2_R : (E_allow2.card : ℝ) =
        (X₂.card.choose 2 : ℝ) - (k₂ : ℝ) - ((ER₂.card + EA₂.card : ℕ) : ℝ) := by
      have hle1 : k₂ ≤ X₂.card.choose 2 :=
        (card_graphEdgesIn_add_compl H X₂) ▸ Nat.le_add_left k₂ _
      have hle2 : ER₂.card + EA₂.card ≤ X₂.card.choose 2 - k₂ :=
        hF₂_cap.trans (Nat.sub_le_sub_right (choose_two_ge_sub_four h7_2) k₂)
      rw [hE2_card_eq, Nat.cast_sub hle2, Nat.cast_sub hle1]
    have ht_R : (t_red : ℝ) =
        ((ER₁.card + EA₁.card : ℕ) : ℝ) + ((ER₂.card + EA₂.card : ℕ) : ℝ) := by
      dsimp only [t_red]; push_cast; rfl
    have hk_R : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
    have hnu_b_R : (k : ℝ) + (m : ℝ) ≤ nuStar Gᶜ := by exact_mod_cast hnu_blue
    unfold fpack
    rw [hE1_R] at hw₁_wt; rw [hE2_R] at hw₂_wt
    linarith only [hw₁_wt, hw₂_wt, hnu_red, hnu_b_R, ht_R, hk_R]
  have hpack_ge :
      (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) +
        2 * (t_red : ℝ) ≤ fpack G := by
    by_contra! hgt
    let δ := ((X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) +
      2 * (t_red : ℝ) - fpack G) / 4
    have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
    dsimp only [δ] at hle; linarith only [hle, hgt]
  have hnat_ineq :
      2 * (X₁.card * (X₁.card - 1)) + 2 * (X₂.card * (X₂.card - 1)) +
        8 * k + 12 * m + 8 * t_red ≤ n * (n + 1) := by
    have h1 := two_mul_choose_two X₁.card
    have h2 := two_mul_choose_two X₂.card
    have hreal : ((2 * (X₁.card * (X₁.card - 1)) + 2 * (X₂.card * (X₂.card - 1)) +
        8 * k + 12 * m + 8 * t_red : ℕ) : ℝ) ≤ ((n * (n + 1) : ℕ) : ℝ) := by
      rw [← h1, ← h2]
      push_cast
      linarith only [hpack_ge, hG]
    exact Nat.cast_le.mp hreal
  exact arith_full_matching hn18 hn21 hsum_X h7_2 hX₂_le_X₁ hk_eq hk2
    hF₁_raw_lb hF₂_raw_lb hF₁_parity hF₂_parity hF₁_cases hF₂_cases hnat_ineq

/-- **Unified Small-$n$ Inductive Bipartiteness Step ($18 \le n \le 21$)**:
If `G : SimpleGraph (Fin (n + 1))` satisfies $\operatorname{pack}(G) \le n(n + 1)/4$ and
`H = deleteVertex G u` admits `X₁` with `HasCoverKProperty H X₁`, then $Gᶜ$ is $2$-close to
bipartite! -/
theorem lem_almost_bip_step_of_cover {n : ℕ} (hn18 : 18 ≤ n) (hn21 : n ≤ 21)
    (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1))
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    {X₁ : Finset (Fin n)}
    (hcov : @HasCoverKProperty (Fin n) _ _ (deleteVertex G u) (Classical.decRel _) X₁) :
    @IsCloseToBipartite (Fin (n + 1)) _ _ Gᶜ (Classical.decRel _) 2 := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let H := deleteVertex G u
  have hcov' : HasCoverKProperty H X₁ := by
    convert hcov using 1
  let X₂ := Finset.univ \ X₁
  let k := bipartiteCutDefect Hᶜ X₁
  let k₁ := (graphEdgesIn Hᶜ X₁).card
  let k₂ := (graphEdgesIn Hᶜ X₂).card
  let B₁ := X₁.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  let B₂ := X₂.filter (fun i ↦ Gᶜ.Adj u (u.succAbove i))
  have h7_2 : 7 ≤ X₂.card := hcov'.1
  have hX₂_le_X₁ : X₂.card ≤ X₁.card := hcov'.2.1
  have hk2 : k ≤ 2 := hcov'.2.2.1
  have h7_1 : 7 ≤ X₁.card := le_trans h7_2 hX₂_le_X₁
  have hdisj_X : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hdisj_B : Disjoint B₁ B₂ := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj_X
  have hsum_X : X₁.card + X₂.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁)
    rw [Finset.card_univ, Fintype.card_fin] at h; change X₂.card + X₁.card = n at h; omega
  have hk_eq : k₁ + k₂ = k := (bipartiteCutDefect_eq_add_graphEdgesIn Hᶜ X₁).symm
  obtain ⟨M₀, hM₀_sub, hM₀_blue, hM₀_disj, hM₀_card⟩ :=
    claim_full_matching_of_cover hn18 hn21 G u hG hcov'
  let m := min B₁.card B₂.card
  change M₀.card = m at hM₀_card
  have hM₀_cross : IsCrossMatching X₁ X₂ M₀ :=
    ⟨Subset.trans hM₀_sub fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_crossEdges_iff hdisj_B] at he
        rw [mem_crossEdges_iff hdisj_X]
        exact he.elim (fun h ↦ Or.inl ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩)
          (fun h ↦ Or.inr ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2).1⟩), hM₀_disj⟩
  have hM₀_u : ∀ e ∈ M₀, ∀ i ∈ e, Gᶜ.Adj u (u.succAbove i) := by
    intro e he i hi
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff hdisj_B).mp (hM₀_sub he) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.mem_iff.mp hi with rfl | rfl
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
      · exact (mem_filter.mp hx).2
      · exact (mem_filter.mp hy).2
  have hnu_blue : ((k + m : ℕ) : ℝ) ≤ nuStar Gᶜ := by
    rw [← hM₀_card]
    exact blue_lifting_nuStar_ge_of_cover G u hcov' M₀ hM₀_cross hM₀_blue hM₀_u
  have hm_small : m + k ≤ X₂.card - 4 := by
    by_contra! hgt_m
    let X₁_G := X₁.map u.succAboveEmb
    let X₂_G := X₂.map u.succAboveEmb
    have hred1 : X₁_G.card.choose 2 - (X₁_G.card - 4) ≤ (graphEdgesIn G X₁_G).card := by
      rw [card_map, card_graphEdgesIn_map_succAbove']
      exact sub_four_le_red1 (card_graphEdgesIn_add_compl H X₁) hk_eq hk2 h7_1
    have hred2 : X₂_G.card.choose 2 - (X₂_G.card - 4) ≤ (graphEdgesIn G X₂_G).card := by
      rw [card_map, card_graphEdgesIn_map_succAbove']
      exact sub_four_le_red2 (card_graphEdgesIn_add_compl H X₂) hk_eq hk2 h7_2
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) - 2 * ε ≤
          fpack G := by
      intro ε hε
      obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_le, hw₁_wt⟩ :=
        exists_blob_decomposition (@thm_n_four_proved) G X₁_G (by rw [card_map]; exact h7_1)
          (graphEdgesIn G X₁_G) (Subset.refl _) hred1 hε
      obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_le, hw₂_wt⟩ :=
        exists_blob_decomposition (@thm_n_four_proved) G X₂_G (by rw [card_map]; exact h7_2)
          (graphEdgesIn G X₂_G) (Subset.refl _) hred2 hε
      have hw_red : IsFractionalTrianglePacking G (fun T ↦ w₁ T + w₂ T) := by
        refine isFractionalTrianglePacking_add
          (fun T h ↦ (hw₁_supp T h).2) (fun T h ↦ (hw₂_supp T h).2) (fun e ↦ ?_)
        have hd_e : Disjoint (graphEdgesIn G X₁_G) (graphEdgesIn G X₂_G) :=
          Disjoint.mono inf_le_right inf_le_right
            (disjoint_intraEdges (Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X))
        by_cases he1 : e ∈ graphEdgesIn G X₁_G
        · rw [hw₂_zero e (Finset.disjoint_left.mp hd_e he1), add_zero]; exact hw₁_le e
        · rw [hw₁_zero e he1, zero_add]; exact hw₂_le e
      have hnu_red : fractionalWeight w₁ + fractionalWeight w₂ ≤ nuStar G := by
        rw [← fractionalWeight_add]; exact hw_red.fractionalWeight_le_nuStar
      have h1_R : ((graphEdgesIn G X₁_G).card : ℝ) + (k₁ : ℝ) = (X₁.card.choose 2 : ℝ) := by
        rw [card_graphEdgesIn_map_succAbove']; exact_mod_cast card_graphEdgesIn_add_compl H X₁
      have h2_R : ((graphEdgesIn G X₂_G).card : ℝ) + (k₂ : ℝ) = (X₂.card.choose 2 : ℝ) := by
        rw [card_graphEdgesIn_map_succAbove']; exact_mod_cast card_graphEdgesIn_add_compl H X₂
      have hk_R : (k₁ : ℝ) + (k₂ : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      have hnu_b_R : (k : ℝ) + (m : ℝ) ≤ nuStar Gᶜ := by exact_mod_cast hnu_blue
      unfold fpack
      linarith only [hw₁_wt, hw₂_wt, hnu_red, hnu_b_R, h1_R, h2_R, hk_R]
    have hpack_ge :
        (X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) ≤ fpack G := by
      by_contra! hgt
      let δ := ((X₁.card.choose 2 : ℝ) + (X₂.card.choose 2 : ℝ) + 2 * (k : ℝ) + 3 * (m : ℝ) -
        fpack G) / 4
      have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
      dsimp only [δ] at hle; linarith only [hle, hgt]
    have hnat_ineq :
        2 * (X₁.card * (X₁.card - 1)) + 2 * (X₂.card * (X₂.card - 1)) +
          8 * k + 12 * m ≤ n * (n + 1) := by
      have h1 := two_mul_choose_two X₁.card
      have h2 := two_mul_choose_two X₂.card
      have hreal : ((2 * (X₁.card * (X₁.card - 1)) + 2 * (X₂.card * (X₂.card - 1)) +
          8 * k + 12 * m : ℕ) : ℝ) ≤ ((n * (n + 1) : ℕ) : ℝ) := by
        rw [← h1, ← h2]; push_cast; linarith only [hpack_ge, hG]
      exact Nat.cast_le.mp hreal
    exact arith_m_small hn18 hn21 hsum_X h7_2 hX₂_le_X₁ hk2 hgt_m hnat_ineq
  let X₁' : Finset (Fin (n + 1)) :=
    if B₁.card ≤ B₂.card then insert u (X₁.map u.succAboveEmb) else X₁.map u.succAboveEmb
  let X₂' : Finset (Fin (n + 1)) := Finset.univ \ X₁'
  have hX₂'_eq : X₂' =
      if B₁.card ≤ B₂.card then X₂.map u.succAboveEmb else insert u (X₂.map u.succAboveEmb) := by
    have hpart_univ : ∀ v : Fin (n + 1),
        v = u ∨ v ∈ X₁.map u.succAboveEmb ∨ v ∈ X₂.map u.succAboveEmb := by
      intro v
      by_cases hvu : v = u
      · exact Or.inl hvu
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hvu
        by_cases hi : i ∈ X₁
        · exact Or.inr (Or.inl (mem_map_of_mem _ hi))
        · exact Or.inr (Or.inr (mem_map_of_mem _ (mem_sdiff.mpr ⟨mem_univ i, hi⟩)))
    have hd12 : Disjoint (X₁.map u.succAboveEmb) (X₂.map u.succAboveEmb) :=
      Finset.disjoint_map u.succAboveEmb |>.mpr hdisj_X
    dsimp only [X₂', X₁']
    by_cases hB : B₁.card ≤ B₂.card
    · simp only [hB, ↓reduceIte]
      ext v; simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      exact ⟨fun ⟨hnu, hn1⟩ ↦ ((hpart_univ v).resolve_left hnu).resolve_left hn1,
        fun hv2 ↦ ⟨fun h ↦ notMem_map_succAbove u X₂ (h ▸ hv2),
          fun hv1 ↦ Finset.disjoint_right.mp hd12 hv2 hv1⟩⟩
    · simp only [hB, ↓reduceIte]
      ext v; simp only [mem_sdiff, mem_univ, true_and, mem_insert]
      exact ⟨fun hn1 ↦ (hpart_univ v).elim Or.inl
          (fun h ↦ h.elim (fun hv1 ↦ False.elim (hn1 hv1)) Or.inr),
        by rintro (hvu | hv2); rw [hvu]; exact notMem_map_succAbove u X₁; exact Finset.disjoint_right.mp hd12 hv2⟩
  have hcards_blue :
      (graphEdgesIn Gᶜ X₁').card + (graphEdgesIn Gᶜ X₂').card = k + m ∧
      7 ≤ X₁'.card ∧ 7 ≤ X₂'.card ∧
      X₂.card ≤ X₁'.card ∧ X₂.card ≤ X₂'.card := by
    rw [hX₂'_eq]; dsimp only [X₁']
    by_cases hB : B₁.card ≤ B₂.card
    · simp only [hB, ↓reduceIte]
      have hm_B1 : m = B₁.card := Nat.min_eq_left hB
      rw [card_graphEdgesIn_insert_map_succAbove', card_graphEdgesIn_map_succAbove',
        card_insert_of_notMem (notMem_map_succAbove u X₁), card_map, card_map]
      simp_rw [deleteVertex_compl]
      exact ⟨by change k₁ + B₁.card + k₂ = k + m; omega, by omega, h7_2, by omega, le_rfl⟩
    · simp only [hB, ↓reduceIte]
      have hm_B2 : m = B₂.card := Nat.min_eq_right (by omega)
      rw [card_graphEdgesIn_map_succAbove', card_graphEdgesIn_insert_map_succAbove',
        card_insert_of_notMem (notMem_map_succAbove u X₂), card_map, card_map]
      simp_rw [deleteVertex_compl]
      exact ⟨by change k₁ + (k₂ + B₂.card) = k + m; omega, h7_1, by omega, hX₂_le_X₁, by omega⟩
  have hdefect_X₁' : bipartiteCutDefect Gᶜ X₁' = k + m := by
    rw [bipartiteCutDefect_eq_add_graphEdgesIn]; exact hcards_blue.1
  have hsum_X' : X₁'.card + X₂'.card = n + 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (subset_univ X₁')
    rw [Finset.card_univ, Fintype.card_fin] at h; change X₂'.card + X₁'.card = n + 1 at h; omega
  have hred1' : X₁'.card.choose 2 - (X₁'.card - 4) ≤ (graphEdgesIn G X₁').card :=
    sub_four_le_of_sum1 (card_graphEdgesIn_add_compl G X₁') hcards_blue.1 hm_small hcards_blue.2.2.2.1
  have hred2' : X₂'.card.choose 2 - (X₂'.card - 4) ≤ (graphEdgesIn G X₂').card :=
    sub_four_le_of_sum2 (card_graphEdgesIn_add_compl G X₂') hcards_blue.1 hm_small hcards_blue.2.2.2.2
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (X₁'.card.choose 2 : ℝ) + (X₂'.card.choose 2 : ℝ) + 2 * ((k + m : ℕ) : ℝ) - 2 * ε ≤
        fpack G := by
    intro ε hε
    obtain ⟨w₁, hw₁_supp, hw₁_zero, hw₁_le, hw₁_wt⟩ :=
      exists_blob_decomposition (@thm_n_four_proved) G X₁' hcards_blue.2.1
        (graphEdgesIn G X₁') (Subset.refl _) hred1' hε
    obtain ⟨w₂, hw₂_supp, hw₂_zero, hw₂_le, hw₂_wt⟩ :=
      exists_blob_decomposition (@thm_n_four_proved) G X₂' hcards_blue.2.2.1
        (graphEdgesIn G X₂') (Subset.refl _) hred2' hε
    have hw_red : IsFractionalTrianglePacking G (fun T ↦ w₁ T + w₂ T) := by
      refine isFractionalTrianglePacking_add
        (fun T h ↦ (hw₁_supp T h).2) (fun T h ↦ (hw₂_supp T h).2) (fun e ↦ ?_)
      have hd_e : Disjoint (graphEdgesIn G X₁') (graphEdgesIn G X₂') :=
        Disjoint.mono inf_le_right inf_le_right (disjoint_intraEdges disjoint_sdiff_self_right)
      by_cases he1 : e ∈ graphEdgesIn G X₁'
      · rw [hw₂_zero e (Finset.disjoint_left.mp hd_e he1), add_zero]; exact hw₁_le e
      · rw [hw₁_zero e he1, zero_add]; exact hw₂_le e
    have hnu_red : fractionalWeight w₁ + fractionalWeight w₂ ≤ nuStar G := by
      rw [← fractionalWeight_add]; exact hw_red.fractionalWeight_le_nuStar
    have htot1 : ((graphEdgesIn G X₁').card : ℝ) + ((graphEdgesIn Gᶜ X₁').card : ℝ) =
        (X₁'.card.choose 2 : ℝ) := by exact_mod_cast card_graphEdgesIn_add_compl G X₁'
    have htot2 : ((graphEdgesIn G X₂').card : ℝ) + ((graphEdgesIn Gᶜ X₂').card : ℝ) =
        (X₂'.card.choose 2 : ℝ) := by exact_mod_cast card_graphEdgesIn_add_compl G X₂'
    have hkm_R : ((graphEdgesIn Gᶜ X₁').card : ℝ) + ((graphEdgesIn Gᶜ X₂').card : ℝ) =
        ((k + m : ℕ) : ℝ) := by exact_mod_cast hcards_blue.1
    unfold fpack
    linarith only [hw₁_wt, hw₂_wt, hnu_red, hnu_blue, htot1, htot2, hkm_R]
  have hpack_ge :
      (X₁'.card.choose 2 : ℝ) + (X₂'.card.choose 2 : ℝ) + 2 * ((k + m : ℕ) : ℝ) ≤ fpack G := by
    by_contra! hgt
    let δ := ((X₁'.card.choose 2 : ℝ) + (X₂'.card.choose 2 : ℝ) + 2 * ((k + m : ℕ) : ℝ) -
      fpack G) / 4
    have hle := hfor_eps δ (by dsimp only [δ]; linarith only [hgt])
    dsimp only [δ] at hle; linarith only [hle, hgt]
  have hch' := add_choose_two_eq_sq_diff hsum_X'
  rw [Nat.cast_add, Nat.cast_one] at hch'
  have hsq0 : 0 ≤ ((X₁'.card : ℝ) - (X₂'.card : ℝ)) ^ 2 := sq_nonneg _
  have hkm_bound : ((k + m : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 8 := by
    nlinarith only [hpack_ge, hG, hch', hsq0]
  have hkm_le2 : k + m ≤ 2 := by
    have hn21R : (n : ℝ) ≤ 21 := by exact_mod_cast hn21
    have hlt3R : ((k + m : ℕ) : ℝ) < 3 := by linarith only [hkm_bound, hn21R]
    have hlt3 : k + m < 3 := by exact_mod_cast hlt3R
    omega
  refine ⟨X₁', ?_⟩
  have hdec_G : (@bipartiteCutDefect (Fin (n + 1)) _ _ Gᶜ (Classical.decRel Gᶜ.Adj) X₁') =
      bipartiteCutDefect Gᶜ X₁' := by congr 1
  rw [hdec_G, hdefect_X₁']
  exact_mod_cast hkm_le2

/-- Inductive step $n \to n + 1$ for $19 \le n \le 21$ preserving `IsCloseToBipartite _ 2` (blue). -/
theorem lem_almost_bip_step_two_small {n : ℕ} (hn19 : 19 ≤ n) (hn21 : n ≤ 21)
    (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1))
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    (hH : fpack (deleteVertex G u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4)
    (hbip : @IsCloseToBipartite (Fin n) _ _ (deleteVertex G u)ᶜ (Classical.decRel _) 2) :
    @IsCloseToBipartite (Fin (n + 1)) _ _ Gᶜ (Classical.decRel _) 2 := by
  classical
  let H := deleteVertex G u
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hbip' : IsCloseToBipartite Hᶜ 2 := by
    convert hbip using 1
  obtain ⟨X₁, hcov⟩ := hasCoverKProperty_of_close_two H
    (by rw [Fintype.card_fin]; exact hn19)
    (by rw [Fintype.card_fin]; exact hn21)
    (by rw [Fintype.card_fin]; exact hH)
    hbip'
  exact lem_almost_bip_step_of_cover (by omega) hn21 G u hG hcov

/-- Symmetric red-class inductive step $n \to n + 1$ for $19 \le n \le 21$ preserving
`IsCloseToBipartite _ 2`. -/
theorem lem_almost_bip_step_two_small_red {n : ℕ} (hn19 : 19 ≤ n) (hn21 : n ≤ 21)
    (G : SimpleGraph (Fin (n + 1))) (u : Fin (n + 1))
    (hG : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    (hH : fpack (deleteVertex G u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4)
    (hbip : @IsCloseToBipartite (Fin n) _ _ (deleteVertex G u) (Classical.decRel _) 2) :
    @IsCloseToBipartite (Fin (n + 1)) _ _ G (Classical.decRel _) 2 := by
  have hG_c : fpack Gᶜ ≤ (n : ℝ) * ((n : ℝ) + 1) / 4 := by rwa [fpack_compl_eq]
  have hH_c : fpack (deleteVertex Gᶜ u) ≤ (n : ℝ) * ((n : ℝ) - 1) / 4 := by
    rwa [deleteVertex_compl, fpack_compl_eq]
  have hbip_c : @IsCloseToBipartite (Fin n) _ _ (deleteVertex Gᶜ u)ᶜ (Classical.decRel _) 2 := by
    have hEq : (deleteVertex Gᶜ u)ᶜ = deleteVertex G u := by
      rw [deleteVertex_compl, compl_compl]
    convert hbip using 2
  have hout := lem_almost_bip_step_two_small hn19 hn21 Gᶜ u hG_c hH_c hbip_c
  convert hout using 2
  exact (compl_compl G).symm

/-- **Master $L_{18} \to 22$ Chain Lift (`18 → 19 → 20 → 21 → 22`)**:
Along any nested vertex-deletion chain `seq` satisfying $\operatorname{pack}(\mathrm{seq}\, j) \le j(j - 1)/4$
for $18 \le j \le 22$, if either `seq 18` or `(seq 18)ᶜ` admits a `HasCoverKProperty` bipartition,
then one of `seq 22` and `(seq 22)ᶜ` is $2$-close to bipartite! -/
theorem chain_lift_18_to_22
    (seq : (j : ℕ) → SimpleGraph (Fin j))
    (hstep : ∀ j : ℕ, 18 ≤ j → j < 22 → ∃ u : Fin (j + 1), seq j = deleteVertex (seq (j + 1)) u)
    (hpack : ∀ j : ℕ, 18 ≤ j → j ≤ 22 → fpack (seq j) ≤ (j : ℝ) * ((j : ℝ) - 1) / 4)
    (h18 : (∃ X₁ : Finset (Fin 18),
              @HasCoverKProperty (Fin 18) _ _ (seq 18) (Classical.decRel _) X₁) ∨
           (∃ X₁ : Finset (Fin 18),
              @HasCoverKProperty (Fin 18) _ _ (seq 18)ᶜ (Classical.decRel _) X₁)) :
    (@IsCloseToBipartite (Fin 22) _ _ (seq 22) (Classical.decRel _) 2) ∨
    (@IsCloseToBipartite (Fin 22) _ _ (seq 22)ᶜ (Classical.decRel _) 2) := by
  have hp : ∀ m : ℕ, 18 ≤ m → m < 22 →
      fpack (seq (m + 1)) ≤ (m : ℝ) * ((m : ℝ) + 1) / 4 := by
    intro m hm18 hm22
    have h := hpack (m + 1) (by omega) (by omega)
    push_cast at h; linarith
  obtain ⟨u18, hu18⟩ := hstep 18 le_rfl (by decide)
  obtain ⟨u19, hu19⟩ := hstep 19 (by decide) (by decide)
  obtain ⟨u20, hu20⟩ := hstep 20 (by decide) (by decide)
  obtain ⟨u21, hu21⟩ := hstep 21 (by decide) (by decide)
  rcases h18 with ⟨X₁, hcov18⟩ | ⟨X₁, hcov18c⟩
  · -- `HasCoverKProperty (seq 18)` -> `(seq 19)ᶜ` -> `(seq 20)ᶜ` -> `(seq 21)ᶜ` -> `(seq 22)ᶜ`!
    right
    have hc18 : @HasCoverKProperty (Fin 18) _ _ (deleteVertex (seq 19) u18) (Classical.decRel _) X₁ := by
      rw [← hu18]; exact hcov18
    have hb19 : @IsCloseToBipartite (Fin 19) _ _ (seq 19)ᶜ (Classical.decRel _) 2 :=
      lem_almost_bip_step_of_cover le_rfl (by decide) (seq 19) u18 (hp 18 le_rfl (by decide)) hc18
    have hb20 : @IsCloseToBipartite (Fin 20) _ _ (seq 20)ᶜ (Classical.decRel _) 2 :=
      lem_almost_bip_step_two_small le_rfl (by decide) (seq 20) u19 (hp 19 (by decide) (by decide))
        (by rw [← hu19]; exact hpack 19 (by decide) (by decide))
        (by rw [← hu19]; exact hb19)
    have hb21 : @IsCloseToBipartite (Fin 21) _ _ (seq 21)ᶜ (Classical.decRel _) 2 :=
      lem_almost_bip_step_two_small (by decide) (by decide) (seq 21) u20 (hp 20 (by decide) (by decide))
        (by rw [← hu20]; exact hpack 20 (by decide) (by decide))
        (by rw [← hu20]; exact hb20)
    exact lem_almost_bip_step_two_small (by decide) le_rfl (seq 22) u21 (hp 21 (by decide) (by decide))
      (by rw [← hu21]; exact hpack 21 (by decide) (by decide))
      (by rw [← hu21]; exact hb21)
  · -- `HasCoverKProperty (seq 18)ᶜ` -> `(seq 19)` -> `(seq 20)` -> `(seq 21)` -> `(seq 22)`!
    left
    have hc18 : @HasCoverKProperty (Fin 18) _ _ (deleteVertex (seq 19)ᶜ u18) (Classical.decRel _) X₁ := by
      have hEq : deleteVertex (seq 19)ᶜ u18 = (seq 18)ᶜ := by rw [deleteVertex_compl, ← hu18]
      convert hcov18c using 2
    have hb19c : @IsCloseToBipartite (Fin 19) _ _ ((seq 19)ᶜ)ᶜ (Classical.decRel _) 2 :=
      lem_almost_bip_step_of_cover le_rfl (by decide) (seq 19)ᶜ u18
        (by rw [fpack_compl_eq]; exact hp 18 le_rfl (by decide)) hc18
    have hb19 : @IsCloseToBipartite (Fin 19) _ _ (seq 19) (Classical.decRel _) 2 := by
      convert hb19c using 2
      exact (compl_compl _).symm
    have hb20 : @IsCloseToBipartite (Fin 20) _ _ (seq 20) (Classical.decRel _) 2 :=
      lem_almost_bip_step_two_small_red le_rfl (by decide) (seq 20) u19 (hp 19 (by decide) (by decide))
        (by rw [← hu19]; exact hpack 19 (by decide) (by decide))
        (by rw [← hu19]; exact hb19)
    have hb21 : @IsCloseToBipartite (Fin 21) _ _ (seq 21) (Classical.decRel _) 2 :=
      lem_almost_bip_step_two_small_red (by decide) (by decide) (seq 21) u20 (hp 20 (by decide) (by decide))
        (by rw [← hu20]; exact hpack 20 (by decide) (by decide))
        (by rw [← hu20]; exact hb20)
    exact lem_almost_bip_step_two_small_red (by decide) le_rfl (seq 22) u21 (hp 21 (by decide) (by decide))
      (by rw [← hu21]; exact hpack 21 (by decide) (by decide))
      (by rw [← hu21]; exact hb21)

end SmallNCoverAndStep

end Erdos76
