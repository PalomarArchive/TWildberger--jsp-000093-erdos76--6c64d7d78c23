module

public import Erdos76.Lemma2SoundnessBase

/-!
# Soundness of `Lemma2Checker` Part II: Hoisted LP Groups, Wild-Edge Gadgets & Delta-Inherited LPs

Proves (`0` `sorry`s, `0` `native_decide`, standard axioms only):
1. Mask-clique predicate (`IsMask3Clique`), additive/subtractive `loadSlot` & `packSlots` lemmas on
   18-vertex ordered and unordered triples (`ordTriSet`, `legTriSet`).
2. Ancestor `BaseLP18` invariant (`BaseEntriesValid`, `BaseLPValid`), monotonicity across edge
   branches, `loopBaseTrisU_sound` (`tag = 7`), and `loopDropsU_sound` (`tag = 8`).
3. Hoisted fixed-triangle group evaluator soundness (`loopGroupRanksU_sound`,
   `loopTriGroupsInner_sound`, `loopTriGroupsU_sound`).
4. Wild-edge gadget soundness (`loopLegZU_sound`, `loopGadgetLegsU_sound`, `loopWildGadgetsU_sound`)
   and complete LP refutation theorems (`tag1_lp_refutes`, `tag8_delta_lp_refutes`).
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker Erdos76.Lemma2Checker
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. `IsMask3Clique`, Triple Helpers, and Additive/Subtractive `loadSlot` Algebra -/

section MaskCliquesAndLoads

/-- A 3-element vertex subset `T : Finset (Fin N)` whose 3 unordered edges all have set bits in
`colMask`. -/
def IsMask3Clique {N : ℕ} (colMask : ℕ) (T : Finset (Fin N)) : Prop :=
  T.card = 3 ∧ ∀ e ∈ triangleEdges T, colMask.testBit (sym2Rank e) = true

lemma IsMask3Clique.mono {N m₁ m₂ : ℕ} {T : Finset (Fin N)}
    (h : IsMask3Clique m₁ T) (hm : ∀ k, m₁.testBit k = true → m₂.testBit k = true) :
    IsMask3Clique m₂ T :=
  ⟨h.1, fun e he ↦ hm _ (h.2 e he)⟩

lemma IsMask3Clique.isNClique_red {N rMask bMask : ℕ} {G : SimpleGraph (Fin N)}
    {T : Finset (Fin N)} (hG : RespectsMasks rMask bMask G) (hT : IsMask3Clique rMask T) :
    G.IsNClique 3 T := by
  rw [isNClique_iff]
  refine ⟨fun x hx y hy hxy ↦ ?_, hT.1⟩
  have he : s(x, y) ∈ triangleEdges T := mem_triangleEdges_iff.mpr ⟨hxy, hx, hy⟩
  exact hG.adj_of_rMask hxy (hT.2 s(x, y) he)

lemma IsMask3Clique.isNClique_blue {N rMask bMask : ℕ} {G : SimpleGraph (Fin N)}
    {T : Finset (Fin N)} (hG : RespectsMasks rMask bMask G) (hT : IsMask3Clique bMask T) :
    Gᶜ.IsNClique 3 T :=
  hT.isNClique_red (respectsMasks_compl_iff.mpr hG)

lemma loadSlot_eq_zero_of_mask_false {N colMask i : ℕ} {W : Finset (Fin N) → ℕ}
    (hW : ∀ T, W T ≠ 0 → IsMask3Clique colMask T)
    (hbit : colMask.testBit i = false) :
    loadSlot W i = 0 := by
  unfold loadSlot
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hrk : sym2Rank e = i := (Finset.mem_filter.mp he).2
  unfold intSym2Load
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  by_contra hne
  have hcl := hW T hne
  have htb := hcl.2 e (Finset.mem_filter.mp hT).2
  rw [hrk, hbit] at htb
  cases htb

lemma loadSlot_add {N : ℕ} (W₁ W₂ : Finset (Fin N) → ℕ) (i : ℕ) :
    loadSlot (fun T ↦ W₁ T + W₂ T) i = loadSlot W₁ i + loadSlot W₂ i := by
  unfold loadSlot intSym2Load
  simp_rw [Finset.sum_add_distrib]

lemma loadSlot_const_mul {N : ℕ} (c : ℕ) (W : Finset (Fin N) → ℕ) (i : ℕ) :
    loadSlot (fun T ↦ c * W T) i = c * loadSlot W i := by
  unfold loadSlot intSym2Load
  simp_rw [← Finset.mul_sum]

/-- 3-element `Finset (Fin N)` built from three pairwise distinct vertices `u, v, z : Fin N`. -/
def legTriSet {N : ℕ} (u v z : Fin N) : Finset (Fin N) :=
  {u, v, z}

lemma card_legTriSet {N : ℕ} {u v z : Fin N} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    (legTriSet u v z).card = 3 := by
  unfold legTriSet
  rw [Finset.card_insert_of_notMem (by simp [huv, huz]), Finset.card_pair hvz]

lemma triangleEdges_legTriSet {N : ℕ} {u v z : Fin N}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    triangleEdges (legTriSet u v z) = {s(u, v), s(u, z), s(v, z)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [legTriSet, mem_triangleEdges_iff, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff]
    constructor
    · rintro ⟨hne, (rfl | rfl | rfl), (rfl | rfl | rfl)⟩
      · exact (hne rfl).elim
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (hne rfl).elim
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨huv, Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨huv.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨huz, Or.inl rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨huz.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨hvz, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · exact ⟨hvz.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩

lemma loadSlot_single_legTriSet {N : ℕ} {u v z : Fin N}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (w : ℕ) (rk_e : ℕ) :
    loadSlot (fun T ↦ if T = legTriSet u v z then w else 0) rk_e =
      w * ((if rk_e = pairRank u.1 v.1 then 1 else 0) +
           (if rk_e = pairRank u.1 z.1 then 1 else 0) +
           (if rk_e = pairRank v.1 z.1 then 1 else 0)) := by
  let T₀ := legTriSet u v z
  have hEdges := triangleEdges_legTriSet huv huz hvz
  have hint : ∀ e : Sym2 (Fin N),
      intSym2Load (fun T ↦ if T = T₀ then w else 0) e =
        if e ∈ triangleEdges T₀ then w else 0 := by
    intro e
    unfold intSym2Load
    by_cases he : e ∈ triangleEdges T₀
    · rw [Finset.sum_eq_single T₀]
      · simp [he]
      · intro T _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)).elim
    · simp only [he, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hne : T ≠ T₀ := fun h ↦ he (h ▸ (Finset.mem_filter.mp hT).2)
      simp [hne]
  unfold loadSlot
  change (∑ e ∈ (offDiagSym2 (Fin N)).filter (fun e ↦ sym2Rank e = rk_e),
      intSym2Load (fun T ↦ if T = T₀ then w else 0) e) = _
  simp_rw [hint]
  let e0 := pairRank u.1 v.1
  let e1 := pairRank u.1 z.1
  let e2 := pairRank v.1 z.1
  have hmem0 : s(u, v) ∈ offDiagSym2 (Fin N) := by simp [Sym2.mk_isDiag_iff, huv]
  have hmem1 : s(u, z) ∈ offDiagSym2 (Fin N) := by simp [Sym2.mk_isDiag_iff, huz]
  have hmem2 : s(v, z) ∈ offDiagSym2 (Fin N) := by simp [Sym2.mk_isDiag_iff, hvz]
  have hs0 : sym2Rank s(u, v) = e0 := rfl
  have hs1 : sym2Rank s(u, z) = e1 := rfl
  have hs2 : sym2Rank s(v, z) = e2 := rfl
  have he01 : e0 ≠ e1 := fun h ↦ by
    have := sym2Rank_injOn_offDiag N hmem0 hmem1 (hs0.trans (h.trans hs1.symm))
    rw [Sym2.eq_iff] at this
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hvz h2
    · exact huz h1
  have he02 : e0 ≠ e2 := fun h ↦ by
    have := sym2Rank_injOn_offDiag N hmem0 hmem2 (hs0.trans (h.trans hs2.symm))
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact huz h1
  have he12 : e1 ≠ e2 := fun h ↦ by
    have := sym2Rank_injOn_offDiag N hmem1 hmem2 (hs1.trans (h.trans hs2.symm))
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact huz h1
  change _ = w * ((if rk_e = e0 then 1 else 0) + (if rk_e = e1 then 1 else 0) +
    (if rk_e = e2 then 1 else 0))
  by_cases h0 : rk_e = e0
  · subst h0
    have hsing : (offDiagSym2 (Fin N)).filter (fun e ↦ sym2Rank e = e0) = {s(u, v)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨he, h⟩ ↦ sym2Rank_injOn_offDiag N he hmem0 (h.trans hs0.symm),
        fun h ↦ h ▸ ⟨hmem0, hs0⟩⟩
    rw [hsing, Finset.sum_singleton, hEdges]
    simp [he01, he02]
  · by_cases h1 : rk_e = e1
    · subst h1
      have hsing : (offDiagSym2 (Fin N)).filter (fun e ↦ sym2Rank e = e1) = {s(u, z)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨he, h⟩ ↦ sym2Rank_injOn_offDiag N he hmem1 (h.trans hs1.symm),
          fun h ↦ h ▸ ⟨hmem1, hs1⟩⟩
      rw [hsing, Finset.sum_singleton, hEdges]
      simp [Ne.symm he01, he12]
    · by_cases h2 : rk_e = e2
      · subst h2
        have hsing : (offDiagSym2 (Fin N)).filter (fun e ↦ sym2Rank e = e2) = {s(v, z)} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨he, h⟩ ↦ sym2Rank_injOn_offDiag N he hmem2 (h.trans hs2.symm),
            fun h ↦ h ▸ ⟨hmem2, hs2⟩⟩
        rw [hsing, Finset.sum_singleton, hEdges]
        simp [Ne.symm he02, Ne.symm he12]
      · refine (Finset.sum_eq_zero fun e he ↦ ?_).trans (by simp [h0, h1, h2])
        have hrke : sym2Rank e = rk_e := (Finset.mem_filter.mp he).2
        have hnot : e ∉ triangleEdges T₀ := by
          rw [hEdges]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact h0 (hrke.symm.trans hs0)
          · exact h1 (hrke.symm.trans hs1)
          · exact h2 (hrke.symm.trans hs2)
        simp [hnot]

/-- 3-element `Finset (Fin N)` from ordered indices `a < b < c < N` (e.g. `triTrie18` entries). -/
def ordTriSet {N : ℕ} (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < N) : Finset (Fin N) :=
  legTriSet ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hc⟩

lemma isMask3Clique_ordTriSet {N colMask a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < N)
    (hem : ∀ k, (((1 <<< pairRankOrd a b) ||| (1 <<< pairRankOrd a c) |||
        (1 <<< pairRankOrd b c)).testBit k = true) → colMask.testBit k = true) :
    IsMask3Clique colMask (ordTriSet a b c hab hbc hc) := by
  let u : Fin N := ⟨a, by omega⟩
  let v : Fin N := ⟨b, by omega⟩
  let z : Fin N := ⟨c, hc⟩
  have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
  have huz : u ≠ z := Fin.ne_of_val_ne (by dsimp [u, z]; omega)
  have hvz : v ≠ z := Fin.ne_of_val_ne (by dsimp [v, z]; omega)
  refine ⟨card_legTriSet huv huz hvz, fun e he ↦ ?_⟩
  rw [ordTriSet, triangleEdges_legTriSet huv huz hvz] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · apply hem
    dsimp [u, v]
    rw [pairRank_eq_ord hab]
    simp [Nat.testBit_or]
  · apply hem
    dsimp [u, z]
    rw [pairRank_eq_ord (lt_trans hab hbc)]
    simp [Nat.testBit_or]
  · apply hem
    dsimp [v, z]
    rw [pairRank_eq_ord hbc]
    simp [Nat.testBit_or]

lemma packSlots_loadSlot_add_ordTri {N a b c : ℕ}
    (W : Finset (Fin N) → ℕ) (w : ℕ)
    (hab : a < b) (hbc : b < c) (hc : c < N) :
    let T₀ := ordTriSet a b c hab hbc hc
    let W' := fun T ↦ W T + (if T = T₀ then w else 0)
    packSlots 16 (choose2Fast N) (loadSlot W') =
      packSlots 16 (choose2Fast N) (loadSlot W) +
        w * ((1 <<< (16 * pairRankOrd a b)) +
             (1 <<< (16 * pairRankOrd a c)) +
             (1 <<< (16 * pairRankOrd b c))) := by
  intro T₀ W'
  let u : Fin N := ⟨a, by omega⟩
  let v : Fin N := ⟨b, by omega⟩
  let z : Fin N := ⟨c, hc⟩
  have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
  have huz : u ≠ z := Fin.ne_of_val_ne (by dsimp [u, z]; omega)
  have hvz : v ≠ z := Fin.ne_of_val_ne (by dsimp [v, z]; omega)
  have he0_lt : pairRankOrd a b < choose2Fast N := pairRankOrd_lt hab (by omega)
  have he1_lt : pairRankOrd a c < choose2Fast N := pairRankOrd_lt (lt_trans hab hbc) hc
  have he2_lt : pairRankOrd b c < choose2Fast N := pairRankOrd_lt hbc hc
  have hstep : ∀ i < choose2Fast N,
      loadSlot W' i = loadSlot W i +
        w * ((if i = pairRankOrd a b then 1 else 0) +
             (if i = pairRankOrd a c then 1 else 0) +
             (if i = pairRankOrd b c then 1 else 0)) := by
    intro i _
    have hT₀_eq : T₀ = legTriSet u v z := rfl
    have hW'_eq : W' = fun T ↦ W T + (if T = legTriSet u v z then w else 0) := by
      funext T; dsimp only [W']; simp only [hT₀_eq]
    rw [hW'_eq, loadSlot_add, loadSlot_single_legTriSet huv huz hvz w i]
    dsimp [u, v, z]
    rw [pairRank_eq_ord hab, pairRank_eq_ord (lt_trans hab hbc), pairRank_eq_ord hbc]
  rw [packSlots_congr hstep, packSlots_add, ← packSlots_const_mul,
    packSlots_add, packSlots_add, packSlots_single he0_lt, packSlots_single he1_lt,
    packSlots_single he2_lt]

lemma packSlots_loadSlot_sub_ordTri {N a b c : ℕ}
    (W : Finset (Fin N) → ℕ) (wDrop : ℕ)
    (hab : a < b) (hbc : b < c) (hc : c < N)
    (hle : wDrop ≤ W (ordTriSet a b c hab hbc hc)) :
    let T₀ := ordTriSet a b c hab hbc hc
    let W' := fun T ↦ W T - (if T = T₀ then wDrop else 0)
    (∑ T : Finset (Fin N), W' T) = (∑ T : Finset (Fin N), W T) - wDrop ∧
    packSlots 16 (choose2Fast N) (loadSlot W') =
      packSlots 16 (choose2Fast N) (loadSlot W) -
        wDrop * ((1 <<< (16 * pairRankOrd a b)) +
                 (1 <<< (16 * pairRankOrd a c)) +
                 (1 <<< (16 * pairRankOrd b c))) := by
  intro T₀ W'
  have hW_eq : W = fun T ↦ W' T + (if T = T₀ then wDrop else 0) := by
    funext T
    dsimp [W']
    by_cases hT : T = T₀
    · subst hT; dsimp only [T₀] at hle ⊢; simp; omega
    · simp [hT]
  have hsum : (∑ T : Finset (Fin N), W T) = (∑ T : Finset (Fin N), W' T) + wDrop := by
    conv_lhs => rw [hW_eq]
    rw [Finset.sum_add_distrib]
    simp
  have hpack := packSlots_loadSlot_add_ordTri W' wDrop hab hbc hc
  dsimp only at hpack
  rw [← hW_eq] at hpack
  exact ⟨by omega, by omega⟩

end MaskCliquesAndLoads

/-! ### 2. `BaseLP18` Invariant, `loopBaseTrisU_sound` (`tag = 7`) & `loopDropsU_sound` (`tag = 8`) -/

section BaseAndDrops

/-- Entry-by-entry witness decomposition of an ancestor `bTris : List ℕ` recorded by `tag = 7`. -/
inductive BaseEntriesValid (N rMask bMask : ℕ) :
    List ℕ → (Finset (Fin N) → ℕ) → (Finset (Fin N) → ℕ) → Prop where
  | nil : BaseEntriesValid N rMask bMask [] (fun _ ↦ 0) (fun _ ↦ 0)
  | cons_red {entry : ℕ} {rest : List ℕ} {WR₀ WB₀ : Finset (Fin N) → ℕ}
      {tPack : ℕ} (hab : tri18A tPack < tri18B tPack)
      (hbc : tri18B tPack < tri18C tPack) (hc : tri18C tPack < N)
      (hisR : Nat.beq (entry &&& 1) 1 = true)
      (hrk : ((entry >>> 1) &&& 1023) < choose3Fast N)
      (hget : trieGet triTrie18 ((entry >>> 1) &&& 1023) = some tPack)
      (hmask : (rMask &&& tri18EdgeMask tPack) = tri18EdgeMask tPack)
      (htail : BaseEntriesValid N rMask bMask rest WR₀ WB₀) :
      BaseEntriesValid N rMask bMask (entry :: rest)
        (fun T ↦ WR₀ T + if T = ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hc
          then (entry >>> 11) else 0)
        WB₀
  | cons_blue {entry : ℕ} {rest : List ℕ} {WR₀ WB₀ : Finset (Fin N) → ℕ}
      {tPack : ℕ} (hab : tri18A tPack < tri18B tPack)
      (hbc : tri18B tPack < tri18C tPack) (hc : tri18C tPack < N)
      (hisB : Nat.beq (entry &&& 1) 1 = false)
      (hrk : ((entry >>> 1) &&& 1023) < choose3Fast N)
      (hget : trieGet triTrie18 ((entry >>> 1) &&& 1023) = some tPack)
      (hmask : (bMask &&& tri18EdgeMask tPack) = tri18EdgeMask tPack)
      (htail : BaseEntriesValid N rMask bMask rest WR₀ WB₀) :
      BaseEntriesValid N rMask bMask (entry :: rest)
        WR₀
        (fun T ↦ WB₀ T + if T = ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hc
          then (entry >>> 11) else 0)

lemma BaseEntriesValid.mono {N r₁ r₂ b₁ b₂ : ℕ} {ls : List ℕ}
    {WR WB : Finset (Fin N) → ℕ}
    (h : BaseEntriesValid N r₁ b₁ ls WR WB)
    (hr : ∀ k, r₁.testBit k = true → r₂.testBit k = true)
    (hb : ∀ k, b₁.testBit k = true → b₂.testBit k = true) :
    BaseEntriesValid N r₂ b₂ ls WR WB := by
  induction h with
  | nil => exact .nil
  | cons_red hab hbc hc hisR hrk hget hmask _ ih =>
      refine .cons_red hab hbc hc hisR hrk hget ?_ ih
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      cases htb : (tri18EdgeMask _).testBit k
      · simp
      · have h1 : r₁.testBit k = true := by
          have := congrArg (fun x ↦ x.testBit k) hmask
          rw [Nat.testBit_and, htb, Bool.and_true] at this
          exact this
        simp [hr k h1]
  | cons_blue hab hbc hc hisB hrk hget hmask _ ih =>
      refine .cons_blue hab hbc hc hisB hrk hget ?_ ih
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      cases htb : (tri18EdgeMask _).testBit k
      · simp
      · have h1 : b₁.testBit k = true := by
          have := congrArg (fun x ↦ x.testBit k) hmask
          rw [Nat.testBit_and, htb, Bool.and_true] at this
          exact this
        simp [hb k h1]

/-- Packaged ancestor `BaseLP18` invariant carried in `curBase : Option BaseLP18`. -/
def BaseLPValid (N rMask bMask : ℕ) (base : BaseLP18) : Prop :=
  let (baseD, bLR, bLB, bTW, bTris) := base
  0 < baseD ∧ bTW < 32768 ∧
  ∃ WR WB : Finset (Fin N) → ℕ,
    BaseEntriesValid N rMask bMask bTris WR WB ∧
    (∀ T, WR T ≠ 0 → IsMask3Clique rMask T) ∧
    (∀ T, WB T ≠ 0 → IsMask3Clique bMask T) ∧
    bLR = packSlots 16 (choose2Fast N) (loadSlot WR) ∧
    bLB = packSlots 16 (choose2Fast N) (loadSlot WB) ∧
    bTW = (∑ T, WR T) + (∑ T, WB T)

lemma BaseLPValid.mono {N r₁ r₂ b₁ b₂ : ℕ} {base : BaseLP18}
    (h : BaseLPValid N r₁ b₁ base)
    (hr : ∀ k, r₁.testBit k = true → r₂.testBit k = true)
    (hb : ∀ k, b₁.testBit k = true → b₂.testBit k = true) :
    BaseLPValid N r₂ b₂ base := by
  rcases base with ⟨baseD, bLR, bLB, bTW, bTris⟩
  rcases h with ⟨hd, htw, WR, WB, hent, hclR, hclB, hLR, hLB, hTW⟩
  exact ⟨hd, htw, WR, WB, hent.mono hr hb,
    fun T hne ↦ (hclR T hne).mono hr,
    fun T hne ↦ (hclB T hne).mono hb,
    hLR, hLB, hTW⟩

private lemma loopBaseTrisU_succ (baseD maxTriRk rMask bMask r lR lB tw : ℕ)
    (acc : List ℕ) (st : ℕ) :
    loopBaseTrisU baseD maxTriRk rMask bMask (r + 1) lR lB tw acc st =
      (forceNat (st &&& 0x7ffffff) fun entry =>
       forceNat (entry &&& 1) fun isRed =>
       forceNat ((entry >>> 1) &&& 1023) fun rk =>
       forceNat (entry >>> 11) fun wBase =>
       @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × List Nat))
         (natBlt rk maxTriRk && natBlt 0 wBase && Nat.ble wBase baseD)
         none
         (@Option.casesOn (Nat × Nat) (fun _ => Option (Nat × Nat × Nat × List Nat))
           (triFastGet triFast18 rk)
           none
           (fun p =>
             @Prod.casesOn Nat Nat (fun _ => Option (Nat × Nat × Nat × List Nat)) p fun em ladd =>
             forceNat (st >>> 27) fun st' =>
             forceNat (tw + wBase) fun tw' =>
             @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × List Nat)) (natBlt tw' 32768)
               none
               (@Bool.casesOn (fun _ => Option (Nat × Nat × Nat × List Nat)) (Nat.beq isRed 1)
                 (@Bool.casesOn (fun _ => Option (Nat × Nat × Nat × List Nat))
                   (Nat.beq (bMask &&& em) em)
                   none
                   (forceNat (lB + wBase * ladd) fun lB' =>
                     loopBaseTrisU baseD maxTriRk rMask bMask r lR lB' tw' (entry :: acc) st'))
                 (@Bool.casesOn (fun _ => Option (Nat × Nat × Nat × List Nat))
                   (Nat.beq (rMask &&& em) em)
                   none
                   (forceNat (lR + wBase * ladd) fun lR' =>
                     loopBaseTrisU baseD maxTriRk rMask bMask r lR' lB tw'
                       (entry :: acc) st')))))) := rfl

private lemma loopBaseTrisU_aux {N baseD rMask bMask : ℕ} (hN : N ≤ 18) :
    ∀ rem lR lB tw acc st bLR bLB bTW bTris WR WB,
      tw < 32768 →
      BaseEntriesValid N rMask bMask acc WR WB →
      (∀ T, WR T ≠ 0 → IsMask3Clique rMask T) →
      (∀ T, WB T ≠ 0 → IsMask3Clique bMask T) →
      lR = packSlots 16 (choose2Fast N) (loadSlot WR) →
      lB = packSlots 16 (choose2Fast N) (loadSlot WB) →
      tw = (∑ T, WR T) + (∑ T, WB T) →
      loopBaseTrisU baseD (choose3Fast N) rMask bMask rem lR lB tw acc st =
        some (bLR, bLB, bTW, bTris) →
      bTW < 32768 ∧
      ∃ WR' WB' : Finset (Fin N) → ℕ,
        BaseEntriesValid N rMask bMask bTris WR' WB' ∧
        (∀ T, WR' T ≠ 0 → IsMask3Clique rMask T) ∧
        (∀ T, WB' T ≠ 0 → IsMask3Clique bMask T) ∧
        bLR = packSlots 16 (choose2Fast N) (loadSlot WR') ∧
        bLB = packSlots 16 (choose2Fast N) (loadSlot WB') ∧
        bTW = (∑ T, WR' T) + (∑ T, WB' T) := by
  intro rem
  induction rem with
  | zero =>
      intro lR lB tw acc st bLR bLB bTW bTris WR WB htw hent hclR hclB hLR hLB hTW hok
      change (@Bool.casesOn (fun _ => Option (Nat × Nat × Nat × List Nat)) (Nat.beq st 0)
        none (some (lR, lB, tw, acc))) = some (bLR, bLB, bTW, bTris) at hok
      cases hst : Nat.beq st 0 with
      | false => rw [hst] at hok; cases hok
      | true =>
          rw [hst] at hok
          injection hok with h1
          rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          exact ⟨htw, WR, WB, hent, hclR, hclB, hLR, hLB, hTW⟩
  | succ r ih =>
      intro lR lB tw acc st bLR bLB bTW bTris WR WB _ hent hclR hclB hLR hLB hTW hok
      rw [loopBaseTrisU_succ] at hok
      simp only [forceNat_eq] at hok
      set entry := st &&& 0x7ffffff
      set isRed := entry &&& 1
      set rk := (entry >>> 1) &&& 1023
      set wBase := entry >>> 11
      cases hchk : (natBlt rk (choose3Fast N) && natBlt 0 wBase && Nat.ble wBase baseD) with
      | false => rw [hchk] at hok; cases hok
      | true =>
          rw [hchk] at hok
          dsimp only at hok
          simp only [Bool.and_eq_true] at hchk
          have hrk_lt : rk < choose3Fast N := natBlt_eq_true_iff.mp hchk.1.1
          obtain ⟨tPack, hget_t, hfast_t, hab, hbc, hcN, hem_eq, hla_eq⟩ :=
            triTrie18_entry_spec hN hrk_lt
          rw [hfast_t] at hok
          dsimp only at hok
          cases htw' : natBlt (tw + wBase) 32768 with
          | false => rw [htw'] at hok; cases hok
          | true =>
              rw [htw'] at hok
              dsimp only at hok
              have htw_lt : tw + wBase < 32768 := natBlt_eq_true_iff.mp htw'
              let T₀ := ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hcN
              cases hisR : Nat.beq isRed 1 with
              | false =>
                  rw [hisR] at hok
                  dsimp only at hok
                  cases hbm : Nat.beq (bMask &&& tri18EdgeMask tPack) (tri18EdgeMask tPack) with
                  | false => rw [hbm] at hok; cases hok
                  | true =>
                      rw [hbm] at hok
                      dsimp only at hok
                      have hmaskB : (bMask &&& tri18EdgeMask tPack) = tri18EdgeMask tPack :=
                        Nat.eq_of_beq_eq_true hbm
                      have hT₀_clq : IsMask3Clique bMask T₀ := by
                        refine isMask3Clique_ordTriSet hab hbc hcN fun k hk ↦ ?_
                        rw [← hem_eq] at hk
                        have := congrArg (fun x ↦ x.testBit k) hmaskB
                        rw [Nat.testBit_and, hk, Bool.and_true] at this
                        exact this
                      let WB₁ : Finset (Fin N) → ℕ :=
                        fun T ↦ WB T + (if T = T₀ then wBase else 0)
                      have hclB₁ : ∀ T, WB₁ T ≠ 0 → IsMask3Clique bMask T := by
                        intro T hne
                        by_cases hT : T = T₀
                        · subst hT; exact hT₀_clq
                        · simp only [WB₁, hT, ↓reduceIte, Nat.add_zero] at hne
                          exact hclB T hne
                      have hLB₁ : lB + wBase * tri18LoadAdd tPack =
                          packSlots 16 (choose2Fast N) (loadSlot WB₁) := by
                        have hp := packSlots_loadSlot_add_ordTri WB wBase hab hbc hcN
                        dsimp only at hp
                        rw [← hLB, ← hla_eq] at hp
                        exact hp.symm
                      have hTW₁ : tw + wBase = (∑ T, WR T) + (∑ T, WB₁ T) := by
                        dsimp [WB₁]
                        rw [Finset.sum_add_distrib, hTW]
                        simp
                        omega
                      have hent₁ : BaseEntriesValid N rMask bMask (entry :: acc) WR WB₁ :=
                        .cons_blue hab hbc hcN hisR hrk_lt hget_t hmaskB hent
                      exact ih lR (lB + wBase * tri18LoadAdd tPack) (tw + wBase) (entry :: acc)
                        (st >>> 27) bLR bLB bTW bTris WR WB₁ htw_lt hent₁ hclR hclB₁ hLR hLB₁ hTW₁ hok
              | true =>
                  rw [hisR] at hok
                  dsimp only at hok
                  cases hrm : Nat.beq (rMask &&& tri18EdgeMask tPack) (tri18EdgeMask tPack) with
                  | false => rw [hrm] at hok; cases hok
                  | true =>
                      rw [hrm] at hok
                      dsimp only at hok
                      have hmaskR : (rMask &&& tri18EdgeMask tPack) = tri18EdgeMask tPack :=
                        Nat.eq_of_beq_eq_true hrm
                      have hT₀_clq : IsMask3Clique rMask T₀ := by
                        refine isMask3Clique_ordTriSet hab hbc hcN fun k hk ↦ ?_
                        rw [← hem_eq] at hk
                        have := congrArg (fun x ↦ x.testBit k) hmaskR
                        rw [Nat.testBit_and, hk, Bool.and_true] at this
                        exact this
                      let WR₁ : Finset (Fin N) → ℕ :=
                        fun T ↦ WR T + (if T = T₀ then wBase else 0)
                      have hclR₁ : ∀ T, WR₁ T ≠ 0 → IsMask3Clique rMask T := by
                        intro T hne
                        by_cases hT : T = T₀
                        · subst hT; exact hT₀_clq
                        · simp only [WR₁, hT, ↓reduceIte, Nat.add_zero] at hne
                          exact hclR T hne
                      have hLR₁ : lR + wBase * tri18LoadAdd tPack =
                          packSlots 16 (choose2Fast N) (loadSlot WR₁) := by
                        have hp := packSlots_loadSlot_add_ordTri WR wBase hab hbc hcN
                        dsimp only at hp
                        rw [← hLR, ← hla_eq] at hp
                        exact hp.symm
                      have hTW₁ : tw + wBase = (∑ T, WR₁ T) + (∑ T, WB T) := by
                        dsimp [WR₁]
                        rw [Finset.sum_add_distrib, hTW]
                        simp
                        omega
                      have hent₁ : BaseEntriesValid N rMask bMask (entry :: acc) WR₁ WB :=
                        .cons_red hab hbc hcN hisR hrk_lt hget_t hmaskR hent
                      exact ih (lR + wBase * tri18LoadAdd tPack) lB (tw + wBase) (entry :: acc)
                        (st >>> 27) bLR bLB bTW bTris WR₁ WB htw_lt hent₁ hclR₁ hclB hLR₁ hLB hTW₁ hok

theorem tag7_setBaseLP_sound {N baseD rMask bMask nTris st0 bLR bLB bTW : ℕ} {bTris : List ℕ}
    (hN : N ≤ 18) (hd : 0 < baseD)
    (hok : loopBaseTrisU baseD (choose3Fast N) rMask bMask nTris 0 0 0 [] st0 =
      some (bLR, bLB, bTW, bTris)) :
    BaseLPValid N rMask bMask (baseD, bLR, bLB, bTW, bTris) := by
  obtain ⟨htw, WR, WB, hent, hclR, hclB, hLR, hLB, hTW⟩ :=
    loopBaseTrisU_aux hN nTris 0 0 0 [] st0 bLR bLB bTW bTris (fun _ ↦ 0) (fun _ ↦ 0)
      (by decide) .nil (by simp) (by simp) (by simp [loadSlot_zero]) (by simp [loadSlot_zero])
      (by simp) hok
  exact ⟨hd, htw, WR, WB, hent, hclR, hclB, hLR, hLB, hTW⟩

private lemma dropSkipU_sound {N rMask bMask : ℕ} :
    ∀ skipD remT entry remT' WR WB,
      BaseEntriesValid N rMask bMask remT WR WB →
      dropSkipU skipD remT = some (entry, remT') →
      ∃ WR' WB' : Finset (Fin N) → ℕ,
        BaseEntriesValid N rMask bMask remT' WR' WB' ∧
        ((Nat.beq (entry &&& 1) 1 = true ∧
          ∃ (tPack : ℕ) (hab : tri18A tPack < tri18B tPack)
            (hbc : tri18B tPack < tri18C tPack) (hc : tri18C tPack < N),
            ((entry >>> 1) &&& 1023) < choose3Fast N ∧
            trieGet triTrie18 ((entry >>> 1) &&& 1023) = some tPack ∧
            (∀ T, WR' T + (if T = ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hc
                then (entry >>> 11) else 0) ≤ WR T) ∧
            (∀ T, WB' T ≤ WB T)) ∨
         (Nat.beq (entry &&& 1) 1 = false ∧
          ∃ (tPack : ℕ) (hab : tri18A tPack < tri18B tPack)
            (hbc : tri18B tPack < tri18C tPack) (hc : tri18C tPack < N),
            ((entry >>> 1) &&& 1023) < choose3Fast N ∧
            trieGet triTrie18 ((entry >>> 1) &&& 1023) = some tPack ∧
            (∀ T, WR' T ≤ WR T) ∧
            (∀ T, WB' T + (if T = ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hc
                then (entry >>> 11) else 0) ≤ WB T))) := by
  intro skipD
  induction skipD with
  | zero =>
      intro remT entry remT' WR WB hent hok
      cases hent with
      | nil => cases hok
      | cons_red hab hbc hc hisR hrk hget _ htail =>
          change some (_, _) = some (entry, remT') at hok
          injection hok with h1
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact ⟨_, _, htail, Or.inl ⟨hisR, _, hab, hbc, hc, hrk, hget,
            fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩
      | cons_blue hab hbc hc hisB hrk hget _ htail =>
          change some (_, _) = some (entry, remT') at hok
          injection hok with h1
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact ⟨_, _, htail, Or.inr ⟨hisB, _, hab, hbc, hc, hrk, hget,
            fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩
  | succ s ih =>
      intro remT entry remT' WR WB hent hok
      cases hent with
      | nil => cases hok
      | cons_red _ _ _ _ _ _ _ htail =>
          change dropSkipU s _ = some (entry, remT') at hok
          obtain ⟨WR', WB', hent', hcase⟩ := ih _ entry remT' _ _ htail hok
          refine ⟨WR', WB', hent', ?_⟩
          rcases hcase with ⟨hisR, tp, hab', hbc', hc', hrk', hget', hleR, hleB⟩ |
                            ⟨hisB, tp, hab', hbc', hc', hrk', hget', hleR, hleB⟩
          · exact Or.inl ⟨hisR, tp, hab', hbc', hc', hrk', hget',
              fun T ↦ (hleR T).trans (Nat.le_add_right _ _), hleB⟩
          · exact Or.inr ⟨hisB, tp, hab', hbc', hc', hrk', hget',
              fun T ↦ (hleR T).trans (Nat.le_add_right _ _), hleB⟩
      | cons_blue _ _ _ _ _ _ _ htail =>
          change dropSkipU s _ = some (entry, remT') at hok
          obtain ⟨WR', WB', hent', hcase⟩ := ih _ entry remT' _ _ htail hok
          refine ⟨WR', WB', hent', ?_⟩
          rcases hcase with ⟨hisR, tp, hab', hbc', hc', hrk', hget', hleR, hleB⟩ |
                            ⟨hisB, tp, hab', hbc', hc', hrk', hget', hleR, hleB⟩
          · exact Or.inl ⟨hisR, tp, hab', hbc', hc', hrk', hget',
              hleR, fun T ↦ (hleB T).trans (Nat.le_add_right _ _)⟩
          · exact Or.inr ⟨hisB, tp, hab', hbc', hc', hrk', hget',
              hleR, fun T ↦ (hleB T).trans (Nat.le_add_right _ _)⟩

private lemma loopDropsU_succ (mult r : ℕ) (remT : List ℕ) (lR lB tw st : ℕ) :
    loopDropsU mult (r + 1) remT lR lB tw st =
      (forceNat (st &&& 255) fun skipD =>
       forceNat ((st >>> 8) &&& 65535) fun wDrop =>
       @Option.casesOn (Nat × List Nat) (fun _ => Option (Nat × Nat × Nat × Nat))
         (dropSkipU skipD remT)
         none
         (fun p =>
           @Prod.casesOn Nat (List Nat) (fun _ => Option (Nat × Nat × Nat × Nat)) p fun entry remT' =>
           forceNat (entry &&& 1) fun isRed =>
           forceNat ((entry >>> 1) &&& 1023) fun rk =>
           forceNat (entry >>> 11) fun wBase =>
           @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat))
             (natBlt 0 wDrop && Nat.ble wDrop (mult * wBase) && Nat.ble wDrop tw)
             none
             (@Option.casesOn (Nat × Nat) (fun _ => Option (Nat × Nat × Nat × Nat))
               (triFastGet triFast18 rk)
               none
               (fun pt =>
                 @Prod.casesOn Nat Nat (fun _ => Option (Nat × Nat × Nat × Nat)) pt fun _ ladd =>
                 forceNat (st >>> 24) fun st' =>
                 forceNat (tw - wDrop) fun tw' =>
                 @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat)) (Nat.beq isRed 1)
                   (forceNat (lB - wDrop * ladd) fun lB' => loopDropsU mult r remT' lR lB' tw' st')
                   (forceNat (lR - wDrop * ladd) fun lR' => loopDropsU mult r remT' lR' lB tw' st'))))) := rfl

theorem loopDropsU_sound {N rMask bMask mult dRem : ℕ} (hN : N ≤ 18) :
    ∀ remT lR lB tw st lR_out lB_out tw_out st_out WR_cur WB_cur WR_rem WB_rem,
      BaseEntriesValid N rMask bMask remT WR_rem WB_rem →
      (∀ T, mult * WR_rem T ≤ WR_cur T) →
      (∀ T, mult * WB_rem T ≤ WB_cur T) →
      (∀ T, WR_cur T ≠ 0 → IsMask3Clique rMask T) →
      (∀ T, WB_cur T ≠ 0 → IsMask3Clique bMask T) →
      lR = packSlots 16 (choose2Fast N) (loadSlot WR_cur) →
      lB = packSlots 16 (choose2Fast N) (loadSlot WB_cur) →
      tw = (∑ T, WR_cur T) + (∑ T, WB_cur T) →
      loopDropsU mult dRem remT lR lB tw st = some (lR_out, lB_out, tw_out, st_out) →
      ∃ WR_out WB_out : Finset (Fin N) → ℕ,
        (∀ T, WR_out T ≠ 0 → IsMask3Clique rMask T) ∧
        (∀ T, WB_out T ≠ 0 → IsMask3Clique bMask T) ∧
        lR_out = packSlots 16 (choose2Fast N) (loadSlot WR_out) ∧
        lB_out = packSlots 16 (choose2Fast N) (loadSlot WB_out) ∧
        tw_out = (∑ T, WR_out T) + (∑ T, WB_out T) ∧
        tw_out ≤ tw := by
  induction dRem with
  | zero =>
      intro remT lR lB tw st lR_out lB_out tw_out st_out WR_cur WB_cur _ _ _ _ _
        hclR hclB hLR hLB hTW hok
      change some (lR, lB, tw, st) = some (lR_out, lB_out, tw_out, st_out) at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, _⟩
      exact ⟨WR_cur, WB_cur, hclR, hclB, hLR, hLB, hTW, le_rfl⟩
  | succ r ih =>
      intro remT lR lB tw st lR_out lB_out tw_out st_out WR_cur WB_cur WR_rem WB_rem
        hent hleR_cur hleB_cur hclR hclB hLR hLB hTW hok
      rw [loopDropsU_succ] at hok
      simp only [forceNat_eq] at hok
      set skipD := st &&& 255
      set wDrop := (st >>> 8) &&& 65535
      cases hskip : dropSkipU skipD remT with
      | none => rw [hskip] at hok; cases hok
      | some p =>
          rcases p with ⟨entry, remT'⟩
          rw [hskip] at hok
          dsimp only at hok
          set isRed := entry &&& 1
          set rk := (entry >>> 1) &&& 1023
          set wBase := entry >>> 11
          cases hchk : (natBlt 0 wDrop && Nat.ble wDrop (mult * wBase) && Nat.ble wDrop tw) with
          | false => rw [hchk] at hok; cases hok
          | true =>
              rw [hchk] at hok
              dsimp only at hok
              simp only [Bool.and_eq_true] at hchk
              have hw_le_mb : wDrop ≤ mult * wBase := natBle_eq_true_iff.mp hchk.1.2
              have hw_le_tw : wDrop ≤ tw := natBle_eq_true_iff.mp hchk.2
              obtain ⟨WR_rem', WB_rem', hent', hcase⟩ :=
                dropSkipU_sound skipD remT entry remT' WR_rem WB_rem hent hskip
              rcases hcase with ⟨hisR, tPack, hab, hbc, hcN, hrk_lt, hget_t, hremR, hremB⟩ |
                                ⟨hisB, tPack, hab, hbc, hcN, hrk_lt, hget_t, hremR, hremB⟩
              · obtain ⟨tp2, hget2, hfast2, _, _, _, _, hla2⟩ := triTrie18_entry_spec hN hrk_lt
                rw [hget_t] at hget2
                injection hget2 with htp; subst htp
                rw [hfast2] at hok
                dsimp only at hok
                rw [hisR] at hok
                dsimp only at hok
                let T₀ := ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hcN
                have hT₀_ge : wDrop ≤ WR_cur T₀ := by
                  have h1 := Nat.mul_le_mul_left mult (hremR T₀)
                  rw [Nat.mul_add] at h1
                  dsimp only [T₀] at h1
                  simp only [↓reduceIte] at h1
                  have h2 := hleR_cur T₀
                  dsimp only [T₀] at h2 ⊢
                  dsimp only [wBase] at hw_le_mb
                  omega
                let WR_cur' : Finset (Fin N) → ℕ :=
                  fun T ↦ WR_cur T - (if T = T₀ then wDrop else 0)
                obtain ⟨hsum_sub, hpack_sub⟩ :=
                  packSlots_loadSlot_sub_ordTri WR_cur wDrop hab hbc hcN hT₀_ge
                dsimp only at hsum_sub hpack_sub
                have hleR_cur' : ∀ T, mult * WR_rem' T ≤ WR_cur' T := by
                  intro T
                  have h1 := Nat.mul_le_mul_left mult (hremR T)
                  rw [Nat.mul_add] at h1
                  have h2 := hleR_cur T
                  dsimp only [WR_cur']
                  by_cases hT : T = T₀
                  · subst hT
                    dsimp only [T₀] at h1 h2 ⊢
                    simp only [↓reduceIte] at h1 ⊢
                    dsimp only [wBase] at hw_le_mb
                    omega
                  · have hT' : T ≠ ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hcN := hT
                    simp only [hT, hT', ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h1 ⊢
                    omega
                have hleB_cur' : ∀ T, mult * WB_rem' T ≤ WB_cur T :=
                  fun T ↦ (Nat.mul_le_mul_left mult (hremB T)).trans (hleB_cur T)
                have hclR' : ∀ T, WR_cur' T ≠ 0 → IsMask3Clique rMask T :=
                  fun T hne ↦ hclR T (by dsimp [WR_cur'] at hne; omega)
                have hLR' : lR - wDrop * tri18LoadAdd tPack =
                    packSlots 16 (choose2Fast N) (loadSlot WR_cur') := by
                  rw [hLR, hla2]; exact hpack_sub.symm
                have hTW' : tw - wDrop = (∑ T, WR_cur' T) + (∑ T, WB_cur T) := by
                  have hle_sum : WR_cur T₀ ≤ ∑ T, WR_cur T :=
                    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ T₀)
                  rw [hsum_sub, hTW]; omega
                obtain ⟨WR_o, WB_o, hcR_o, hcB_o, hlR_o, hlB_o, htw_o, hle_tw⟩ :=
                  ih remT' (lR - wDrop * tri18LoadAdd tPack) lB (tw - wDrop) (st >>> 24)
                    lR_out lB_out tw_out st_out WR_cur' WB_cur WR_rem' WB_rem'
                    hent' hleR_cur' hleB_cur' hclR' hclB hLR' hLB hTW' hok
                exact ⟨WR_o, WB_o, hcR_o, hcB_o, hlR_o, hlB_o, htw_o, by omega⟩
              · obtain ⟨tp2, hget2, hfast2, _, _, _, _, hla2⟩ := triTrie18_entry_spec hN hrk_lt
                rw [hget_t] at hget2
                injection hget2 with htp; subst htp
                rw [hfast2] at hok
                dsimp only at hok
                rw [hisB] at hok
                dsimp only at hok
                let T₀ := ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hcN
                have hT₀_ge : wDrop ≤ WB_cur T₀ := by
                  have h1 := Nat.mul_le_mul_left mult (hremB T₀)
                  rw [Nat.mul_add] at h1
                  dsimp only [T₀] at h1
                  simp only [↓reduceIte] at h1
                  have h2 := hleB_cur T₀
                  dsimp only [T₀] at h2 ⊢
                  dsimp only [wBase] at hw_le_mb
                  omega
                let WB_cur' : Finset (Fin N) → ℕ :=
                  fun T ↦ WB_cur T - (if T = T₀ then wDrop else 0)
                obtain ⟨hsum_sub, hpack_sub⟩ :=
                  packSlots_loadSlot_sub_ordTri WB_cur wDrop hab hbc hcN hT₀_ge
                dsimp only at hsum_sub hpack_sub
                have hleR_cur' : ∀ T, mult * WR_rem' T ≤ WR_cur T :=
                  fun T ↦ (Nat.mul_le_mul_left mult (hremR T)).trans (hleR_cur T)
                have hleB_cur' : ∀ T, mult * WB_rem' T ≤ WB_cur' T := by
                  intro T
                  have h1 := Nat.mul_le_mul_left mult (hremB T)
                  rw [Nat.mul_add] at h1
                  have h2 := hleB_cur T
                  dsimp only [WB_cur']
                  by_cases hT : T = T₀
                  · subst hT
                    dsimp only [T₀] at h1 h2 ⊢
                    simp only [↓reduceIte] at h1 ⊢
                    dsimp only [wBase] at hw_le_mb
                    omega
                  · have hT' : T ≠ ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hcN := hT
                    simp only [hT, hT', ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h1 ⊢
                    omega
                have hclB' : ∀ T, WB_cur' T ≠ 0 → IsMask3Clique bMask T :=
                  fun T hne ↦ hclB T (by dsimp [WB_cur'] at hne; omega)
                have hLB' : lB - wDrop * tri18LoadAdd tPack =
                    packSlots 16 (choose2Fast N) (loadSlot WB_cur') := by
                  rw [hLB, hla2]; exact hpack_sub.symm
                have hTW' : tw - wDrop = (∑ T, WR_cur T) + (∑ T, WB_cur' T) := by
                  have hle_sum : WB_cur T₀ ≤ ∑ T, WB_cur T :=
                    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ T₀)
                  rw [hsum_sub, hTW]; omega
                obtain ⟨WR_o, WB_o, hcR_o, hcB_o, hlR_o, hlB_o, htw_o, hle_tw⟩ :=
                  ih remT' lR (lB - wDrop * tri18LoadAdd tPack) (tw - wDrop) (st >>> 24)
                    lR_out lB_out tw_out st_out WR_cur WB_cur' WR_rem' WB_rem'
                    hent' hleR_cur' hleB_cur' hclR hclB' hLR hLB' hTW' hok
                exact ⟨WR_o, WB_o, hcR_o, hcB_o, hlR_o, hlB_o, htw_o, by omega⟩

end BaseAndDrops

/-! ### 3. Hoisted Fixed-Triangle Group Evaluator (`loopTriGroupsU_sound`) -/

section HoistedGroups

private lemma loopGroupRanksU_mono (maxTriRk : ℕ) :
    ∀ cnt grpEM grpAdd st grpEM' grpAdd' st',
      loopGroupRanksU maxTriRk cnt grpEM grpAdd st = some (grpEM', grpAdd', st') →
      ∀ k, grpEM.testBit k = true → grpEM'.testBit k = true := by
  intro cnt
  induction cnt with
  | zero =>
      intro grpEM grpAdd st grpEM' grpAdd' st' hok k hk
      change some (grpEM, grpAdd, st) = some (grpEM', grpAdd', st') at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨rfl, _⟩
      exact hk
  | succ r ih =>
      intro grpEM grpAdd st grpEM' grpAdd' st' hok k hk
      dsimp only [loopGroupRanksU] at hok
      cases hlt : natBlt (st &&& 1023) maxTriRk with
      | false => rw [hlt] at hok; cases hok
      | true =>
          rw [hlt] at hok
          dsimp only at hok
          cases hf : triFastGet triFast18 (st &&& 1023) with
          | none => rw [hf] at hok; cases hok
          | some p =>
              rcases p with ⟨em, ladd⟩
              rw [hf] at hok
              dsimp only at hok
              exact ih (grpEM ||| em) (grpAdd + ladd) (st >>> 10) grpEM' grpAdd' st' hok k
                (by simp [Nat.testBit_or, hk])

private lemma loopGroupRanksU_sound {N colMask w : ℕ} (hN : N ≤ 18) :
    ∀ cnt grpEM grpAdd st grpEM' grpAdd' st' (W : Finset (Fin N) → ℕ),
      (∀ T, W T ≠ 0 → IsMask3Clique colMask T) →
      (∀ k, grpEM'.testBit k = true → colMask.testBit k = true) →
      loopGroupRanksU (choose3Fast N) cnt grpEM grpAdd st = some (grpEM', grpAdd', st') →
      ∃ W' : Finset (Fin N) → ℕ,
        (∀ T, W' T ≠ 0 → IsMask3Clique colMask T) ∧
        (∑ T, W' T) = (∑ T, W T) + w * cnt ∧
        packSlots 16 (choose2Fast N) (loadSlot W') + w * grpAdd =
          packSlots 16 (choose2Fast N) (loadSlot W) + w * grpAdd' := by
  intro cnt
  induction cnt with
  | zero =>
      intro grpEM grpAdd st grpEM' grpAdd' st' W hcl _ hok
      change some (grpEM, grpAdd, st) = some (grpEM', grpAdd', st') at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact ⟨W, hcl, by simp, rfl⟩
  | succ r ih =>
      intro grpEM grpAdd st grpEM' grpAdd' st' W hcl hsub hok
      dsimp only [loopGroupRanksU] at hok
      set rk := st &&& 1023
      cases hlt : natBlt rk (choose3Fast N) with
      | false => rw [hlt] at hok; cases hok
      | true =>
          rw [hlt] at hok
          dsimp only at hok
          have hrk_lt : rk < choose3Fast N := natBlt_eq_true_iff.mp hlt
          obtain ⟨tPack, _, hfast, hab, hbc, hcN, hem_eq, hla_eq⟩ :=
            triTrie18_entry_spec hN hrk_lt
          rw [hfast] at hok
          dsimp only at hok
          have hmono := loopGroupRanksU_mono (choose3Fast N) r
            (grpEM ||| tri18EdgeMask tPack) (grpAdd + tri18LoadAdd tPack) (st >>> 10)
            grpEM' grpAdd' st' hok
          let T₀ := ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack) hab hbc hcN
          have hT₀_clq : IsMask3Clique colMask T₀ := by
            refine isMask3Clique_ordTriSet hab hbc hcN fun k hk ↦ ?_
            rw [← hem_eq] at hk
            exact hsub k (hmono k (by simp [Nat.testBit_or, hk]))
          let W₁ : Finset (Fin N) → ℕ := fun T ↦ W T + (if T = T₀ then w else 0)
          have hcl₁ : ∀ T, W₁ T ≠ 0 → IsMask3Clique colMask T := by
            intro T hne
            by_cases hT : T = T₀
            · subst hT; exact hT₀_clq
            · simp only [W₁, hT, ↓reduceIte, Nat.add_zero] at hne
              exact hcl T hne
          have hsum₁ : (∑ T, W₁ T) = (∑ T, W T) + w := by
            dsimp [W₁]; rw [Finset.sum_add_distrib]; simp
          have hpack₁ := packSlots_loadSlot_add_ordTri W w hab hbc hcN
          dsimp only at hpack₁
          rw [← hla_eq] at hpack₁
          obtain ⟨W', hcl', hsum', hpack'⟩ :=
            ih (grpEM ||| tri18EdgeMask tPack) (grpAdd + tri18LoadAdd tPack) (st >>> 10)
              grpEM' grpAdd' st' W₁ hcl₁ hsub hok
          refine ⟨W', hcl', ?_, ?_⟩
          · rw [hsum', hsum₁]; ring
          · have : packSlots 16 (choose2Fast N) (loadSlot W') + w * grpAdd +
                w * tri18LoadAdd tPack =
              packSlots 16 (choose2Fast N) (loadSlot W) + w * grpAdd' +
                w * tri18LoadAdd tPack := by
              calc
                packSlots 16 (choose2Fast N) (loadSlot W') + w * grpAdd + w * tri18LoadAdd tPack
                    = packSlots 16 (choose2Fast N) (loadSlot W') +
                        w * (grpAdd + tri18LoadAdd tPack) := by ring
                _ = packSlots 16 (choose2Fast N) (loadSlot W₁) + w * grpAdd' := hpack'
                _ = packSlots 16 (choose2Fast N) (loadSlot W) + w * grpAdd' +
                      w * tri18LoadAdd tPack := by rw [hpack₁]; ring
            omega

private lemma loopTriGroupsInner_succ (denom maxTriRk r allEM lp tw st : ℕ) :
    loopTriGroupsInner denom maxTriRk (r + 1) allEM lp tw st =
      (forceNat (st &&& 65535) fun w =>
       forceNat ((st >>> 16) &&& 255) fun cnt =>
       @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat))
         (natBlt 0 w && Nat.ble w denom && natBlt 0 cnt)
         none
         (forceNat (st >>> 24) fun st1 =>
          @Option.casesOn (Nat × Nat × Nat) (fun _ => Option (Nat × Nat × Nat × Nat))
            (loopGroupRanksU maxTriRk cnt allEM 0 st1)
            none
            (fun p =>
              @Prod.casesOn Nat (Nat × Nat) (fun _ => Option (Nat × Nat × Nat × Nat)) p fun allEM' p2 =>
              @Prod.casesOn Nat Nat (fun _ => Option (Nat × Nat × Nat × Nat)) p2 fun grpAdd st2 =>
              forceNat st2 fun st2' =>
              loopTriGroupsInner denom maxTriRk r allEM' (lp + w * grpAdd) (tw + w * cnt) st2'))) := rfl

private lemma loopTriGroupsInner_mono (denom maxTriRk : ℕ) :
    ∀ gRem allEM lp tw st allEM' lp' tw' st',
      loopTriGroupsInner denom maxTriRk gRem allEM lp tw st = some (allEM', lp', tw', st') →
      ∀ k, allEM.testBit k = true → allEM'.testBit k = true := by
  intro gRem
  induction gRem with
  | zero =>
      intro allEM lp tw st allEM' lp' tw' st' hok k hk
      change some (allEM, lp, tw, st) = some (allEM', lp', tw', st') at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨rfl, _⟩
      exact hk
  | succ r ih =>
      intro allEM lp tw st allEM' lp' tw' st' hok k hk
      rw [loopTriGroupsInner_succ] at hok
      simp only [forceNat_eq] at hok
      set w := st &&& 65535
      set cnt := (st >>> 16) &&& 255
      cases hchk : (natBlt 0 w && Nat.ble w denom && natBlt 0 cnt) with
      | false => rw [hchk] at hok; cases hok
      | true =>
          rw [hchk] at hok
          dsimp only at hok
          cases hgrp : loopGroupRanksU maxTriRk cnt allEM 0 (st >>> 24) with
          | none => rw [hgrp] at hok; cases hok
          | some p =>
              rcases p with ⟨em1, grpAdd, st2⟩
              rw [hgrp] at hok
              dsimp only at hok
              have hm1 := loopGroupRanksU_mono maxTriRk cnt allEM 0 (st >>> 24) em1 grpAdd st2 hgrp
              exact ih em1 (lp + w * grpAdd) (tw + w * cnt) st2 allEM' lp' tw' st' hok k (hm1 k hk)

private lemma loopTriGroupsInner_sound {N denom colMask : ℕ} (hN : N ≤ 18) :
    ∀ gRem allEM lp tw st allEM' lp' tw' st' (W : Finset (Fin N) → ℕ) (otherTW : ℕ),
      (∀ T, W T ≠ 0 → IsMask3Clique colMask T) →
      lp = packSlots 16 (choose2Fast N) (loadSlot W) →
      tw = (∑ T, W T) + otherTW →
      (∀ k, allEM'.testBit k = true → colMask.testBit k = true) →
      loopTriGroupsInner denom (choose3Fast N) gRem allEM lp tw st =
        some (allEM', lp', tw', st') →
      ∃ W' : Finset (Fin N) → ℕ,
        (∀ T, W' T ≠ 0 → IsMask3Clique colMask T) ∧
        lp' = packSlots 16 (choose2Fast N) (loadSlot W') ∧
        tw' = (∑ T, W' T) + otherTW := by
  intro gRem
  induction gRem with
  | zero =>
      intro allEM lp tw st allEM' lp' tw' st' W otherTW hcl hlp htw _ hok
      change some (allEM, lp, tw, st) = some (allEM', lp', tw', st') at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, _⟩
      exact ⟨W, hcl, hlp, htw⟩
  | succ r ih =>
      intro allEM lp tw st allEM' lp' tw' st' W otherTW hcl hlp htw hsub hok
      rw [loopTriGroupsInner_succ] at hok
      simp only [forceNat_eq] at hok
      set w := st &&& 65535
      set cnt := (st >>> 16) &&& 255
      cases hchk : (natBlt 0 w && Nat.ble w denom && natBlt 0 cnt) with
      | false => rw [hchk] at hok; cases hok
      | true =>
          rw [hchk] at hok
          dsimp only at hok
          cases hgrp : loopGroupRanksU (choose3Fast N) cnt allEM 0 (st >>> 24) with
          | none => rw [hgrp] at hok; cases hok
          | some p =>
              rcases p with ⟨em1, grpAdd, st2⟩
              rw [hgrp] at hok
              dsimp only at hok
              have hm2 := loopTriGroupsInner_mono denom (choose3Fast N) r
                em1 (lp + w * grpAdd) (tw + w * cnt) st2 allEM' lp' tw' st' hok
              obtain ⟨W₁, hcl₁, hsum₁, hpack₁⟩ :=
                loopGroupRanksU_sound (colMask := colMask) (w := w) hN
                  cnt allEM 0 (st >>> 24) em1 grpAdd st2 W hcl
                  (fun k hk ↦ hsub k (hm2 k hk)) hgrp
              rw [Nat.mul_zero, Nat.add_zero, ← hlp] at hpack₁
              exact ih em1 (lp + w * grpAdd) (tw + w * cnt) st2 allEM' lp' tw' st'
                W₁ otherTW hcl₁ hpack₁.symm (by rw [htw, hsum₁]; ring) hsub hok

theorem loopTriGroupsU_sound {N denom colMask gRem lp0 tw0 st0 lp' tw' stEnd : ℕ}
    {W : Finset (Fin N) → ℕ} {otherTW : ℕ}
    (hN : N ≤ 18)
    (hcl : ∀ T, W T ≠ 0 → IsMask3Clique colMask T)
    (hlp : lp0 = packSlots 16 (choose2Fast N) (loadSlot W))
    (htw : tw0 = (∑ T, W T) + otherTW)
    (hok : loopTriGroupsU denom (choose3Fast N) colMask gRem lp0 tw0 st0 =
      some (lp', tw', stEnd)) :
    tw' < 32768 ∧
    ∃ W' : Finset (Fin N) → ℕ,
      (∀ T, W' T ≠ 0 → IsMask3Clique colMask T) ∧
      lp' = packSlots 16 (choose2Fast N) (loadSlot W') ∧
      tw' = (∑ T, W' T) + otherTW := by
  unfold loopTriGroupsU at hok
  cases hinner : loopTriGroupsInner denom (choose3Fast N) gRem 0 lp0 tw0 st0 with
  | none => rw [hinner] at hok; cases hok
  | some p =>
      rcases p with ⟨allEM, lp1, tw1, st1⟩
      rw [hinner] at hok
      dsimp only at hok
      simp only [forceNat_eq] at hok
      cases hchk : (Nat.beq (colMask &&& allEM) allEM && natBlt tw1 32768) with
      | false => rw [hchk] at hok; cases hok
      | true =>
          rw [hchk] at hok
          dsimp only at hok
          injection hok with h1
          rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, _⟩
          rw [Bool.and_eq_true] at hchk
          have hand : (colMask &&& allEM) = allEM := Nat.eq_of_beq_eq_true hchk.1
          have hsub : ∀ k, allEM.testBit k = true → colMask.testBit k = true := by
            intro k hk
            have := congrArg (fun x ↦ x.testBit k) hand
            rw [Nat.testBit_and, hk, Bool.and_true] at this
            exact this
          exact ⟨natBlt_eq_true_iff.mp hchk.2,
            loopTriGroupsInner_sound hN gRem 0 lp0 tw0 st0 allEM lp1 tw1 st1
              W otherTW hcl hlp htw hsub hinner⟩

end HoistedGroups

/-! ### 4. Wild-Edge Gadgets (`loopWildGadgetsU_sound`) & Primal LP Refutations (`tag = 1, 8`) -/

section WildGadgetsAndRefutation

private lemma loopLegZU_succ (sRow u v r z zm uAdd cnt : ℕ) :
    loopLegZU sRow u v (r + 1) z zm uAdd cnt =
      (@Bool.casesOn (fun _ => Option (Nat × Nat)) (Nat.beq zm 0)
        (forceNat (z + 1) fun z1 =>
         forceNat (zm >>> 1) fun zm' =>
         @Bool.casesOn (fun _ => Option (Nat × Nat)) (Nat.beq (zm &&& 1) 0)
           (@Bool.casesOn (fun _ => Option (Nat × Nat))
             (!Nat.beq z u && !Nat.beq z v && Nat.beq ((sRow >>> z) &&& 1) 1)
             none
             (forceNat (pairRank u z) fun puz =>
              forceNat (pairRank v z) fun pvz =>
              forceNat (uAdd + (1 <<< (16 * puz)) + (1 <<< (16 * pvz))) fun uAdd' =>
              forceNat (cnt + 1) fun cnt' =>
              loopLegZU sRow u v r z1 zm' uAdd' cnt'))
           (loopLegZU sRow u v r z1 zm' uAdd cnt))
        (some (uAdd, cnt))) := rfl

private lemma loopLegZU_sound {N sRow u v : ℕ} (hu : u < v) (hv : v < N) :
    ∀ rem z zm uAdd cnt uAddOut cntOut (uSlot : ℕ → ℕ) (ZW : Finset (Fin N) → ℕ),
      z + rem = N →
      uAdd = packSlots 16 (choose2Fast N) uSlot →
      (∀ i < choose2Fast N, uSlot i ≤ cnt) →
      (∑ T, ZW T) = cnt →
      (∀ T, ZW T ≠ 0 → ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧
        T = legTriSet ⟨u, by omega⟩ ⟨v, hv⟩ w ∧ sRow.testBit w.1 = true) →
      loadSlot ZW (pairRankOrd u v) = cnt →
      (∀ i < choose2Fast N, i ≠ pairRankOrd u v → loadSlot ZW i = uSlot i) →
      (∀ i < choose2Fast N, i ≠ pairRankOrd u v → uSlot i ≠ 0 →
        ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧ sRow.testBit w.1 = true ∧
          (i = pairRank u w.1 ∨ i = pairRank v w.1)) →
      loopLegZU sRow u v rem z zm uAdd cnt = some (uAddOut, cntOut) →
      ∃ (uSlot' : ℕ → ℕ) (ZW' : Finset (Fin N) → ℕ),
        uAddOut = packSlots 16 (choose2Fast N) uSlot' ∧
        (∀ i < choose2Fast N, uSlot' i ≤ cntOut) ∧
        (∑ T, ZW' T) = cntOut ∧
        (∀ T, ZW' T ≠ 0 → ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧
          T = legTriSet ⟨u, by omega⟩ ⟨v, hv⟩ w ∧ sRow.testBit w.1 = true) ∧
        loadSlot ZW' (pairRankOrd u v) = cntOut ∧
        (∀ i < choose2Fast N, i ≠ pairRankOrd u v → loadSlot ZW' i = uSlot' i) ∧
        (∀ i < choose2Fast N, i ≠ pairRankOrd u v → uSlot' i ≠ 0 →
          ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧ sRow.testBit w.1 = true ∧
            (i = pairRank u w.1 ∨ i = pairRank v w.1)) := by
  intro rem
  induction rem with
  | zero =>
      intro z zm uAdd cnt uAddOut cntOut uSlot ZW _ hpack hle hsum hsupp hprk hother hsrc hok
      change (@Bool.casesOn (fun _ => Option (Nat × Nat)) (Nat.beq zm 0) none (some (uAdd, cnt))) =
        some (uAddOut, cntOut) at hok
      cases hzm : Nat.beq zm 0 with
      | false => rw [hzm] at hok; cases hok
      | true =>
          rw [hzm] at hok
          injection hok with h1
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact ⟨uSlot, ZW, hpack, hle, hsum, hsupp, hprk, hother, hsrc⟩
  | succ r ih =>
      intro z zm uAdd cnt uAddOut cntOut uSlot ZW hzN hpack hle hsum hsupp hprk hother hsrc hok
      have hz_lt : z < N := by omega
      rw [loopLegZU_succ] at hok
      cases hzm0 : Nat.beq zm 0 with
      | true =>
          rw [hzm0] at hok
          injection hok with h1
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact ⟨uSlot, ZW, hpack, hle, hsum, hsupp, hprk, hother, hsrc⟩
      | false =>
          rw [hzm0] at hok
          dsimp only at hok
          simp only [forceNat_eq] at hok
          cases hb0 : Nat.beq (zm &&& 1) 0 with
          | true =>
              rw [hb0] at hok
              dsimp only at hok
              exact ih (z + 1) (zm >>> 1) uAdd cnt uAddOut cntOut uSlot ZW
                (by omega) hpack hle hsum hsupp hprk hother hsrc hok
          | false =>
              rw [hb0] at hok
              dsimp only at hok
              cases hleg : (!Nat.beq z u && !Nat.beq z v && Nat.beq ((sRow >>> z) &&& 1) 1) with
              | false => rw [hleg] at hok; cases hok
              | true =>
                  rw [hleg] at hok
                  dsimp only at hok
                  simp only [Bool.and_eq_true, Bool.not_eq_true', natBeq_eq_false_iff,
                    beq_shift_and_one_one_iff] at hleg
                  rcases hleg with ⟨⟨hzu, hzv⟩, hsrow_z⟩
                  let uf : Fin N := ⟨u, by omega⟩
                  let vf : Fin N := ⟨v, hv⟩
                  let zf : Fin N := ⟨z, hz_lt⟩
                  have huv_f : uf ≠ vf := Fin.ne_of_val_ne (by dsimp [uf, vf]; omega)
                  have huz_f : uf ≠ zf := Fin.ne_of_val_ne (Ne.symm hzu)
                  have hvz_f : vf ≠ zf := Fin.ne_of_val_ne (Ne.symm hzv)
                  set puz := pairRank u z
                  set pvz := pairRank v z
                  have hpuz_lt : puz < choose2Fast N := pairRank_lt (Ne.symm hzu) (by omega) hz_lt
                  have hpvz_lt : pvz < choose2Fast N := pairRank_lt (Ne.symm hzv) hv hz_lt
                  have hmem_uv : s(uf, vf) ∈ offDiagSym2 (Fin N) := by
                    simp [Sym2.mk_isDiag_iff, huv_f]
                  have hmem_uz : s(uf, zf) ∈ offDiagSym2 (Fin N) := by
                    simp [Sym2.mk_isDiag_iff, huz_f]
                  have hmem_vz : s(vf, zf) ∈ offDiagSym2 (Fin N) := by
                    simp [Sym2.mk_isDiag_iff, hvz_f]
                  have hpuz_ne_prk : puz ≠ pairRankOrd u v := fun h ↦ by
                    have heq := sym2Rank_injOn_offDiag N hmem_uz hmem_uv
                      (h.trans (pairRank_eq_ord hu).symm)
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hvz_f h2.symm
                    · exact huv_f h1
                  have hpvz_ne_prk : pvz ≠ pairRankOrd u v := fun h ↦ by
                    have heq := sym2Rank_injOn_offDiag N hmem_vz hmem_uv
                      (h.trans (pairRank_eq_ord hu).symm)
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact huv_f h1.symm
                    · exact huz_f h2.symm
                  have hpuz_ne_pvz : puz ≠ pvz := fun h ↦ by
                    have heq := sym2Rank_injOn_offDiag N hmem_uz hmem_vz h
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact huv_f h1
                    · exact huz_f h1
                  let uSlot₁ : ℕ → ℕ := fun i ↦
                    uSlot i + (if i = puz then 1 else 0) + (if i = pvz then 1 else 0)
                  let ZW₁ : Finset (Fin N) → ℕ := fun T ↦
                    ZW T + (if T = legTriSet uf vf zf then 1 else 0)
                  have hpack₁ :
                      uAdd + (1 <<< (16 * puz)) + (1 <<< (16 * pvz)) =
                        packSlots 16 (choose2Fast N) uSlot₁ := by
                    have h1 : packSlots 16 (choose2Fast N) uSlot₁ =
                        packSlots 16 (choose2Fast N) uSlot +
                        packSlots 16 (choose2Fast N) (fun i ↦ if i = puz then 1 else 0) +
                        packSlots 16 (choose2Fast N) (fun i ↦ if i = pvz then 1 else 0) := by
                      dsimp [uSlot₁]
                      rw [← packSlots_add, ← packSlots_add]
                    rw [h1, ← hpack, packSlots_single hpuz_lt, packSlots_single hpvz_lt]
                  have hle₁ : ∀ i < choose2Fast N, uSlot₁ i ≤ cnt + 1 := by
                    intro i hi
                    have h0 := hle i hi
                    dsimp [uSlot₁]
                    by_cases h1 : i = puz
                    · subst h1; simp [hpuz_ne_pvz]; omega
                    · simp [h1]; split_ifs <;> omega
                  have hsum₁ : (∑ T, ZW₁ T) = cnt + 1 := by
                    dsimp [ZW₁]; rw [Finset.sum_add_distrib, hsum]; simp
                  have hsupp₁ : ∀ T, ZW₁ T ≠ 0 → ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧
                      T = legTriSet uf vf w ∧ sRow.testBit w.1 = true := by
                    intro T hne
                    by_cases hT : T = legTriSet uf vf zf
                    · subst hT; exact ⟨zf, hzu, hzv, rfl, hsrow_z⟩
                    · simp only [ZW₁, hT, ↓reduceIte, Nat.add_zero] at hne
                      exact hsupp T hne
                  have hprk₁ : loadSlot ZW₁ (pairRankOrd u v) = cnt + 1 := by
                    dsimp [ZW₁]
                    rw [loadSlot_add, hprk, loadSlot_single_legTriSet huv_f huz_f hvz_f 1]
                    dsimp [uf, vf, zf]
                    rw [pairRank_eq_ord hu]
                    have hpuz_ne' : pairRankOrd u v ≠ pairRank u z := Ne.symm hpuz_ne_prk
                    have hpvz_ne' : pairRankOrd u v ≠ pairRank v z := Ne.symm hpvz_ne_prk
                    simp [hpuz_ne', hpvz_ne']
                  have hother₁ : ∀ i < choose2Fast N, i ≠ pairRankOrd u v →
                      loadSlot ZW₁ i = uSlot₁ i := by
                    intro i hi hne_p
                    dsimp [ZW₁, uSlot₁]
                    rw [loadSlot_add, hother i hi hne_p,
                      loadSlot_single_legTriSet huv_f huz_f hvz_f 1]
                    dsimp [uf, vf, zf, puz, pvz]
                    rw [pairRank_eq_ord hu]
                    simp [hne_p, Nat.add_assoc]
                  have hsrc₁ : ∀ i < choose2Fast N, i ≠ pairRankOrd u v → uSlot₁ i ≠ 0 →
                      ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧ sRow.testBit w.1 = true ∧
                        (i = pairRank u w.1 ∨ i = pairRank v w.1) := by
                    intro i hi hne_p hnz
                    dsimp [uSlot₁] at hnz
                    by_cases h1 : i = puz
                    · exact ⟨zf, hzu, hzv, hsrow_z, Or.inl h1⟩
                    · by_cases h2 : i = pvz
                      · exact ⟨zf, hzu, hzv, hsrow_z, Or.inr h2⟩
                      · simp only [h1, h2, ↓reduceIte, Nat.add_zero] at hnz
                        exact hsrc i hi hne_p hnz
                  exact ih (z + 1) (zm >>> 1)
                    (uAdd + (1 <<< (16 * puz)) + (1 <<< (16 * pvz))) (cnt + 1)
                    uAddOut cntOut uSlot₁ ZW₁
                    (by omega) hpack₁ hle₁ hsum₁ hsupp₁ hprk₁ hother₁ hsrc₁ hok

private lemma loopGadgetLegsU_succ (N sRowBoth u v r seenZ lp sL st : ℕ) :
    loopGadgetLegsU N sRowBoth u v (r + 1) seenZ lp sL st =
      (forceNat (st &&& 65535) fun wLeg =>
       forceNat ((st >>> 16) &&& 0x3ffff) fun zMask =>
       @Bool.casesOn (fun _ => Option (Nat × Nat × Nat))
         (natBlt 0 wLeg && natBlt 0 zMask && Nat.beq (seenZ &&& zMask) 0)
         none
         (@Option.casesOn (Nat × Nat) (fun _ => Option (Nat × Nat × Nat))
           (loopLegZU sRowBoth u v N 0 zMask 0 0)
           none
           (fun p =>
             @Prod.casesOn Nat Nat (fun _ => Option (Nat × Nat × Nat)) p fun uAdd cnt =>
             forceNat (st >>> 34) fun st' =>
             forceNat (seenZ ||| zMask) fun seenZ' =>
             forceNat (lp + wLeg * uAdd) fun lp' =>
             forceNat (sL + wLeg * cnt) fun sL' =>
             loopGadgetLegsU N sRowBoth u v r seenZ' lp' sL' st'))) := rfl

private lemma loopGadgetLegsU_sound {N sRow u v : ℕ} (hu : u < v) (hv : v < N) :
    ∀ nL seenZ lp sL st lpOut sLOut stOut (slot0 : ℕ → ℕ) (ΔW0 : Finset (Fin N) → ℕ),
      lp = packSlots 16 (choose2Fast N) slot0 →
      (∑ T, ΔW0 T) = sL →
      (∀ T, ΔW0 T ≠ 0 → ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧
        T = legTriSet ⟨u, by omega⟩ ⟨v, hv⟩ w ∧ sRow.testBit w.1 = true) →
      loadSlot ΔW0 (pairRankOrd u v) = sL →
      (∀ i < choose2Fast N, i ≠ pairRankOrd u v → loadSlot ΔW0 i ≤ sL) →
      loopGadgetLegsU N sRow u v nL seenZ lp sL st = some (lpOut, sLOut, stOut) →
      sL ≤ sLOut ∧
      ∃ (slot' : ℕ → ℕ) (ΔW : Finset (Fin N) → ℕ),
        lpOut = packSlots 16 (choose2Fast N) slot' ∧
        (∑ T, ΔW T) = sLOut ∧
        (∀ T, ΔW T ≠ 0 → ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧
          T = legTriSet ⟨u, by omega⟩ ⟨v, hv⟩ w ∧ sRow.testBit w.1 = true) ∧
        loadSlot ΔW (pairRankOrd u v) = sLOut ∧
        (∀ i < choose2Fast N, slot0 i ≤ slot' i ∧ slot' i ≤ slot0 i + (sLOut - sL)) ∧
        (∀ i < choose2Fast N, i ≠ pairRankOrd u v →
          slot' i = slot0 i + (loadSlot ΔW i - loadSlot ΔW0 i) ∧
          loadSlot ΔW0 i ≤ loadSlot ΔW i ∧
          loadSlot ΔW i ≤ sLOut) ∧
        (∀ i < choose2Fast N, i ≠ pairRankOrd u v →
          loadSlot ΔW i ≠ loadSlot ΔW0 i →
          ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧ sRow.testBit w.1 = true ∧
            (i = pairRank u w.1 ∨ i = pairRank v w.1)) := by
  intro nL
  induction nL with
  | zero =>
      intro seenZ lp sL st lpOut sLOut stOut slot0 ΔW0 hlp hsum hsupp hprk hle hok
      change some (lp, sL, st) = some (lpOut, sLOut, stOut) at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact ⟨le_rfl, slot0, ΔW0, hlp, hsum, hsupp, hprk,
        fun _ _ ↦ ⟨le_rfl, by simp⟩,
        fun i hi hne ↦ ⟨by simp, le_rfl, hle i hi hne⟩,
        fun _ _ _ hne ↦ (hne rfl).elim⟩
  | succ r ih =>
      intro seenZ lp sL st lpOut sLOut stOut slot0 ΔW0 hlp hsum hsupp hprk hle hok
      rw [loopGadgetLegsU_succ] at hok
      simp only [forceNat_eq] at hok
      set wLeg := st &&& 65535
      set zMask := (st >>> 16) &&& 0x3ffff
      cases hchk : (natBlt 0 wLeg && natBlt 0 zMask && Nat.beq (seenZ &&& zMask) 0) with
      | false => rw [hchk] at hok; cases hok
      | true =>
          rw [hchk] at hok
          dsimp only at hok
          cases hlegZ : loopLegZU sRow u v N 0 zMask 0 0 with
          | none => rw [hlegZ] at hok; cases hok
          | some p =>
              rcases p with ⟨uAdd, cnt⟩
              rw [hlegZ] at hok
              dsimp only at hok
              obtain ⟨uSlot, ZW, huPack, huLe, hZSum, hZSupp, hZPrk, hZOther, hZSrc⟩ :=
                loopLegZU_sound hu hv N 0 zMask 0 0 uAdd cnt (fun _ ↦ 0) (fun _ ↦ 0)
                  (Nat.zero_add N) (by simp) (fun _ _ ↦ le_rfl) (by simp) (by simp)
                  (by simp [loadSlot_zero]) (fun _ _ _ ↦ by simp [loadSlot_zero])
                  (fun _ _ _ h ↦ (h rfl).elim) hlegZ
              let slot₁ : ℕ → ℕ := fun i ↦ slot0 i + wLeg * uSlot i
              let ΔW₁ : Finset (Fin N) → ℕ := fun T ↦ ΔW0 T + wLeg * ZW T
              have hlp₁ : lp + wLeg * uAdd = packSlots 16 (choose2Fast N) slot₁ := by
                rw [hlp, huPack, packSlots_const_mul, ← packSlots_add]
              have hsum₁ : (∑ T, ΔW₁ T) = sL + wLeg * cnt := by
                dsimp [ΔW₁]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hZSum]
              have hsupp₁ : ∀ T, ΔW₁ T ≠ 0 → ∃ w : Fin N, w.1 ≠ u ∧ w.1 ≠ v ∧
                  T = legTriSet ⟨u, by omega⟩ ⟨v, hv⟩ w ∧ sRow.testBit w.1 = true := by
                intro T hne
                dsimp [ΔW₁] at hne
                by_cases h0 : ΔW0 T ≠ 0
                · exact hsupp T h0
                · push Not at h0
                  rw [h0, Nat.zero_add] at hne
                  exact hZSupp T (right_ne_zero_of_mul hne)
              have hprk₁ : loadSlot ΔW₁ (pairRankOrd u v) = sL + wLeg * cnt := by
                dsimp [ΔW₁]
                rw [loadSlot_add, loadSlot_const_mul, hprk, hZPrk]
              have hΔ₁_eq : ∀ i < choose2Fast N, i ≠ pairRankOrd u v →
                  loadSlot ΔW₁ i = loadSlot ΔW0 i + wLeg * uSlot i := by
                intro i hi hne_p
                dsimp [ΔW₁]
                rw [loadSlot_add, loadSlot_const_mul, hZOther i hi hne_p]
              have hle₁ : ∀ i < choose2Fast N, i ≠ pairRankOrd u v →
                  loadSlot ΔW₁ i ≤ sL + wLeg * cnt := by
                intro i hi hne_p
                rw [hΔ₁_eq i hi hne_p]
                exact Nat.add_le_add (hle i hi hne_p) (Nat.mul_le_mul_left wLeg (huLe i hi))
              obtain ⟨hsL_le, slot', ΔW, hlp', hsum', hsupp', hprk', hslot_bd, hother', hsrc'⟩ :=
                ih (seenZ ||| zMask) (lp + wLeg * uAdd) (sL + wLeg * cnt) (st >>> 34)
                  lpOut sLOut stOut slot₁ ΔW₁ hlp₁ hsum₁ hsupp₁ hprk₁ hle₁ hok
              refine ⟨by omega, slot', ΔW, hlp', hsum', hsupp', hprk',
                fun i hi ↦ ?_, fun i hi hne_p ↦ ?_, fun i hi hne_p hdiff ↦ ?_⟩
              · have hbd := hslot_bd i hi
                have hu_bd : wLeg * uSlot i ≤ wLeg * cnt := Nat.mul_le_mul_left wLeg (huLe i hi)
                dsimp [slot₁] at hbd
                omega
              · obtain ⟨heq', hmono', hub'⟩ := hother' i hi hne_p
                have h1 := hΔ₁_eq i hi hne_p
                dsimp [slot₁] at heq'
                exact ⟨by omega, by omega, hub'⟩
              · by_cases hmid : loadSlot ΔW i ≠ loadSlot ΔW₁ i
                · exact hsrc' i hi hne_p hmid
                · push Not at hmid
                  rw [hmid, hΔ₁_eq i hi hne_p] at hdiff
                  have hunz : uSlot i ≠ 0 := by
                    intro h0; rw [h0, Nat.mul_zero, Nat.add_zero] at hdiff; exact hdiff rfl
                  exact hZSrc i hi hne_p hunz

private lemma bothRow_testBit_iff {N mask mat u v z : ℕ}
    (hN : N ≤ 18) (hmat : SymMatSound N mask mat)
    (huN : u < N) (hvN : v < N) (hzN : z < N)
    (hzu : z ≠ u) (hzv : z ≠ v) :
    ((((mat >>> (18 * u)) &&& (mat >>> (18 * v))) &&& 0x3ffff).testBit z = true) ↔
      mask.testBit (pairRank u z) = true ∧ mask.testBit (pairRank v z) = true := by
  have hu18 : u < 18 := lt_of_lt_of_le huN hN
  have hv18 : v < 18 := lt_of_lt_of_le hvN hN
  have hz18 : z < 18 := lt_of_lt_of_le hzN hN
  have h18m : (0x3ffff : ℕ) = 2 ^ 18 - 1 := rfl
  rw [h18m, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
    decide_eq_true hz18, Bool.true_and, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Bool.and_eq_true,
    hmat.2 u z hu18 hz18, hmat.2 v z hv18 hz18]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2.2.2, h2.2.2.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨Ne.symm hzu, huN, hzN, h1⟩, ⟨Ne.symm hzv, hvN, hzN, h2⟩⟩⟩

private lemma loopWildGadgetsU_succ
    (N maxPairRk denom rMask bMask matR matB r seenW lR lB tw st : ℕ) :
    loopWildGadgetsU N maxPairRk denom rMask bMask matR matB (r + 1) seenW lR lB tw st =
      (forceNat (st &&& 255) fun prk =>
       forceNat ((st >>> 8) &&& 65535) fun wk =>
       forceNat ((st >>> 24) &&& 63) fun nRL =>
       forceNat ((st >>> 30) &&& 63) fun nBL =>
       @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat))
         (natBlt prk maxPairRk && natBlt 0 wk && Nat.ble wk denom)
         none
         (@Option.casesOn Nat (fun _ => Option (Nat × Nat × Nat × Nat)) (trieGet pairTrie18 prk)
           none
           (fun pPack =>
             forceNat (pair18Bit pPack) fun pBit =>
             @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat))
               (Nat.beq (((rMask ||| bMask) ||| seenW) &&& pBit) 0)
               none
               (forceNat (seenW ||| pBit) fun seenW' =>
                forceNat (pair18U pPack) fun u =>
                forceNat (pair18V pPack) fun v =>
                forceNat (((matR >>> (18 * u)) &&& (matR >>> (18 * v))) &&& 0x3ffff) fun rBoth =>
                forceNat (((matB >>> (18 * u)) &&& (matB >>> (18 * v))) &&& 0x3ffff) fun bBoth =>
                forceNat (st >>> 36) fun st1 =>
                @Option.casesOn (Nat × Nat × Nat) (fun _ => Option (Nat × Nat × Nat × Nat))
                  (loopGadgetLegsU N rBoth u v nRL 0 lR 0 st1)
                  none
                  (fun pr =>
                    @Prod.casesOn Nat (Nat × Nat) (fun _ => Option (Nat × Nat × Nat × Nat)) pr fun lR' pr2 =>
                    @Prod.casesOn Nat Nat (fun _ => Option (Nat × Nat × Nat × Nat)) pr2 fun sumR st2 =>
                    @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat)) (Nat.beq sumR wk)
                      none
                      (@Option.casesOn (Nat × Nat × Nat) (fun _ => Option (Nat × Nat × Nat × Nat))
                        (loopGadgetLegsU N bBoth u v nBL 0 lB 0 st2)
                        none
                        (fun pb =>
                          @Prod.casesOn Nat (Nat × Nat) (fun _ => Option (Nat × Nat × Nat × Nat)) pb fun lB' pb2 =>
                          @Prod.casesOn Nat Nat (fun _ => Option (Nat × Nat × Nat × Nat)) pb2 fun sumB st3 =>
                          @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat)) (Nat.beq sumB wk)
                            none
                            (forceNat (tw + wk) fun tw' =>
                             @Bool.casesOn (fun _ => Option (Nat × Nat × Nat × Nat)) (natBlt tw' 32768)
                               none
                               (loopWildGadgetsU N maxPairRk denom rMask bMask matR matB r
                                 seenW' lR' lB' tw' st3))))))))) := rfl

/-- Invariant maintained across all `kW` wild-edge gadgets for a fixed completion
`G : SimpleGraph (Fin N)` respecting `(rMask, bMask)`. -/
theorem loopWildGadgetsU_sound {N denom rMask bMask matR matB : ℕ}
    {G : SimpleGraph (Fin N)}
    (hN : N ≤ 18)
    (hG : RespectsMasks rMask bMask G)
    (hmatR : SymMatSound N rMask matR)
    (hmatB : SymMatSound N bMask matB) :
    ∀ kW seenW lR lB tw st lROut lBOut twOut stOut
      (slotR slotB : ℕ → ℕ) (WR WB : Finset (Fin N) → ℕ),
      tw < 32768 →
      (∀ T, WR T ≠ 0 → G.IsNClique 3 T) →
      (∀ T, WB T ≠ 0 → Gᶜ.IsNClique 3 T) →
      tw = (∑ T, WR T) + (∑ T, WB T) →
      lR = packSlots 16 (choose2Fast N) slotR →
      lB = packSlots 16 (choose2Fast N) slotB →
      (∀ i < choose2Fast N, slotR i ≤ tw ∧ slotB i ≤ tw) →
      (∀ i < choose2Fast N,
        ((rMask ||| bMask).testBit i = true → loadSlot WR i ≤ slotR i ∧ loadSlot WB i ≤ slotB i) ∧
        ((rMask ||| bMask).testBit i = false → seenW.testBit i = false →
          loadSlot WR i = 0 ∧ loadSlot WB i = 0) ∧
        ((rMask ||| bMask).testBit i = false → seenW.testBit i = true →
          loadSlot WR i ≤ denom ∧ loadSlot WB i ≤ denom)) →
      loopWildGadgetsU N (choose2Fast N) denom rMask bMask matR matB kW seenW lR lB tw st =
        some (lROut, lBOut, twOut, stOut) →
      twOut < 32768 ∧
      ∃ (slotR' slotB' : ℕ → ℕ) (WR' WB' : Finset (Fin N) → ℕ),
        (∀ T, WR' T ≠ 0 → G.IsNClique 3 T) ∧
        (∀ T, WB' T ≠ 0 → Gᶜ.IsNClique 3 T) ∧
        twOut = (∑ T, WR' T) + (∑ T, WB' T) ∧
        lROut = packSlots 16 (choose2Fast N) slotR' ∧
        lBOut = packSlots 16 (choose2Fast N) slotB' ∧
        (∀ i < choose2Fast N, slotR' i ≤ twOut ∧ slotB' i ≤ twOut) ∧
        (∀ i < choose2Fast N,
          ((rMask ||| bMask).testBit i = true →
            loadSlot WR' i ≤ slotR' i ∧ loadSlot WB' i ≤ slotB' i) ∧
          ((rMask ||| bMask).testBit i = false →
            (loadSlot WR' i ≤ denom ∧ loadSlot WB' i ≤ denom))) := by
  intro kW
  induction kW with
  | zero =>
      intro seenW lR lB tw st lROut lBOut twOut stOut slotR slotB WR WB
        htw hclR hclB hsum hlR hlB hslot_tw hinv hok
      change some (lR, lB, tw, st) = some (lROut, lBOut, twOut, stOut) at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, _⟩
      refine ⟨htw, slotR, slotB, WR, WB, hclR, hclB, hsum, hlR, hlB, hslot_tw, fun i hi ↦ ?_⟩
      obtain ⟨hcol, hwild0, hwild1⟩ := hinv i hi
      refine ⟨hcol, fun hwf ↦ ?_⟩
      cases hsw : seenW.testBit i
      · obtain ⟨h0R, h0B⟩ := hwild0 hwf hsw
        omega
      · exact hwild1 hwf hsw
  | succ r ih =>
      intro seenW lR lB tw st lROut lBOut twOut stOut slotR slotB WR WB
        _ hclR hclB hsum hlR hlB hslot_tw hinv hok
      rw [loopWildGadgetsU_succ] at hok
      simp only [forceNat_eq] at hok
      set prk := st &&& 255
      set wk := (st >>> 8) &&& 65535
      set nRL := (st >>> 24) &&& 63
      set nBL := (st >>> 30) &&& 63
      cases hhdr : (natBlt prk (choose2Fast N) && natBlt 0 wk && Nat.ble wk denom) with
      | false => rw [hhdr] at hok; cases hok
      | true =>
          rw [hhdr] at hok
          dsimp only at hok
          simp only [Bool.and_eq_true] at hhdr
          have hprk_lt : prk < choose2Fast N := natBlt_eq_true_iff.mp hhdr.1.1
          have hwk_le : wk ≤ denom := natBle_eq_true_iff.mp hhdr.2
          obtain ⟨pPack, hget_p, _, huv, hvN, hrk_p, hbit_p, _⟩ :=
            pairTrie18_entry_spec hN hprk_lt
          rw [hget_p] at hok
          dsimp only at hok
          cases hwild : Nat.beq (((rMask ||| bMask) ||| seenW) &&& pair18Bit pPack) 0 with
          | false => rw [hwild] at hok; cases hok
          | true =>
              rw [hwild] at hok
              dsimp only at hok
              have hwild0 : (((rMask ||| bMask) ||| seenW) &&& (1 <<< prk)) = 0 := by
                rw [← hbit_p]; exact Nat.eq_of_beq_eq_true hwild
              have hprk_uncol : (rMask ||| bMask).testBit prk = false := by
                have htb := congrArg (fun x ↦ x.testBit prk) hwild0
                rw [Nat.zero_testBit, Nat.testBit_and, testBit_one_shiftLeft] at htb
                simp [Nat.testBit_or] at htb
                rw [Nat.testBit_or, htb.1.1, htb.1.2]; rfl
              have hprk_unseen : seenW.testBit prk = false := by
                have htb := congrArg (fun x ↦ x.testBit prk) hwild0
                rw [Nat.zero_testBit, Nat.testBit_and, testBit_one_shiftLeft] at htb
                simp [Nat.testBit_or] at htb
                exact htb.2
              set u := pair18U pPack
              set v := pair18V pPack
              set rBoth := ((matR >>> (18 * u)) &&& (matR >>> (18 * v))) &&& 0x3ffff
              set bBoth := ((matB >>> (18 * u)) &&& (matB >>> (18 * v))) &&& 0x3ffff
              cases hR : loopGadgetLegsU N rBoth u v nRL 0 lR 0 (st >>> 36) with
              | none => rw [hR] at hok; cases hok
              | some pr =>
                  rcases pr with ⟨lR1, sumR, st2⟩
                  rw [hR] at hok
                  dsimp only at hok
                  cases hsumR : Nat.beq sumR wk with
                  | false => rw [hsumR] at hok; cases hok
                  | true =>
                      rw [hsumR] at hok
                      dsimp only at hok
                      have hsumR_eq : sumR = wk := Nat.eq_of_beq_eq_true hsumR
                      cases hB : loopGadgetLegsU N bBoth u v nBL 0 lB 0 st2 with
                      | none => rw [hB] at hok; cases hok
                      | some pb =>
                          rcases pb with ⟨lB1, sumB, st3⟩
                          rw [hB] at hok
                          dsimp only at hok
                          cases hsumB : Nat.beq sumB wk with
                          | false => rw [hsumB] at hok; cases hok
                          | true =>
                              rw [hsumB] at hok
                              dsimp only at hok
                              have hsumB_eq : sumB = wk := Nat.eq_of_beq_eq_true hsumB
                              cases htw' : natBlt (tw + wk) 32768 with
                              | false => rw [htw'] at hok; cases hok
                              | true =>
                                  rw [htw'] at hok
                                  dsimp only at hok
                                  have htw_lt : tw + wk < 32768 := natBlt_eq_true_iff.mp htw'
                                  obtain ⟨_, slotR1, ΔWR, hlR1, hΔR_sum, hΔR_supp, hΔR_prk,
                                      hslotR_bd, hslotR_oth, hΔR_src⟩ :=
                                    loopGadgetLegsU_sound huv hvN nRL 0 lR 0 (st >>> 36)
                                      lR1 sumR st2 slotR (fun _ ↦ 0) hlR (by simp) (by simp)
                                      (by simp [loadSlot_zero])
                                      (fun _ _ _ ↦ by simp [loadSlot_zero]) hR
                                  obtain ⟨_, slotB1, ΔWB, hlB1, hΔB_sum, hΔB_supp, hΔB_prk,
                                      hslotB_bd, hslotB_oth, hΔB_src⟩ :=
                                    loopGadgetLegsU_sound huv hvN nBL 0 lB 0 st2
                                      lB1 sumB st3 slotB (fun _ ↦ 0) hlB (by simp) (by simp)
                                      (by simp [loadSlot_zero])
                                      (fun _ _ _ ↦ by simp [loadSlot_zero]) hB
                                  rw [hsumR_eq] at hΔR_sum hΔR_prk hslotR_bd hslotR_oth
                                  rw [hsumB_eq] at hΔB_sum hΔB_prk hslotB_bd hslotB_oth
                                  rw [hrk_p] at hΔR_prk hslotR_oth hΔR_src hΔB_prk hslotB_oth hΔB_src
                                  have hslot1_tw : ∀ i < choose2Fast N,
                                      slotR1 i ≤ tw + wk ∧ slotB1 i ≤ tw + wk := by
                                    intro i hi
                                    have h0 := hslot_tw i hi
                                    have h1 := (hslotR_bd i hi).2
                                    have h2 := (hslotB_bd i hi).2
                                    omega
                                  have hprk0 := (hinv prk hprk_lt).2.1 hprk_uncol hprk_unseen
                                  -- Outside `rMask`, `loadSlot ΔWR i = 0` for `i ≠ prk`
                                  have hΔR_col : ∀ i < choose2Fast N, i ≠ prk →
                                      loadSlot ΔWR i ≠ 0 → rMask.testBit i = true := by
                                    intro i hi hne hnz
                                    obtain ⟨w, hwu, hwv, hrb, hpair⟩ := hΔR_src i hi hne
                                      (by simpa [loadSlot_zero] using hnz)
                                    have hboth := (bothRow_testBit_iff hN hmatR
                                      (lt_trans huv hvN) hvN w.2 hwu hwv).mp hrb
                                    rcases hpair with rfl | rfl
                                    · exact hboth.1
                                    · exact hboth.2
                                  have hΔB_col : ∀ i < choose2Fast N, i ≠ prk →
                                      loadSlot ΔWB i ≠ 0 → bMask.testBit i = true := by
                                    intro i hi hne hnz
                                    obtain ⟨w, hwu, hwv, hbb, hpair⟩ := hΔB_src i hi hne
                                      (by simpa [loadSlot_zero] using hnz)
                                    have hboth := (bothRow_testBit_iff hN hmatB
                                      (lt_trans huv hvN) hvN w.2 hwu hwv).mp hbb
                                    rcases hpair with rfl | rfl
                                    · exact hboth.1
                                    · exact hboth.2
                                  let uf : Fin N := ⟨u, by omega⟩
                                  let vf : Fin N := ⟨v, hvN⟩
                                  have huv_ne : uf ≠ vf := Fin.ne_of_val_ne (by dsimp [uf, vf]; omega)
                                  by_cases hadj : G.Adj uf vf
                                  · -- Wild edge `{uf, vf}` is RED in `G`: add `ΔWR` to `WR`, keep `WB`!
                                    let WR1 : Finset (Fin N) → ℕ := fun T ↦ WR T + ΔWR T
                                    have hclR1 : ∀ T, WR1 T ≠ 0 → G.IsNClique 3 T := by
                                      intro T hne
                                      dsimp [WR1] at hne
                                      by_cases h0 : WR T ≠ 0
                                      · exact hclR T h0
                                      · push Not at h0
                                        rw [h0, Nat.zero_add] at hne
                                        obtain ⟨w, hwu, hwv, rfl, hrb⟩ := hΔR_supp T hne
                                        have hboth := (bothRow_testBit_iff hN hmatR
                                          (lt_trans huv hvN) hvN w.2 hwu hwv).mp hrb
                                        have huz : G.Adj uf w :=
                                          hG.adj_of_rMask (Fin.ne_of_val_ne (Ne.symm hwu)) hboth.1
                                        have hvz : G.Adj vf w :=
                                          hG.adj_of_rMask (Fin.ne_of_val_ne (Ne.symm hwv)) hboth.2
                                        exact SimpleGraph.is3Clique_iff.mpr
                                          ⟨uf, vf, w, hadj, huz, hvz, rfl⟩
                                    have hsum1 : tw + wk = (∑ T, WR1 T) + (∑ T, WB T) := by
                                      dsimp [WR1]
                                      rw [Finset.sum_add_distrib, hΔR_sum, hsum]
                                      omega
                                    have hinv1 : ∀ i < choose2Fast N,
                                        ((rMask ||| bMask).testBit i = true →
                                          loadSlot WR1 i ≤ slotR1 i ∧ loadSlot WB i ≤ slotB1 i) ∧
                                        ((rMask ||| bMask).testBit i = false →
                                          (seenW ||| pair18Bit pPack).testBit i = false →
                                          loadSlot WR1 i = 0 ∧ loadSlot WB i = 0) ∧
                                        ((rMask ||| bMask).testBit i = false →
                                          (seenW ||| pair18Bit pPack).testBit i = true →
                                          loadSlot WR1 i ≤ denom ∧ loadSlot WB i ≤ denom) := by
                                      intro i hi
                                      obtain ⟨hcol, hw0, hw1⟩ := hinv i hi
                                      dsimp [WR1]
                                      rw [loadSlot_add, hbit_p]
                                      refine ⟨fun hci ↦ ?_, fun hwi hsi ↦ ?_, fun hwi hsi ↦ ?_⟩
                                      · have hine : i ≠ prk := fun h ↦ by
                                          subst h; rw [hprk_uncol] at hci; cases hci
                                        have hoth := (hslotR_oth i hi hine).1
                                        simp only [loadSlot_zero, Nat.sub_zero] at hoth
                                        have hc0 := hcol hci
                                        have hb_mono := (hslotB_bd i hi).1
                                        omega
                                      · rw [Nat.testBit_or, testBit_one_shiftLeft,
                                          Bool.or_eq_false_iff, decide_eq_false_iff_not] at hsi
                                        have h0 := hw0 hwi hsi.1
                                        have hΔ0 : loadSlot ΔWR i = 0 := by
                                          by_contra hnz
                                          have hrm := hΔR_col i hi (Ne.symm hsi.2) hnz
                                          rw [Nat.testBit_or, hrm, Bool.true_or] at hwi
                                          cases hwi
                                        omega
                                      · by_cases hip : i = prk
                                        · subst hip
                                          rw [hprk0.1, hprk0.2, hΔR_prk, Nat.zero_add]
                                          exact ⟨hwk_le, Nat.zero_le _⟩
                                        · rw [Nat.testBit_or, testBit_one_shiftLeft] at hsi
                                          simp only [Ne.symm hip, decide_false, Bool.or_false] at hsi
                                          have h1 := hw1 hwi hsi
                                          have hΔ0 : loadSlot ΔWR i = 0 := by
                                            by_contra hnz
                                            have hrm := hΔR_col i hi hip hnz
                                            rw [Nat.testBit_or, hrm, Bool.true_or] at hwi
                                            cases hwi
                                          omega
                                    exact ih (seenW ||| pair18Bit pPack) lR1 lB1 (tw + wk) st3
                                      lROut lBOut twOut stOut slotR1 slotB1 WR1 WB
                                      htw_lt hclR1 hclB hsum1 hlR1 hlB1 hslot1_tw hinv1 hok
                                  · -- Wild edge `{uf, vf}` is BLUE in `Gᶜ`: keep `WR`, add `ΔWB` to `WB`!
                                    have hcadj : Gᶜ.Adj uf vf :=
                                      (compl_adj G uf vf).mpr ⟨huv_ne, hadj⟩
                                    let WB1 : Finset (Fin N) → ℕ := fun T ↦ WB T + ΔWB T
                                    have hclB1 : ∀ T, WB1 T ≠ 0 → Gᶜ.IsNClique 3 T := by
                                      intro T hne
                                      dsimp [WB1] at hne
                                      by_cases h0 : WB T ≠ 0
                                      · exact hclB T h0
                                      · push Not at h0
                                        rw [h0, Nat.zero_add] at hne
                                        obtain ⟨w, hwu, hwv, rfl, hbb⟩ := hΔB_supp T hne
                                        have hboth := (bothRow_testBit_iff hN hmatB
                                          (lt_trans huv hvN) hvN w.2 hwu hwv).mp hbb
                                        have huz : Gᶜ.Adj uf w :=
                                          hG.compl_adj_of_bMask (Fin.ne_of_val_ne (Ne.symm hwu))
                                            hboth.1
                                        have hvz : Gᶜ.Adj vf w :=
                                          hG.compl_adj_of_bMask (Fin.ne_of_val_ne (Ne.symm hwv))
                                            hboth.2
                                        exact SimpleGraph.is3Clique_iff.mpr
                                          ⟨uf, vf, w, hcadj, huz, hvz, rfl⟩
                                    have hsum1 : tw + wk = (∑ T, WR T) + (∑ T, WB1 T) := by
                                      dsimp [WB1]
                                      rw [Finset.sum_add_distrib, hΔB_sum, hsum]
                                      omega
                                    have hinv1 : ∀ i < choose2Fast N,
                                        ((rMask ||| bMask).testBit i = true →
                                          loadSlot WR i ≤ slotR1 i ∧ loadSlot WB1 i ≤ slotB1 i) ∧
                                        ((rMask ||| bMask).testBit i = false →
                                          (seenW ||| pair18Bit pPack).testBit i = false →
                                          loadSlot WR i = 0 ∧ loadSlot WB1 i = 0) ∧
                                        ((rMask ||| bMask).testBit i = false →
                                          (seenW ||| pair18Bit pPack).testBit i = true →
                                          loadSlot WR i ≤ denom ∧ loadSlot WB1 i ≤ denom) := by
                                      intro i hi
                                      obtain ⟨hcol, hw0, hw1⟩ := hinv i hi
                                      dsimp [WB1]
                                      rw [loadSlot_add, hbit_p]
                                      refine ⟨fun hci ↦ ?_, fun hwi hsi ↦ ?_, fun hwi hsi ↦ ?_⟩
                                      · have hine : i ≠ prk := fun h ↦ by
                                          subst h; rw [hprk_uncol] at hci; cases hci
                                        have hoth := (hslotB_oth i hi hine).1
                                        simp only [loadSlot_zero, Nat.sub_zero] at hoth
                                        have hc0 := hcol hci
                                        have hr_mono := (hslotR_bd i hi).1
                                        omega
                                      · rw [Nat.testBit_or, testBit_one_shiftLeft,
                                          Bool.or_eq_false_iff, decide_eq_false_iff_not] at hsi
                                        have h0 := hw0 hwi hsi.1
                                        have hΔ0 : loadSlot ΔWB i = 0 := by
                                          by_contra hnz
                                          have hbm := hΔB_col i hi (Ne.symm hsi.2) hnz
                                          rw [Nat.testBit_or, hbm, Bool.or_true] at hwi
                                          cases hwi
                                        omega
                                      · by_cases hip : i = prk
                                        · subst hip
                                          rw [hprk0.1, hprk0.2, hΔB_prk, Nat.zero_add]
                                          exact ⟨Nat.zero_le _, hwk_le⟩
                                        · rw [Nat.testBit_or, testBit_one_shiftLeft] at hsi
                                          simp only [Ne.symm hip, decide_false, Bool.or_false] at hsi
                                          have h1 := hw1 hwi hsi
                                          have hΔ0 : loadSlot ΔWB i = 0 := by
                                            by_contra hnz
                                            have hbm := hΔB_col i hi hip hnz
                                            rw [Nat.testBit_or, hbm, Bool.or_true] at hwi
                                            cases hwi
                                          omega
                                    exact ih (seenW ||| pair18Bit pPack) lR1 lB1 (tw + wk) st3
                                      lROut lBOut twOut stOut slotR1 slotB1 WR WB1
                                      htw_lt hclR hclB1 hsum1 hlR1 hlB1 hslot1_tw hinv1 hok

/-- Helper converting integer red+blue triangle weights `(WR, WB)` with loads `≤ denom` and
`n * (n + 1) * denom < 12 * totAll` into `(n : ℝ) * ((n : ℝ) + 1) / 4 < fpack G`. -/
private lemma fpack_gt_of_integer_packing {n N denom totAll : ℕ}
    {G : SimpleGraph (Fin N)}
    (hden : 0 < denom)
    (WR WB : Finset (Fin N) → ℕ)
    (hclR : ∀ T, WR T ≠ 0 → G.IsNClique 3 T)
    (hclB : ∀ T, WB T ≠ 0 → Gᶜ.IsNClique 3 T)
    (htot : totAll = (∑ T, WR T) + (∑ T, WB T))
    (hloadR : ∀ i < choose2Fast N, loadSlot WR i ≤ denom)
    (hloadB : ∀ i < choose2Fast N, loadSlot WB i ≤ denom)
    (hgt : n * (n + 1) * denom < 12 * totAll) :
    (n : ℝ) * ((n : ℝ) + 1) / 4 < fpack G := by
  let dNN : ℝ≥0 := (denom : ℝ≥0)
  have hdNN_pos : (0 : ℝ≥0) < dNN := Nat.cast_pos.mpr hden
  have hdR_pos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hden
  have hmk_pack : ∀ (H : SimpleGraph (Fin N)) (W : Finset (Fin N) → ℕ),
      (∀ T, W T ≠ 0 → H.IsNClique 3 T) →
      (∀ i < choose2Fast N, loadSlot W i ≤ denom) →
      ((∑ T, W T : ℕ) : ℝ) / (denom : ℝ) ≤ nuStar H := by
    intro H W hcl hld
    let w : Finset (Fin N) → ℝ≥0 := fun T ↦ (W T : ℝ≥0) / dNN
    have hpack : IsFractionalTrianglePacking H w := by
      refine ⟨fun T hw0 ↦ hcl T (fun h0 ↦ hw0 (by simp [w, h0])), fun e ↦ ?_⟩
      have hsum_eq : edgeLoad w e = (intSym2Load W e : ℝ≥0) / dNN := by
        unfold edgeLoad intSym2Load
        simp only [w, ← Finset.sum_div, Nat.cast_sum]
      rw [hsum_eq, div_le_iff₀ hdNN_pos, one_mul]
      by_cases hdiag : e.IsDiag
      · have h0 : intSym2Load W e = 0 := by
          unfold intSym2Load
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          have hmem := (Finset.mem_filter.mp hT).2
          induction e using Sym2.ind with
          | _ x y =>
            rw [Sym2.mk_isDiag_iff] at hdiag
            subst hdiag
            simp [mem_triangleEdges_iff] at hmem
        simp [h0]
      · have he_off : e ∈ offDiagSym2 (Fin N) := mem_offDiagSym2_iff.mpr hdiag
        have hint_le : intSym2Load W e ≤ denom := by
          rw [← loadSlot_eq_intSym2Load W he_off]
          exact hld (sym2Rank e) (sym2Rank_lt he_off)
        exact Nat.cast_le.mpr hint_le
    have hfw : fractionalWeight w = ((∑ T, W T : ℕ) : ℝ) / (denom : ℝ) := by
      unfold fractionalWeight
      simp only [w, dNN, NNReal.coe_div, NNReal.coe_natCast, ← Finset.sum_div, ← Nat.cast_sum]
    rw [← hfw]
    exact hpack.fractionalWeight_le_nuStar
  have hnuR := hmk_pack G WR hclR hloadR
  have hnuB := hmk_pack Gᶜ WB hclB hloadB
  have htotR : (totAll : ℝ) = ((∑ T, WR T : ℕ) : ℝ) + ((∑ T, WB T : ℕ) : ℝ) := by
    exact_mod_cast htot
  have hgtR : (n : ℝ) * ((n : ℝ) + 1) * (denom : ℝ) < 12 * (totAll : ℝ) := by
    exact_mod_cast hgt
  have hdiv_lt : (n : ℝ) * ((n : ℝ) + 1) / 4 < 3 * ((totAll : ℝ) / (denom : ℝ)) := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hmul : ((n : ℝ) * ((n : ℝ) + 1)) * (denom : ℝ) <
        (3 * ((totAll : ℝ) / (denom : ℝ)) * 4) * (denom : ℝ) := by
      calc
        ((n : ℝ) * ((n : ℝ) + 1)) * (denom : ℝ) < 12 * (totAll : ℝ) := hgtR
        _ = (3 * ((totAll : ℝ) / (denom : ℝ)) * 4) * (denom : ℝ) := by
              field_simp [hdR_pos.ne']; ring
    exact lt_of_mul_lt_mul_right hmul hdR_pos.le
  unfold fpack
  have hadd_div : (totAll : ℝ) / (denom : ℝ) =
      ((∑ T, WR T : ℕ) : ℝ) / (denom : ℝ) + ((∑ T, WB T : ℕ) : ℝ) / (denom : ℝ) := by
    rw [htotR, add_div]
  linarith

/-- Soundness of `tag = 1` standalone LP refutation: no graph `G` respecting `(rMask, bMask)` can
satisfy `fpack G ≤ n * (n + 1) / 4`. -/
theorem tag1_lp_refutes {n N denom rMask bMask matR matB nRGrp nBGrp kW st0
    lR1 tot1 st1 lB1 tot2 st2 lR2 lB2 totAll stEnd : ℕ}
    {G : SimpleGraph (Fin N)}
    (hN : N ≤ 18)
    (hden : 0 < denom)
    (hG : RespectsMasks rMask bMask G)
    (hmatR : SymMatSound N rMask matR)
    (hmatB : SymMatSound N bMask matB)
    (hR : loopTriGroupsU denom (choose3Fast N) rMask nRGrp 0 0 st0 = some (lR1, tot1, st1))
    (hB : loopTriGroupsU denom (choose3Fast N) bMask nBGrp 0 tot1 st1 = some (lB1, tot2, st2))
    (hW : loopWildGadgetsU N (choose2Fast N) denom rMask bMask matR matB kW 0 lR1 lB1 tot2 st2 =
      some (lR2, lB2, totAll, stEnd))
    (hgt : n * (n + 1) * denom < 12 * totAll)
    (hswR : checkLoadsSWAR (16 * choose2Fast N) (hi16Spec (choose2Fast N))
      (ones16Spec (choose2Fast N)) denom lR2 = true)
    (hswB : checkLoadsSWAR (16 * choose2Fast N) (hi16Spec (choose2Fast N))
      (ones16Spec (choose2Fast N)) denom lB2 = true) :
    ¬ (fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4) := by
  obtain ⟨_, WR0, hclR0, hlR1, htot1⟩ :=
    loopTriGroupsU_sound (W := fun _ ↦ 0) (otherTW := 0) hN
      (by simp) (by simp [loadSlot_zero]) (by simp) hR
  rw [Nat.add_zero] at htot1
  obtain ⟨htot2_lt, WB0, hclB0, hlB1, htot2⟩ :=
    loopTriGroupsU_sound (W := fun _ ↦ 0) (otherTW := ∑ T, WR0 T) hN
      (by simp) (by simp [loadSlot_zero]) (by simp [htot1]) hB
  rw [Nat.add_comm] at htot2
  obtain ⟨htotAll_lt, slotR, slotB, WR, WB, hclR, hclB, htotAll, hlR2, hlB2, hslot_lt, hinv⟩ :=
    loopWildGadgetsU_sound hN hG hmatR hmatB kW 0 lR1 lB1 tot2 st2 lR2 lB2 totAll stEnd
      (loadSlot WR0) (loadSlot WB0) WR0 WB0 htot2_lt
      (fun T h ↦ (hclR0 T h).isNClique_red hG)
      (fun T h ↦ (hclB0 T h).isNClique_blue hG)
      htot2 hlR1 hlB1
      (fun i _ ↦ ⟨(loadSlot_le_sum WR0 i).trans (by omega),
                  (loadSlot_le_sum WB0 i).trans (by omega)⟩)
      (fun i _ ↦ ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩,
        fun hwf _ ↦ by
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at hwf
          exact ⟨loadSlot_eq_zero_of_mask_false hclR0 hwf.1,
                 loadSlot_eq_zero_of_mask_false hclB0 hwf.2⟩,
        fun _ hs ↦ by simp at hs⟩)
      hW
  have hslotR_le : ∀ i < choose2Fast N, slotR i ≤ denom :=
    checkLoadsSWAR_sound (fun i hi ↦ lt_of_le_of_lt (hslot_lt i hi).1 htotAll_lt) (hlR2 ▸ hswR)
  have hslotB_le : ∀ i < choose2Fast N, slotB i ≤ denom :=
    checkLoadsSWAR_sound (fun i hi ↦ lt_of_le_of_lt (hslot_lt i hi).2 htotAll_lt) (hlB2 ▸ hswB)
  have hloadR : ∀ i < choose2Fast N, loadSlot WR i ≤ denom := by
    intro i hi
    cases htb : (rMask ||| bMask).testBit i
    · exact ((hinv i hi).2 htb).1
    · exact ((hinv i hi).1 htb).1.trans (hslotR_le i hi)
  have hloadB : ∀ i < choose2Fast N, loadSlot WB i ≤ denom := by
    intro i hi
    cases htb : (rMask ||| bMask).testBit i
    · exact ((hinv i hi).2 htb).2
    · exact ((hinv i hi).1 htb).2.trans (hslotB_le i hi)
  exact not_le_of_gt
    (fpack_gt_of_integer_packing hden WR WB hclR hclB htotAll hloadR hloadB hgt)

/-- Soundness of `tag = 8` delta-inherited LP refutation from an ancestor `BaseLPValid` state. -/
theorem tag8_delta_lp_refutes {n N baseD bLR bLB bTW mult nDrops nRGrp nBGrp kW st0
    lR1 lB1 tot1 st1 lR2 tot2 st2 lB2 tot3 st3 lR3 lB3 totAll stEnd rMask bMask matR matB : ℕ}
    {bTris : List ℕ} {G : SimpleGraph (Fin N)}
    (hN : N ≤ 18)
    (hbase : BaseLPValid N rMask bMask (baseD, bLR, bLB, bTW, bTris))
    (hmult : 0 < mult)
    (_hinitTot : mult * bTW < 32768)
    (hG : RespectsMasks rMask bMask G)
    (hmatR : SymMatSound N rMask matR)
    (hmatB : SymMatSound N bMask matB)
    (hD : loopDropsU mult nDrops bTris (mult * bLR) (mult * bLB) (mult * bTW) st0 =
      some (lR1, lB1, tot1, st1))
    (hR : loopTriGroupsU (mult * baseD) (choose3Fast N) rMask nRGrp lR1 tot1 st1 =
      some (lR2, tot2, st2))
    (hB : loopTriGroupsU (mult * baseD) (choose3Fast N) bMask nBGrp lB1 tot2 st2 =
      some (lB2, tot3, st3))
    (hW : loopWildGadgetsU N (choose2Fast N) (mult * baseD) rMask bMask matR matB kW
      0 lR2 lB2 tot3 st3 = some (lR3, lB3, totAll, stEnd))
    (hgt : n * (n + 1) * (mult * baseD) < 12 * totAll)
    (hswR : checkLoadsSWAR (16 * choose2Fast N) (hi16Spec (choose2Fast N))
      (ones16Spec (choose2Fast N)) (mult * baseD) lR3 = true)
    (hswB : checkLoadsSWAR (16 * choose2Fast N) (hi16Spec (choose2Fast N))
      (ones16Spec (choose2Fast N)) (mult * baseD) lB3 = true) :
    ¬ (fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4) := by
  rcases hbase with ⟨hd_pos, _, WR_b, WB_b, hent_b, hclR_b, hclB_b, hLR_b, hLB_b, hTW_b⟩
  have hden_pos : 0 < mult * baseD := Nat.mul_pos hmult hd_pos
  let WR_init : Finset (Fin N) → ℕ := fun T ↦ mult * WR_b T
  let WB_init : Finset (Fin N) → ℕ := fun T ↦ mult * WB_b T
  have hLR_init : mult * bLR = packSlots 16 (choose2Fast N) (loadSlot WR_init) := by
    rw [hLR_b, packSlots_const_mul]
    exact packSlots_congr fun i _ ↦ (loadSlot_const_mul mult WR_b i).symm
  have hLB_init : mult * bLB = packSlots 16 (choose2Fast N) (loadSlot WB_init) := by
    rw [hLB_b, packSlots_const_mul]
    exact packSlots_congr fun i _ ↦ (loadSlot_const_mul mult WB_b i).symm
  have hTW_init : mult * bTW = (∑ T, WR_init T) + (∑ T, WB_init T) := by
    dsimp [WR_init, WB_init]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Nat.mul_add, ← hTW_b]
  obtain ⟨WR1, WB1, hclR1, hclB1, hlR1, hlB1, htot1, _⟩ :=
    loopDropsU_sound hN bTris (mult * bLR) (mult * bLB) (mult * bTW) st0
      lR1 lB1 tot1 st1 WR_init WB_init WR_b WB_b hent_b
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun T hne ↦ hclR_b T (right_ne_zero_of_mul hne))
      (fun T hne ↦ hclB_b T (right_ne_zero_of_mul hne))
      hLR_init hLB_init hTW_init hD
  obtain ⟨_, WR2, hclR2, hlR2, htot2⟩ :=
    loopTriGroupsU_sound (W := WR1) (otherTW := ∑ T, WB1 T) hN hclR1 hlR1 htot1 hR
  rw [Nat.add_comm] at htot2
  obtain ⟨htot3_lt, WB2, hclB2, hlB2, htot3⟩ :=
    loopTriGroupsU_sound (W := WB1) (otherTW := ∑ T, WR2 T) hN hclB1 hlB1 htot2 hB
  rw [Nat.add_comm] at htot3
  obtain ⟨htotAll_lt, slotR, slotB, WR, WB, hclR, hclB, htotAll, hlR3, hlB3, hslot_lt, hinv⟩ :=
    loopWildGadgetsU_sound hN hG hmatR hmatB kW 0 lR2 lB2 tot3 st3 lR3 lB3 totAll stEnd
      (loadSlot WR2) (loadSlot WB2) WR2 WB2 htot3_lt
      (fun T h ↦ (hclR2 T h).isNClique_red hG)
      (fun T h ↦ (hclB2 T h).isNClique_blue hG)
      htot3 hlR2 hlB2
      (fun i _ ↦ ⟨(loadSlot_le_sum WR2 i).trans (by omega),
                  (loadSlot_le_sum WB2 i).trans (by omega)⟩)
      (fun i _ ↦ ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩,
        fun hwf _ ↦ by
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at hwf
          exact ⟨loadSlot_eq_zero_of_mask_false hclR2 hwf.1,
                 loadSlot_eq_zero_of_mask_false hclB2 hwf.2⟩,
        fun _ hs ↦ by simp at hs⟩)
      hW
  have hslotR_le : ∀ i < choose2Fast N, slotR i ≤ mult * baseD :=
    checkLoadsSWAR_sound (fun i hi ↦ lt_of_le_of_lt (hslot_lt i hi).1 htotAll_lt) (hlR3 ▸ hswR)
  have hslotB_le : ∀ i < choose2Fast N, slotB i ≤ mult * baseD :=
    checkLoadsSWAR_sound (fun i hi ↦ lt_of_le_of_lt (hslot_lt i hi).2 htotAll_lt) (hlB3 ▸ hswB)
  have hloadR : ∀ i < choose2Fast N, loadSlot WR i ≤ mult * baseD := by
    intro i hi
    cases htb : (rMask ||| bMask).testBit i
    · exact ((hinv i hi).2 htb).1
    · exact ((hinv i hi).1 htb).1.trans (hslotR_le i hi)
  have hloadB : ∀ i < choose2Fast N, loadSlot WB i ≤ mult * baseD := by
    intro i hi
    cases htb : (rMask ||| bMask).testBit i
    · exact ((hinv i hi).2 htb).2
    · exact ((hinv i hi).1 htb).2.trans (hslotB_le i hi)
  exact not_le_of_gt
    (fpack_gt_of_integer_packing hden_pos WR WB hclR hclB htotAll hloadR hloadB hgt)

end WildGadgetsAndRefutation

end Erdos76

