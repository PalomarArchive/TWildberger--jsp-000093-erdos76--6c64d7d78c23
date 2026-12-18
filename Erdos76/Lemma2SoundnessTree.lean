module

public import Erdos76.Lemma2SoundnessV4

/-!
# Soundness of `Lemma2Checker` Part III: Structural Stack Machine, `foldBlocks18` & Level Lifting

Proves (`0` `sorry`s, `0` `native_decide`, standard axioms only):
1. `NodeOutcome`, `NodeValid`, and subtemplate isomorphism/complement transfer
   (`nodeOutcome_of_subIso`).
2. First-order forward stack invariant (`StackInv`, `ChunkStateInv`), `unwindShared18_sound`,
   `stepActiveWord18_sound`, `stepChunkWord18_sound`, `foldStep18_sound`, `foldBlocks18_sound`,
   `verifyParentChunk18_sound`, and `parentSeqVerified_sound`.
3. Vertex-extension lifting theorem (`level_step_sound`), lifting `deleteVertex G u` from
   `parTrie` at level `n` to `NodeOutcome (n + 1) nextTrie G` at level `n + 1`.
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker Erdos76.Lemma2Checker
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. `NodeOutcome`, `NodeValid` & Subtemplate Transfer -/

section NodeSemantics

/-- Outcome guaranteed for an `N`-vertex 2-colored complete graph `G : SimpleGraph (Fin N)` at the
leaves of level `n → N` (`N = n + 1`): either `N = 17` and `G ∈ C_{17}`, or `G` (or `Gᶜ`) embeds into
some template `target` in `nextTrie`. -/
def NodeOutcome (N : ℕ) (nextTrie : NatTrie) (G : SimpleGraph (Fin N)) : Prop :=
  (∃ h17 : N = 17, IsInPentagonFamily17 (h17 ▸ G)) ∨
  ∃ tIdx target,
    trieGet nextTrie tIdx = some target ∧
    ∃ G' : SimpleGraph (Fin N),
      RespectsMasks (gRMask18 target) (gBMask18 target) G' ∧
      ((∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ G.Adj (π x) (π y)) ∨
       (∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ Gᶜ.Adj (π x) (π y)))

/-- Every completion `G : SimpleGraph (Fin N)` respecting `(rMask, bMask)` with
`fpack G ≤ n(n + 1)/4` satisfies `NodeOutcome N nextTrie G`. -/
def NodeValid (n N : ℕ) (nextTrie : NatTrie) (rMask bMask : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N),
    RespectsMasks rMask bMask G →
    fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4 →
    NodeOutcome N nextTrie G

/-- `NodeOutcome` is invariant under graph isomorphism and complement-isomorphism! -/
lemma nodeOutcome_of_subIso {N : ℕ} {nextTrie : NatTrie} {G G' : SimpleGraph (Fin N)}
    (hout : NodeOutcome N nextTrie G')
    (hiso : (∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ G.Adj (π x) (π y)) ∨
            (∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ Gᶜ.Adj (π x) (π y))) :
    NodeOutcome N nextTrie G := by
  rcases hout with ⟨h17, hpent⟩ | ⟨tIdx, target, hget, G'', hG'', hiso''⟩
  · subst h17
    dsimp only at hpent
    left
    refine ⟨rfl, ?_⟩
    dsimp only
    rcases hiso with ⟨π, hπ⟩ | ⟨π, hπc⟩
    · have hsym : ∀ x y : Fin 17, G.Adj x y ↔ G'.Adj (π.symm x) (π.symm y) := by
        intro x y
        rw [hπ (π.symm x) (π.symm y), π.apply_symm_apply, π.apply_symm_apply]
      exact isInPentagonFamily17_of_iso π.symm hsym hpent
    · have hsym_c : ∀ x y : Fin 17, Gᶜ.Adj x y ↔ G'.Adj (π.symm x) (π.symm y) := by
        intro x y
        rw [hπc (π.symm x) (π.symm y), π.apply_symm_apply, π.apply_symm_apply]
      have hc := isInPentagonFamily17_compl (isInPentagonFamily17_of_iso π.symm hsym_c hpent)
      rwa [compl_compl] at hc
  · right
    refine ⟨tIdx, target, hget, G'', hG'', ?_⟩
    rcases hiso'' with ⟨π₁, hπ₁⟩ | ⟨π₁, hπ₁c⟩ <;> rcases hiso with ⟨π₂, hπ₂⟩ | ⟨π₂, hπ₂c⟩
    · exact Or.inl ⟨π₁.trans π₂, fun x y ↦ (hπ₁ x y).trans (hπ₂ (π₁ x) (π₁ y))⟩
    · exact Or.inr ⟨π₁.trans π₂, fun x y ↦ (hπ₁ x y).trans (hπ₂c (π₁ x) (π₁ y))⟩
    · refine Or.inr ⟨π₁.trans π₂, fun x y ↦ (hπ₁c x y).trans ?_⟩
      simp [compl_adj, π₂.injective.eq_iff, hπ₂ (π₁ x) (π₁ y)]
    · refine Or.inl ⟨π₁.trans π₂, fun x y ↦ (hπ₁c x y).trans ?_⟩
      simp only [Equiv.trans_apply]
      have hcc : Gᶜᶜ.Adj (π₂ (π₁ x)) (π₂ (π₁ y)) ↔ G.Adj (π₂ (π₁ x)) (π₂ (π₁ y)) := by
        rw [compl_compl]
      rw [← hcc]
      simp [compl_adj, π₂.injective.eq_iff, hπ₂c (π₁ x) (π₁ y)]
      exact ⟨fun h ↦ h.2 h.1, fun h ↦ ⟨fun hxy ↦ G.ne_of_adj h (by rw [hxy]), fun _ ↦ h⟩⟩

end NodeSemantics

/-! ### 2. Forward Stack Invariant (`StackInv`, `ChunkStateInv`) & `verifyParentChunk18_sound` -/

section StackMachineSoundness

/-- Optional `BaseLP18` validity predicate. -/
def OptionBaseValid (N rMask bMask : ℕ) : Option BaseLP18 → Prop
  | none => True
  | some b => BaseLPValid N rMask bMask b

lemma OptionBaseValid.mono {N r₁ r₂ b₁ b₂ : ℕ} {cb : Option BaseLP18}
    (h : OptionBaseValid N r₁ b₁ cb)
    (hr : ∀ k, r₁.testBit k = true → r₂.testBit k = true)
    (hb : ∀ k, b₁.testBit k = true → b₂.testBit k = true) :
    OptionBaseValid N r₂ b₂ cb := by
  cases cb with
  | none => trivial
  | some b => exact BaseLPValid.mono h hr hb

/-- All shared-DAG entries `< shLim` in `sharedTrie` satisfy `NodeValid`. -/
def SharedValid (n N : ℕ) (sharedTrie nextTrie : NatTrie) (shLim : ℕ) : Prop :=
  ∀ srk < shLim, ∀ gPack,
    trieGet sharedTrie srk = some gPack →
    NodeValid n N nextTrie (gRMask18 gPack) (gBMask18 gPack)

lemma SharedValid.zero (n N : ℕ) (sharedTrie nextTrie : NatTrie) :
    SharedValid n N sharedTrie nextTrie 0 :=
  fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim

lemma SharedValid.snoc {n N shLim gPack : ℕ} {sharedTrie nextTrie : NatTrie}
    (hsh : SharedValid n N sharedTrie nextTrie shLim)
    (hget : trieGet sharedTrie shLim = some gPack)
    (hval : NodeValid n N nextTrie (gRMask18 gPack) (gBMask18 gPack)) :
    SharedValid n N sharedTrie nextTrie (shLim + 1) := by
  intro srk hlt gp hgp
  by_cases heq : srk = shLim
  · subst heq
    rw [hget] at hgp
    injection hgp with h
    subst h
    exact hval
  · exact hsh srk (by omega) gp hgp

/-- Parent-template validity for a single `pPack` at level `n` (`n` vertices, `choose2Fast n` pairs):
masks have zero high bits `≥ choose2Fast n` and are disjoint, and `(rM, bM)` is `NodeValid` on
`Fin N` (`N = n + 1`). -/
def ParentEntryValid (n N : ℕ) (parTrie nextTrie : NatTrie) (pIdx : ℕ) : Prop :=
  ∃ pPack,
    trieGet parTrie pIdx = some pPack ∧
    (gRMask18 pPack) >>> choose2Fast n = 0 ∧
    (gBMask18 pPack) >>> choose2Fast n = 0 ∧
    NodeValid n N nextTrie (gRMask18 pPack) (gBMask18 pPack)

/-- All parent templates `pIdx ∈ [s, e)` in `parTrie` satisfy `ParentEntryValid`. -/
def ParRangeValid (n N : ℕ) (parTrie nextTrie : NatTrie) (s e : ℕ) : Prop :=
  ∀ pIdx, s ≤ pIdx → pIdx < e → ParentEntryValid n N parTrie nextTrie pIdx

lemma ParRangeValid.empty (n N : ℕ) (parTrie nextTrie : NatTrie) (s : ℕ) :
    ParRangeValid n N parTrie nextTrie s s :=
  fun _ h1 h2 ↦ by omega

lemma ParRangeValid.snoc {n N s pIdx : ℕ} {parTrie nextTrie : NatTrie}
    (hprev : ParRangeValid n N parTrie nextTrie s pIdx)
    (hle : s ≤ pIdx)
    (hp : ParentEntryValid n N parTrie nextTrie pIdx) :
    ParRangeValid n N parTrie nextTrie s (pIdx + 1) := by
  intro j hlo hhi
  by_cases heq : j = pIdx
  · subst heq; exact hp
  · exact hprev j hlo (by omega)

lemma ParRangeValid.join {n N s m e : ℕ} {parTrie nextTrie : NatTrie}
    (h1 : ParRangeValid n N parTrie nextTrie s m)
    (h2 : ParRangeValid n N parTrie nextTrie m e) :
    ParRangeValid n N parTrie nextTrie s e := by
  intro j hlo hhi
  by_cases hlt : j < m
  · exact h1 j hlo hlt
  · exact h2 j (by omega) hhi

/-- First-order forward continuation stack invariant for `todo : List TreeCont18` inside parent
`pIdx` at level `n → N`. -/
def StackInv (n N : ℕ) (parTrie nextTrie : NatTrie) (pIdx : ℕ) :
    List TreeCont18 → ℕ → ℕ → Prop
  | [], curR, curB =>
      NodeValid n N nextTrie curR curB → ParentEntryValid n N parTrie nextTrie pIdx
  | .popShared gPack :: tl, curR, curB =>
      NodeValid n N nextTrie curR curB →
        NodeValid n N nextTrie (gRMask18 gPack) (gBMask18 gPack) ∧
        StackInv n N parTrie nextTrie pIdx tl (gRMask18 gPack) (gBMask18 gPack)
  | .branchBlue rB bB mRB mBB cbB :: tl, curR, curB =>
      SymMatSound N rB mRB ∧
      SymMatSound N bB mBB ∧
      OptionBaseValid N rB bB cbB ∧
      (NodeValid n N nextTrie curR curB → StackInv n N parTrie nextTrie pIdx tl rB bB)

lemma StackInv.of_imp {n N pIdx r₁ b₁ r₂ b₂ : ℕ} {parTrie nextTrie : NatTrie}
    {todo : List TreeCont18}
    (himp : NodeValid n N nextTrie r₁ b₁ → NodeValid n N nextTrie r₂ b₂)
    (hs : StackInv n N parTrie nextTrie pIdx todo r₂ b₂) :
    StackInv n N parTrie nextTrie pIdx todo r₁ b₁ := by
  cases todo with
  | nil => exact fun h1 ↦ hs (himp h1)
  | cons hd tl =>
      cases hd with
      | popShared gPack => exact fun h1 ↦ hs (himp h1)
      | branchBlue rB bB mRB mBB cbB =>
          exact ⟨hs.1, hs.2.1, hs.2.2.1, fun h1 ↦ hs.2.2.2 (himp h1)⟩

/-- Forward state invariant for `ChunkState18` starting from `(startPar, numPar)`. -/
def ChunkStateInv (n N startPar endPar : ℕ) (parTrie sharedTrie nextTrie : NatTrie) :
    ChunkState18 → Prop
  | .waiting nextP remP shIdx =>
      startPar ≤ nextP ∧
      nextP + remP = endPar ∧
      ParRangeValid n N parTrie nextTrie startPar nextP ∧
      SharedValid n N sharedTrie nextTrie shIdx
  | .active nextP remP rM bM mR mB cb todo shIdx =>
      ∃ pIdx,
        nextP = pIdx + 1 ∧
        startPar ≤ pIdx ∧
        nextP + remP = endPar ∧
        ParRangeValid n N parTrie nextTrie startPar pIdx ∧
        SharedValid n N sharedTrie nextTrie shIdx ∧
        SymMatSound N rM mR ∧
        SymMatSound N bM mB ∧
        OptionBaseValid N rM bM cb ∧
        StackInv n N parTrie nextTrie pIdx todo rM bM

private lemma finishLeaf18_sound {n N startPar endPar pIdx nextP remP curR curB shIdx : ℕ}
    {parTrie sharedTrie nextTrie : NatTrie} {todo : List TreeCont18} {st' : ChunkState18}
    (hnext : nextP = pIdx + 1)
    (hlo : startPar ≤ pIdx)
    (hend : nextP + remP = endPar)
    (hpar : ParRangeValid n N parTrie nextTrie startPar pIdx)
    (hsh : SharedValid n N sharedTrie nextTrie shIdx)
    (hcur : NodeValid n N nextTrie curR curB)
    (hstack : StackInv n N parTrie nextTrie pIdx todo curR curB)
    (hok : finishLeaf18 sharedTrie nextP remP todo shIdx = some st') :
    ChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st' := by
  unfold finishLeaf18 at hok
  induction todo generalizing curR curB shIdx with
  | nil =>
      change (match some (shIdx, (none : Option (Nat × Nat × Nat × Nat × Option BaseLP18 × List TreeCont18))) with
        | none => none
        | some (shIdx', none) => some (.waiting nextP remP shIdx')
        | some (shIdx', some (rM', bM', mR', mB', cb', todo')) =>
            some (.active nextP remP rM' bM' mR' mB' cb' todo' shIdx')) = some st' at hok
      injection hok with hst
      subst hst
      refine ⟨by omega, hend, ?_, hsh⟩
      rw [hnext]
      exact hpar.snoc hlo (hstack hcur)
  | cons hd tl ih =>
      cases hd with
      | branchBlue rB bB mRB mBB cbB =>
          change (match some (shIdx, some (rB, bB, mRB, mBB, cbB, tl)) with
            | none => none
            | some (shIdx', none) => some (.waiting nextP remP shIdx')
            | some (shIdx', some (rM', bM', mR', mB', cb', todo')) =>
                some (.active nextP remP rM' bM' mR' mB' cb' todo' shIdx')) = some st' at hok
          injection hok with hst
          subst hst
          exact ⟨pIdx, hnext, hlo, hend, hpar, hsh, hstack.1, hstack.2.1, hstack.2.2.1,
            hstack.2.2.2 hcur⟩
      | popShared gPack =>
          have hunw :
              unwindShared18 sharedTrie (.popShared gPack :: tl) shIdx =
              (match trieGet sharedTrie shIdx with
               | none => none
               | some shPack =>
                   @Bool.casesOn
                     (fun _ => Option (Nat × Option (Nat × Nat × Nat × Nat × Option BaseLP18 × List TreeCont18)))
                     (Nat.beq shPack gPack)
                     none
                     (forceNat (shIdx + 1) fun sh' => unwindShared18 sharedTrie tl sh')) := rfl
          rw [hunw] at hok
          cases hget : trieGet sharedTrie shIdx with
          | none => rw [hget] at hok; cases hok
          | some shPack =>
              rw [hget] at hok
              dsimp only at hok
              cases heq_b : Nat.beq shPack gPack with
              | false => rw [heq_b] at hok; cases hok
              | true =>
                  rw [heq_b] at hok
                  dsimp only at hok
                  rw [forceNat_eq] at hok
                  have hpeq : shPack = gPack := Nat.eq_of_beq_eq_true heq_b
                  subst hpeq
                  obtain ⟨hg_val, htl⟩ := hstack hcur
                  exact ih (hsh.snoc hget hg_val) hg_val htl hok

private lemma gRMask18_pack_eq {N rM bM : ℕ} (hN : N ≤ 18)
    (hr : rM >>> choose2Fast N = 0) :
    gRMask18 (rM ||| (bM <<< 153)) = rM := by
  unfold gRMask18
  have h153 : choose2Fast N ≤ 153 := choose2Fast_mono hN
  apply Nat.eq_of_testBit_eq
  intro k
  have hm : (mask153 : ℕ) = 2 ^ 153 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_or]
  by_cases hk : k < 153
  · have hb0 : (bM <<< 153).testBit k = false := by
      have hmod := Nat.testBit_mod_two_pow (bM * 2 ^ 153) 153 k
      rw [Nat.mul_mod_left, Nat.zero_testBit, decide_eq_true hk, Bool.true_and] at hmod
      rw [Nat.shiftLeft_eq, ← hmod]
    simp [hk, hb0]
  · have hrk : rM.testBit k = false := testBit_false_of_shiftRight_eq_zero hr (by omega)
    simp [hk, hrk]

private lemma gBMask18_pack_eq {N rM bM : ℕ} (hN : N ≤ 18)
    (hr : rM >>> choose2Fast N = 0) (hb : bM >>> choose2Fast N = 0) :
    gBMask18 (rM ||| (bM <<< 153)) = bM := by
  unfold gBMask18
  have h153 : choose2Fast N ≤ 153 := choose2Fast_mono hN
  apply Nat.eq_of_testBit_eq
  intro k
  have hm : (mask153 : ℕ) = 2 ^ 153 - 1 := rfl
  have hr153k : rM.testBit (153 + k) = false :=
    testBit_false_of_shiftRight_eq_zero hr (by omega)
  have hshift : (bM <<< 153).testBit (153 + k) = bM.testBit k := by
    rw [← Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel bM (by positivity : 0 < 2 ^ 153)]
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_or, hr153k, hshift, Bool.false_or]
  by_cases hk : k < 153
  · simp [hk]
  · have hbk : bM.testBit k = false := testBit_false_of_shiftRight_eq_zero hb (by omega)
    simp [hk, hbk]

private lemma stepActiveWord18_sound {n N startPar endPar pIdx nextP remP
    rMask bMask matR matB shIdx w : ℕ}
    {curBase : Option BaseLP18} {todo : List TreeCont18}
    {parTrie sharedTrie nextTrie : NatTrie} {st' : ChunkState18}
    (hN_eq : N = n + 1) (hN : N ≤ 18)
    (hnext : nextP = pIdx + 1)
    (hlo : startPar ≤ pIdx)
    (hend : nextP + remP = endPar)
    (hpar : ParRangeValid n N parTrie nextTrie startPar pIdx)
    (hsh : SharedValid n N sharedTrie nextTrie shIdx)
    (hmatR : SymMatSound N rMask matR)
    (hmatB : SymMatSound N bMask matB)
    (hbase : OptionBaseValid N rMask bMask curBase)
    (hstack : StackInv n N parTrie nextTrie pIdx todo rMask bMask)
    (hok : stepActiveWord18 n N (choose2Fast N) (choose3Fast N) (16 * choose2Fast N)
      (hi16Spec (choose2Fast N)) (ones16Spec (choose2Fast N))
      sharedTrie nextTrie nextP remP rMask bMask matR matB curBase todo shIdx w = some st') :
    ChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st' := by
  unfold stepActiveWord18 at hok
  simp only [forceNat_eq] at hok
  set tag := w &&& 15
  cases ht0 : Nat.beq tag 0 with
  | true =>
      -- `tag = 0`: `BranchEdge prk`
      rw [ht0] at hok; dsimp only at hok
      set prk := w >>> 4
      cases hprk_b : natBlt prk (choose2Fast N) with
      | false => rw [hprk_b] at hok; cases hok
      | true =>
          rw [hprk_b] at hok; dsimp only at hok
          have hprk_lt : prk < choose2Fast N := natBlt_eq_true_iff.mp hprk_b
          cases hsym : trieGet pairSymTrie18 prk with
          | none => rw [hsym] at hok; cases hok
          | some symBit =>
              rw [hsym] at hok; dsimp only at hok
              cases huncol : Nat.beq ((rMask ||| bMask) &&& (1 <<< prk)) 0 with
              | false => rw [huncol] at hok; cases hok
              | true =>
                  rw [huncol] at hok; dsimp only at hok
                  injection hok with hst; subst hst
                  have hmatRR := symMatSound_or_bit hN hprk_lt hsym hmatR
                  have hmatBB := symMatSound_or_bit hN hprk_lt hsym hmatB
                  have hbaseR : OptionBaseValid N (rMask ||| (1 <<< prk)) bMask curBase :=
                    hbase.mono (fun k hk ↦ by simp [Nat.testBit_or, hk]) (fun _ h ↦ h)
                  have hbaseB : OptionBaseValid N rMask (bMask ||| (1 <<< prk)) curBase :=
                    hbase.mono (fun _ h ↦ h) (fun k hk ↦ by simp [Nat.testBit_or, hk])
                  refine ⟨pIdx, hnext, hlo, hend, hpar, hsh, hmatRR, hmatB, hbaseR,
                    ⟨hmatR, hmatBB, hbaseB, fun hLeft ↦ ?_⟩⟩
                  refine hstack.of_imp fun hRight G hG hfp ↦ ?_
                  rcases respectsMasks_branch_or hN hprk_lt hG with hGR | hGB
                  · exact hLeft G hGR hfp
                  · exact hRight G hGB hfp
  | false =>
      rw [ht0] at hok; dsimp only at hok
      cases ht8 : Nat.beq tag 8 with
      | true =>
          -- `tag = 8`: `DeltaWildPackingCert`
          rw [ht8] at hok; dsimp only at hok
          cases curBase with
          | none => cases hok
          | some baseTuple =>
              rcases baseTuple with ⟨baseD, bLR, bLB, bTW, bTris⟩
              dsimp only at hok
              set mult := (w >>> 4) &&& 4095
              set nDrops := (w >>> 16) &&& 255
              set nRGrp := (w >>> 24) &&& 255
              set nBGrp := (w >>> 32) &&& 255
              set kW := (w >>> 40) &&& 255
              cases hm_b : natBlt 0 mult with
              | false => rw [hm_b] at hok; cases hok
              | true =>
                  rw [hm_b] at hok; dsimp only at hok
                  cases hinit_b : natBlt (mult * bTW) 32768 with
                  | false => rw [hinit_b] at hok; cases hok
                  | true =>
                      rw [hinit_b] at hok; dsimp only at hok
                      cases hD : loopDropsU mult nDrops bTris (mult * bLR) (mult * bLB)
                          (mult * bTW) (w >>> 48) with
                      | none => rw [hD] at hok; cases hok
                      | some pd =>
                          rcases pd with ⟨lR1, lB1, tot1, st1⟩
                          rw [hD] at hok; dsimp only at hok
                          cases hR : loopTriGroupsU (mult * baseD) (choose3Fast N) rMask nRGrp
                              lR1 tot1 st1 with
                          | none => rw [hR] at hok; cases hok
                          | some pr =>
                              rcases pr with ⟨lR2, tot2, st2⟩
                              rw [hR] at hok; dsimp only at hok
                              cases hB : loopTriGroupsU (mult * baseD) (choose3Fast N) bMask nBGrp
                                  lB1 tot2 st2 with
                              | none => rw [hB] at hok; cases hok
                              | some pb =>
                                  rcases pb with ⟨lB2, tot3, st3⟩
                                  rw [hB] at hok; dsimp only at hok
                                  cases hW : loopWildGadgetsU N (choose2Fast N) (mult * baseD)
                                      rMask bMask matR matB kW 0 lR2 lB2 tot3 st3 with
                                  | none => rw [hW] at hok; cases hok
                                  | some pw =>
                                      rcases pw with ⟨lR3, lB3, totAll, stEnd⟩
                                      rw [hW] at hok; dsimp only at hok
                                      cases hend_b :
                                          (Nat.beq stEnd 0 &&
                                           natBlt (n * (n + 1) * (mult * baseD)) (12 * totAll) &&
                                           checkLoadsSWAR (16 * choose2Fast N)
                                             (hi16Spec (choose2Fast N))
                                             (ones16Spec (choose2Fast N)) (mult * baseD) lR3 &&
                                           checkLoadsSWAR (16 * choose2Fast N)
                                             (hi16Spec (choose2Fast N))
                                             (ones16Spec (choose2Fast N)) (mult * baseD) lB3) with
                                      | false => rw [hend_b] at hok; cases hok
                                      | true =>
                                          rw [hend_b] at hok; dsimp only at hok
                                          simp only [Bool.and_eq_true] at hend_b
                                          have hnv : NodeValid n N nextTrie rMask bMask :=
                                            fun G hG hfp ↦
                                              (tag8_delta_lp_refutes hN hbase
                                                (natBlt_eq_true_iff.mp hm_b)
                                                (natBlt_eq_true_iff.mp hinit_b)
                                                hG hmatR hmatB hD hR hB hW
                                                (natBlt_eq_true_iff.mp hend_b.1.1.2)
                                                hend_b.1.2 hend_b.2 hfp).elim
                                          exact finishLeaf18_sound hnext hlo hend hpar hsh
                                            hnv hstack hok
      | false =>
          rw [ht8] at hok; dsimp only at hok
          cases ht1 : Nat.beq tag 1 with
          | true =>
              -- `tag = 1`: `StandaloneLP`
              rw [ht1] at hok; dsimp only at hok
              set denom := (w >>> 4) &&& 65535
              set nRGrp := (w >>> 20) &&& 255
              set nBGrp := (w >>> 28) &&& 255
              set kW := (w >>> 36) &&& 255
              cases hd_b : natBlt 0 denom with
              | false => rw [hd_b] at hok; cases hok
              | true =>
                  rw [hd_b] at hok; dsimp only at hok
                  cases hR : loopTriGroupsU denom (choose3Fast N) rMask nRGrp 0 0 (w >>> 44) with
                  | none => rw [hR] at hok; cases hok
                  | some pr =>
                      rcases pr with ⟨lR1, tot1, st1⟩
                      rw [hR] at hok; dsimp only at hok
                      cases hB : loopTriGroupsU denom (choose3Fast N) bMask nBGrp 0 tot1 st1 with
                      | none => rw [hB] at hok; cases hok
                      | some pb =>
                          rcases pb with ⟨lB1, tot2, st2⟩
                          rw [hB] at hok; dsimp only at hok
                          cases hW : loopWildGadgetsU N (choose2Fast N) denom rMask bMask
                              matR matB kW 0 lR1 lB1 tot2 st2 with
                          | none => rw [hW] at hok; cases hok
                          | some pw =>
                              rcases pw with ⟨lR2, lB2, totAll, stEnd⟩
                              rw [hW] at hok; dsimp only at hok
                              cases hend_b :
                                  (Nat.beq stEnd 0 &&
                                   natBlt (n * (n + 1) * denom) (12 * totAll) &&
                                   checkLoadsSWAR (16 * choose2Fast N)
                                     (hi16Spec (choose2Fast N))
                                     (ones16Spec (choose2Fast N)) denom lR2 &&
                                   checkLoadsSWAR (16 * choose2Fast N)
                                     (hi16Spec (choose2Fast N))
                                     (ones16Spec (choose2Fast N)) denom lB2) with
                              | false => rw [hend_b] at hok; cases hok
                              | true =>
                                  rw [hend_b] at hok; dsimp only at hok
                                  simp only [Bool.and_eq_true] at hend_b
                                  have hnv : NodeValid n N nextTrie rMask bMask :=
                                    fun G hG hfp ↦
                                      (tag1_lp_refutes hN (natBlt_eq_true_iff.mp hd_b)
                                        hG hmatR hmatB hR hB hW
                                        (natBlt_eq_true_iff.mp hend_b.1.1.2)
                                        hend_b.1.2 hend_b.2 hfp).elim
                                  exact finishLeaf18_sound hnext hlo hend hpar hsh hnv hstack hok
          | false =>
              rw [ht1] at hok; dsimp only at hok
              cases ht5 : Nat.beq tag 5 with
              | true =>
                  -- `tag = 5`: `SharedRef`
                  rw [ht5] at hok; dsimp only at hok
                  set sw := (w >>> 4) &&& 1
                  set srk := (w >>> 5) &&& 0xfffff
                  set permPack := w >>> 25
                  cases hsrk_b : natBlt srk shIdx with
                  | false => rw [hsrk_b] at hok; cases hok
                  | true =>
                      rw [hsrk_b] at hok; dsimp only at hok
                      cases hget_s : trieGet sharedTrie srk with
                      | none => rw [hget_s] at hok; cases hok
                      | some target =>
                          rw [hget_s] at hok; dsimp only at hok
                          cases hiso_b : checkSubIsoJoint N (choose2Fast N) matR matB
                              target sw permPack with
                          | false => rw [hiso_b] at hok; cases hok
                          | true =>
                              rw [hiso_b] at hok; dsimp only at hok
                              have ht_val := hsh srk (natBlt_eq_true_iff.mp hsrk_b) target hget_s
                              have hnv : NodeValid n N nextTrie rMask bMask := by
                                intro G hG hfp
                                obtain ⟨G', hG', hfp', hiso⟩ :=
                                  checkSubIsoJoint_sound hN hG hmatR hmatB hiso_b
                                exact nodeOutcome_of_subIso (ht_val G' hG' (hfp'.trans_le hfp)) hiso
                              exact finishLeaf18_sound hnext hlo hend hpar hsh hnv hstack hok
              | false =>
                  rw [ht5] at hok; dsimp only at hok
                  cases ht6 : Nat.beq tag 6 with
                  | true =>
                      -- `tag = 6`: `DefineShared`
                      rw [ht6] at hok; dsimp only at hok
                      cases hw6 : Nat.beq w 6 with
                      | false => rw [hw6] at hok; cases hok
                      | true =>
                          rw [hw6] at hok; dsimp only at hok
                          injection hok with hst; subst hst
                          set gPack := rMask ||| (bMask <<< 153)
                          have hgR : gRMask18 gPack = rMask :=
                            gRMask18_pack_eq hN hmatR.1
                          have hgB : gBMask18 gPack = bMask :=
                            gBMask18_pack_eq hN hmatR.1 hmatB.1
                          refine ⟨pIdx, hnext, hlo, hend, hpar, hsh, hmatR, hmatB, hbase, ?_⟩
                          change NodeValid n N nextTrie rMask bMask →
                            NodeValid n N nextTrie (gRMask18 gPack) (gBMask18 gPack) ∧
                            StackInv n N parTrie nextTrie pIdx todo
                              (gRMask18 gPack) (gBMask18 gPack)
                          rw [hgR, hgB]
                          exact fun h ↦ ⟨h, hstack⟩
                  | false =>
                      rw [ht6] at hok; dsimp only at hok
                      cases ht2 : Nat.beq tag 2 with
                      | true =>
                          -- `tag = 2`: `NextLayerRef`
                          rw [ht2] at hok; dsimp only at hok
                          set sw := (w >>> 4) &&& 1
                          set tIdx := (w >>> 5) &&& 65535
                          set permPack := w >>> 21
                          cases hget_n : trieGet nextTrie tIdx with
                          | none => rw [hget_n] at hok; cases hok
                          | some target =>
                              rw [hget_n] at hok; dsimp only at hok
                              cases hiso_b : checkSubIsoJoint N (choose2Fast N) matR matB
                                  target sw permPack with
                              | false => rw [hiso_b] at hok; cases hok
                              | true =>
                                  rw [hiso_b] at hok; dsimp only at hok
                                  have hnv : NodeValid n N nextTrie rMask bMask := by
                                    intro G hG _
                                    obtain ⟨G', hG', _, hiso⟩ :=
                                      checkSubIsoJoint_sound hN hG hmatR hmatB hiso_b
                                    exact Or.inr ⟨tIdx, target, hget_n, G', hG', hiso⟩
                                  exact finishLeaf18_sound hnext hlo hend hpar hsh hnv hstack hok
                      | false =>
                          rw [ht2] at hok; dsimp only at hok
                          cases ht7 : Nat.beq tag 7 with
                          | true =>
                              -- `tag = 7`: `SetBaseLP`
                              rw [ht7] at hok; dsimp only at hok
                              set baseD := (w >>> 4) &&& 65535
                              set nTris := (w >>> 20) &&& 255
                              cases hbd : natBlt 0 baseD with
                              | false => rw [hbd] at hok; cases hok
                              | true =>
                                  rw [hbd] at hok; dsimp only at hok
                                  cases hbt : loopBaseTrisU baseD (choose3Fast N) rMask bMask
                                      nTris 0 0 0 [] (w >>> 28) with
                                  | none => rw [hbt] at hok; cases hok
                                  | some pbt =>
                                      rcases pbt with ⟨bLR, bLB, bTW, bTris⟩
                                      rw [hbt] at hok; dsimp only at hok
                                      cases hsw :
                                          (checkLoadsSWAR (16 * choose2Fast N)
                                             (hi16Spec (choose2Fast N))
                                             (ones16Spec (choose2Fast N)) baseD bLR &&
                                           checkLoadsSWAR (16 * choose2Fast N)
                                             (hi16Spec (choose2Fast N))
                                             (ones16Spec (choose2Fast N)) baseD bLB) with
                                      | false => rw [hsw] at hok; cases hok
                                      | true =>
                                          rw [hsw] at hok; dsimp only at hok
                                          injection hok with hst; subst hst
                                          exact ⟨pIdx, hnext, hlo, hend, hpar, hsh, hmatR, hmatB,
                                            tag7_setBaseLP_sound hN (natBlt_eq_true_iff.mp hbd) hbt,
                                            hstack⟩
                          | false =>
                              rw [ht7] at hok; dsimp only at hok
                              cases ht3 : Nat.beq tag 3 with
                              | false => rw [ht3] at hok; cases hok
                              | true =>
                                  -- `tag = 3`: `Pentagon17`
                                  rw [ht3] at hok; dsimp only at hok
                                  cases hp17 : checkPentagon17Word N rMask bMask (w >>> 4) with
                                  | false => rw [hp17] at hok; cases hok
                                  | true =>
                                      rw [hp17] at hok; dsimp only at hok
                                      have h17 : N = 17 := by
                                        unfold checkPentagon17Word at hp17
                                        cases hh : (Nat.beq N 17 && Nat.beq ((w >>> 4) >>> 51) 0)
                                        · rw [hh] at hp17; cases hp17
                                        · rw [Bool.and_eq_true] at hh
                                          exact Nat.eq_of_beq_eq_true hh.1
                                      have hnv : NodeValid n N nextTrie rMask bMask := by
                                        subst h17
                                        intro G hG _
                                        exact Or.inl ⟨rfl, checkPentagon17Word_sound rfl hG hp17⟩
                                      exact finishLeaf18_sound hnext hlo hend hpar hsh
                                        hnv hstack hok

private lemma stepChunkWord18_sound {n N startPar endPar w : ℕ}
    {parTrie sharedTrie nextTrie : NatTrie} {st st' : ChunkState18}
    (hN_eq : N = n + 1) (hN : N ≤ 18)
    (hinv : ChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st)
    (hok : stepChunkWord18 n N (choose2Fast n) (choose2Fast N) (choose3Fast N)
      (16 * choose2Fast N) (hi16Spec (choose2Fast N)) (ones16Spec (choose2Fast N))
      parTrie sharedTrie nextTrie w st = some st') :
    ChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st' := by
  cases st with
  | active nextP remP rM bM mR mB cb todo shIdx =>
      rcases hinv with ⟨pIdx, hnext, hlo, hend, hpar, hsh, hmatR, hmatB, hbase, hstack⟩
      exact stepActiveWord18_sound hN_eq hN hnext hlo hend hpar hsh hmatR hmatB hbase hstack hok
  | waiting pIdx remP shIdx =>
      rcases hinv with ⟨hlo, hend, hpar, hsh⟩
      cases remP with
      | zero => cases hok
      | succ rem' =>
          unfold stepChunkWord18 at hok
          dsimp only at hok
          cases hget : trieGet parTrie pIdx with
          | none => rw [hget] at hok; cases hok
          | some pPack =>
              rw [hget] at hok; dsimp only at hok
              simp only [forceNat_eq] at hok
              set rM := gRMask18 pPack
              set bM := gBMask18 pPack
              cases hwf :
                  (Nat.beq (pPack >>> 306) 0 &&
                   Nat.beq (rM >>> choose2Fast n) 0 &&
                   Nat.beq (bM >>> choose2Fast n) 0 &&
                   Nat.beq (rM &&& bM) 0) with
              | false => rw [hwf] at hok; cases hok
              | true =>
                  rw [hwf] at hok; dsimp only at hok
                  simp only [Bool.and_eq_true] at hwf
                  have hr_high : rM >>> choose2Fast n = 0 := Nat.eq_of_beq_eq_true hwf.1.1.2
                  have hb_high : bM >>> choose2Fast n = 0 := Nat.eq_of_beq_eq_true hwf.1.2
                  have hcap_le : choose2Fast n ≤ choose2Fast N :=
                    choose2Fast_mono (by omega)
                  have hmatR := buildSymMat_sound hN hcap_le hr_high
                  have hmatB := buildSymMat_sound hN hcap_le hb_high
                  exact stepActiveWord18_sound (curBase := none) (todo := [])
                    hN_eq hN rfl hlo (by omega) hpar hsh
                    hmatR hmatB trivial
                    (fun hnv ↦ ⟨pPack, hget, hr_high, hb_high, hnv⟩) hok

private lemma foldStep18_sound {σ : Type} (inv : σ → Prop) (step : ℕ → σ → Option σ)
    (hstep : ∀ w s s', inv s → step w s = some s' → inv s') :
    ∀ words s s', inv s → foldStep18 step words s = some s' → inv s' := by
  intro words
  induction words with
  | nil =>
      intro s s' hs hok
      change some s = some s' at hok
      injection hok with h
      rwa [← h]
  | cons w ws ih =>
      intro s s' hs hok
      have hexp : foldStep18 step (w :: ws) s =
          Option.casesOn (step w s) none (fun st1 ↦ foldStep18 step ws st1) := rfl
      rw [hexp] at hok
      cases h1 : step w s with
      | none => rw [h1] at hok; cases hok
      | some st1 =>
          rw [h1] at hok
          exact ih st1 s' (hstep w s st1 hs h1) hok

private lemma foldBlocks18_sound {σ : Type} (inv : σ → Prop) (step : ℕ → σ → Option σ)
    (done : σ → Bool)
    (hstep : ∀ w s s', inv s → step w s = some s' → inv s') :
    ∀ blocks s, inv s → foldBlocks18 step done blocks s = true →
      ∃ sf, inv sf ∧ done sf = true := by
  intro blocks
  induction blocks with
  | nil =>
      intro s hs hok
      exact ⟨s, hs, hok⟩
  | cons blk blks ih =>
      intro s hs hok
      have hexp : foldBlocks18 step done (blk :: blks) s =
          Option.casesOn (foldStep18 step blk s) false
            (fun st1 ↦ foldBlocks18 step done blks st1) := rfl
      rw [hexp] at hok
      cases h1 : foldStep18 step blk s with
      | none => rw [h1] at hok; cases hok
      | some st1 =>
          rw [h1] at hok
          exact ih st1 (foldStep18_sound inv step hstep blk s st1 hs h1) hok

theorem verifyParentChunk18_sound {n startPar numPar startSh endSh : ℕ}
    {parTrie sharedTrie nextTrie : NatTrie} {blocks : List (List ℕ)}
    (hsh0 : SharedValid n (n + 1) sharedTrie nextTrie startSh)
    (hok : verifyParentChunk18 n startPar numPar startSh endSh parTrie sharedTrie nextTrie blocks =
      true) :
    n ≤ 17 ∧
    ParRangeValid n (n + 1) parTrie nextTrie startPar (startPar + numPar) ∧
    SharedValid n (n + 1) sharedTrie nextTrie endSh := by
  unfold verifyParentChunk18 at hok
  cases hn_b : Nat.ble n 17 with
  | false => rw [hn_b] at hok; cases hok
  | true =>
      rw [hn_b] at hok; dsimp only at hok
      simp only [forceNat_eq] at hok
      have hn17 : n ≤ 17 := natBle_eq_true_iff.mp hn_b
      have hN18 : n + 1 ≤ 18 := by omega
      have hM153 : choose2Fast (n + 1) ≤ 153 := choose2Fast_mono hN18
      obtain ⟨hones, hhi⟩ := ones16_hi16_spec hM153
      rw [hhi, hones] at hok
      dsimp only at hok
      have hinit : ChunkStateInv n (n + 1) startPar (startPar + numPar)
          parTrie sharedTrie nextTrie (.waiting startPar numPar startSh) :=
        ⟨le_rfl, rfl, ParRangeValid.empty _ _ _ _ _, hsh0⟩
      obtain ⟨sf, hsf_inv, hsf_done⟩ :=
        foldBlocks18_sound
          (ChunkStateInv n (n + 1) startPar (startPar + numPar) parTrie sharedTrie nextTrie)
          _ (finishChunk18 endSh)
          (fun w _ _ hi hs ↦ stepChunkWord18_sound rfl hN18 hi hs)
          blocks _ hinit hok
      cases sf with
      | active _ _ _ _ _ _ _ _ _ => cases hsf_done
      | waiting nextP remP shEnd =>
          unfold finishChunk18 at hsf_done
          rw [Bool.and_eq_true] at hsf_done
          have hrem0 : remP = 0 := Nat.eq_of_beq_eq_true hsf_done.1
          have hsh_eq : shEnd = endSh := Nat.eq_of_beq_eq_true hsf_done.2
          subst hrem0; subst hsh_eq
          rcases hsf_inv with ⟨_, hend, hpar, hsh_end⟩
          rw [Nat.add_zero] at hend
          subst hend
          exact ⟨hn17, hpar, hsh_end⟩

/-- Condition that all `nL` accumulated 160-bit-strided leaves in `(accR, accB)` satisfy
`NodeValid`. -/
def AllLeavesValid (n N : ℕ) (nextTrie : NatTrie) (nL accR accB : ℕ) : Prop :=
  ∀ l < nL,
    NodeValid n N nextTrie ((accR >>> (160 * l)) &&& mask153) ((accB >>> (160 * l)) &&& mask153)

private lemma extract160_snoc_zero {N acc m : ℕ} (hN : N ≤ 18)
    (hm_hi : m >>> choose2Fast N = 0) :
    (((acc <<< 160) ||| m) >>> (160 * 0)) &&& mask153 = m := by
  have h153 : choose2Fast N ≤ 153 := choose2Fast_mono hN
  have hmask : (mask153 : ℕ) = 2 ^ 153 - 1 := rfl
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.mul_zero, Nat.shiftRight_zero, hmask, Nat.and_two_pow_sub_one_eq_mod,
    Nat.testBit_mod_two_pow, Nat.testBit_or]
  by_cases hk : k < 153
  · have hsh0 : (acc <<< 160).testBit k = false := by
      have hmod := Nat.testBit_mod_two_pow (acc * 2 ^ 160) 160 k
      have hk160 : k < 160 := by omega
      rw [Nat.mul_mod_left, Nat.zero_testBit, decide_eq_true hk160, Bool.true_and] at hmod
      rw [Nat.shiftLeft_eq, ← hmod]
    simp [hk, hsh0]
  · have hmk : m.testBit k = false := testBit_false_of_shiftRight_eq_zero hm_hi (by omega)
    simp [hk, hmk]

private lemma extract160_snoc_succ {N acc m l : ℕ} (hN : N ≤ 18)
    (hm_hi : m >>> choose2Fast N = 0) :
    (((acc <<< 160) ||| m) >>> (160 * (l + 1))) &&& mask153 =
      (acc >>> (160 * l)) &&& mask153 := by
  have h153 : choose2Fast N ≤ 153 := choose2Fast_mono hN
  have hmask : (mask153 : ℕ) = 2 ^ 153 - 1 := rfl
  apply Nat.eq_of_testBit_eq; intro k
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hk : k < 153
  · rw [decide_eq_true hk, Bool.true_and, Bool.true_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_or]
    have hm0 : m.testBit (160 * (l + 1) + k) = false :=
      testBit_false_of_shiftRight_eq_zero hm_hi (by omega)
    have hsh : (acc <<< 160).testBit (160 * (l + 1) + k) = acc.testBit (160 * l + k) := by
      have hrew : 160 * (l + 1) + k = 160 + (160 * l + k) := by ring
      rw [hrew, ← Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel acc (by positivity : 0 < 2 ^ 160)]
    rw [hsh, hm0, Bool.or_false]
  · simp [hk]

def SimdTodoMats (N : ℕ) : List SimdTreeCont → Prop
  | [] => True
  | .popShared _ :: tl => SimdTodoMats N tl
  | .branchBlue rB bB mRB mBB :: tl =>
      SymMatSound N rB mRB ∧ SymMatSound N bB mBB ∧ SimdTodoMats N tl

def SimdStackInv (n N : ℕ) (parTrie nextTrie : NatTrie) (pIdx : ℕ) :
    List SimdTreeCont → ℕ → ℕ → Prop
  | [], curR, curB =>
      NodeValid n N nextTrie curR curB → ParentEntryValid n N parTrie nextTrie pIdx
  | .popShared gPack :: tl, curR, curB =>
      NodeValid n N nextTrie curR curB →
        NodeValid n N nextTrie (gRMask18 gPack) (gBMask18 gPack) ∧
        SimdStackInv n N parTrie nextTrie pIdx tl (gRMask18 gPack) (gBMask18 gPack)
  | .branchBlue rB bB _ _ :: tl, curR, curB =>
      NodeValid n N nextTrie curR curB → SimdStackInv n N parTrie nextTrie pIdx tl rB bB

lemma SimdStackInv.of_imp {n N pIdx r₁ b₁ r₂ b₂ : ℕ} {parTrie nextTrie : NatTrie}
    {todo : List SimdTreeCont}
    (himp : NodeValid n N nextTrie r₁ b₁ → NodeValid n N nextTrie r₂ b₂)
    (hs : SimdStackInv n N parTrie nextTrie pIdx todo r₂ b₂) :
    SimdStackInv n N parTrie nextTrie pIdx todo r₁ b₁ := by
  cases todo with
  | nil => exact fun h1 => hs (himp h1)
  | cons hd tl =>
      cases hd <;> exact fun h1 => hs (himp h1)

def SimdChunkStateInv (n N startPar endPar : ℕ) (parTrie sharedTrie nextTrie : NatTrie) :
    SimdChunkState → Prop
  | .waiting nextP remP shIdx nL accR accB =>
      startPar ≤ nextP ∧
      nextP + remP = endPar ∧
      (AllLeavesValid n N nextTrie nL accR accB →
        ParRangeValid n N parTrie nextTrie startPar nextP ∧
        SharedValid n N sharedTrie nextTrie shIdx)
  | .active nextP remP rM bM mR mB todo shIdx nL accR accB =>
      SymMatSound N rM mR ∧
      SymMatSound N bM mB ∧
      SimdTodoMats N todo ∧
      ∃ pIdx,
        nextP = pIdx + 1 ∧
        startPar ≤ pIdx ∧
        nextP + remP = endPar ∧
        (AllLeavesValid n N nextTrie nL accR accB →
          ParRangeValid n N parTrie nextTrie startPar pIdx ∧
          SharedValid n N sharedTrie nextTrie shIdx ∧
          SimdStackInv n N parTrie nextTrie pIdx todo rM bM)

private lemma finishLeafSimd_sound {n N startPar endPar pIdx nextP remP curR curB
    shIdx nL accR accB : ℕ}
    {parTrie sharedTrie nextTrie : NatTrie} {todo : List SimdTreeCont} {st' : SimdChunkState}
    (hnext : nextP = pIdx + 1)
    (hlo : startPar ≤ pIdx)
    (hend : nextP + remP = endPar)
    (hmats : SimdTodoMats N todo)
    (himp : AllLeavesValid n N nextTrie nL accR accB →
      ParRangeValid n N parTrie nextTrie startPar pIdx ∧
      SharedValid n N sharedTrie nextTrie shIdx ∧
      NodeValid n N nextTrie curR curB ∧
      SimdStackInv n N parTrie nextTrie pIdx todo curR curB)
    (hok : finishLeafSimd sharedTrie nextP remP todo shIdx nL accR accB = some st') :
    SimdChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st' := by
  unfold finishLeafSimd at hok
  induction todo generalizing curR curB shIdx with
  | nil =>
      change (match some (shIdx, (none : Option (Nat × Nat × Nat × Nat × List SimdTreeCont))) with
        | none => none
        | some (shIdx', none) => some (.waiting nextP remP shIdx' nL accR accB)
        | some (shIdx', some (rM', bM', mR', mB', todo')) =>
            some (.active nextP remP rM' bM' mR' mB' todo' shIdx' nL accR accB)) = some st' at hok
      injection hok with hst; subst hst
      refine ⟨by omega, hend, fun hall => ?_⟩
      obtain ⟨hpar, hsh, hcur, hstack⟩ := himp hall
      rw [hnext]
      exact ⟨hpar.snoc hlo (hstack hcur), hsh⟩
  | cons hd tl ih =>
      cases hd with
      | branchBlue rB bB mRB mBB =>
          change (match some (shIdx, some (rB, bB, mRB, mBB, tl)) with
            | none => none
            | some (shIdx', none) => some (.waiting nextP remP shIdx' nL accR accB)
            | some (shIdx', some (rM', bM', mR', mB', todo')) =>
                some (.active nextP remP rM' bM' mR' mB' todo' shIdx' nL accR accB)) = some st' at hok
          injection hok with hst; subst hst
          refine ⟨hmats.1, hmats.2.1, hmats.2.2, pIdx, hnext, hlo, hend, fun hall => ?_⟩
          obtain ⟨hpar, hsh, hcur, hstack⟩ := himp hall
          exact ⟨hpar, hsh, hstack hcur⟩
      | popShared gPack =>
          have hunw : unwindSharedSimd sharedTrie (.popShared gPack :: tl) shIdx =
              (match trieGet sharedTrie shIdx with
               | none => none
               | some shPack =>
                   match Nat.beq shPack gPack with
                   | false => none
                   | true => forceNat (shIdx + 1) fun sh' => unwindSharedSimd sharedTrie tl sh') :=
            rfl
          rw [hunw] at hok
          cases hget : trieGet sharedTrie shIdx with
          | none => rw [hget] at hok; cases hok
          | some shPack =>
              rw [hget] at hok; dsimp only at hok
              cases heq_b : Nat.beq shPack gPack with
              | false => rw [heq_b] at hok; cases hok
              | true =>
                  rw [heq_b] at hok; dsimp only at hok; rw [forceNat_eq] at hok
                  have hpeq : shPack = gPack := Nat.eq_of_beq_eq_true heq_b
                  subst hpeq
                  refine ih (curR := gRMask18 shPack) (curB := gBMask18 shPack)
                    hmats (fun hall => ?_) hok
                  obtain ⟨hpar, hsh, hcur, hstack⟩ := himp hall
                  obtain ⟨hg_val, htl⟩ := hstack hcur
                  exact ⟨hpar, hsh.snoc hget hg_val, hg_val, htl⟩

private lemma stepActiveSimd_sound {n N startPar endPar pIdx nextP remP
    rMask bMask matR matB shIdx nL accR accB w : ℕ}
    {todo : List SimdTreeCont} {parTrie sharedTrie nextTrie : NatTrie} {st' : SimdChunkState}
    (hN : N ≤ 18)
    (hnext : nextP = pIdx + 1)
    (hlo : startPar ≤ pIdx)
    (hend : nextP + remP = endPar)
    (hmatR : SymMatSound N rMask matR)
    (hmatB : SymMatSound N bMask matB)
    (hmats : SimdTodoMats N todo)
    (himp : AllLeavesValid n N nextTrie nL accR accB →
      ParRangeValid n N parTrie nextTrie startPar pIdx ∧
      SharedValid n N sharedTrie nextTrie shIdx ∧
      SimdStackInv n N parTrie nextTrie pIdx todo rMask bMask)
    (hok : stepActiveSimdSpec N (choose2Fast N) sharedTrie nextTrie
      nextP remP rMask bMask matR matB todo shIdx nL accR accB w = some st') :
    SimdChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st' := by
  unfold stepActiveSimdSpec at hok
  simp only [forceNat_eq] at hok
  set tag := w &&& 15
  cases ht0 : Nat.beq tag 0 with
  | true =>
      rw [ht0] at hok; dsimp only at hok
      set prk := w >>> 4
      cases hprk_b : natBlt prk (choose2Fast N) with
      | false => rw [hprk_b] at hok; cases hok
      | true =>
          rw [hprk_b] at hok; dsimp only at hok
          have hprk_lt : prk < choose2Fast N := natBlt_eq_true_iff.mp hprk_b
          cases hsym : trieGet pairSymTrie18 prk with
          | none => rw [hsym] at hok; cases hok
          | some symBit =>
              rw [hsym] at hok; dsimp only at hok
              cases huncol : Nat.beq ((rMask ||| bMask) &&& (1 <<< prk)) 0 with
              | false => rw [huncol] at hok; cases hok
              | true =>
                  rw [huncol] at hok; dsimp only at hok
                  injection hok with hst; subst hst
                  have hmatRR := symMatSound_or_bit hN hprk_lt hsym hmatR
                  have hmatBB := symMatSound_or_bit hN hprk_lt hsym hmatB
                  refine ⟨hmatRR, hmatB, ⟨hmatR, hmatBB, hmats⟩,
                    pIdx, hnext, hlo, hend, fun hall => ?_⟩
                  obtain ⟨hpar, hsh, hstack⟩ := himp hall
                  refine ⟨hpar, hsh, fun hLeft => ?_⟩
                  refine hstack.of_imp fun hRight G hG hfp => ?_
                  rcases respectsMasks_branch_or hN hprk_lt hG with hGR | hGB
                  · exact hLeft G hGR hfp
                  · exact hRight G hGB hfp
  | false =>
      rw [ht0] at hok; dsimp only at hok
      cases ht1 : Nat.beq tag 1 with
      | true =>
          rw [ht1] at hok; dsimp only at hok
          cases hw1 : Nat.beq w 1 with
          | false => rw [hw1] at hok; cases hok
          | true =>
              rw [hw1] at hok; dsimp only at hok
              refine finishLeafSimd_sound (curR := rMask) (curB := bMask)
                hnext hlo hend hmats (fun hall' => ?_) hok
              have hcur : NodeValid n N nextTrie rMask bMask := by
                have h0 := hall' 0 (Nat.zero_lt_succ nL)
                rwa [extract160_snoc_zero hN hmatR.1, extract160_snoc_zero hN hmatB.1] at h0
              have hall_prev : AllLeavesValid n N nextTrie nL accR accB := by
                intro l hl
                have hs := hall' (l + 1) (Nat.succ_lt_succ hl)
                rwa [extract160_snoc_succ hN hmatR.1, extract160_snoc_succ hN hmatB.1] at hs
              obtain ⟨hpar, hsh, hstack⟩ := himp hall_prev
              exact ⟨hpar, hsh, hcur, hstack⟩
      | false =>
          rw [ht1] at hok; dsimp only at hok
          cases ht5 : Nat.beq tag 5 with
          | true =>
              rw [ht5] at hok; dsimp only at hok
              set sw := (w >>> 4) &&& 1
              set srk := (w >>> 5) &&& 0xfffff
              set permPack := w >>> 25
              cases hsrk_b : natBlt srk shIdx with
              | false => rw [hsrk_b] at hok; cases hok
              | true =>
                  rw [hsrk_b] at hok; dsimp only at hok
                  cases hget_s : trieGet sharedTrie srk with
                  | none => rw [hget_s] at hok; cases hok
                  | some target =>
                      rw [hget_s] at hok; dsimp only at hok
                      cases hiso_b : checkSubIsoJoint N (choose2Fast N) matR matB
                          target sw permPack with
                      | false => rw [hiso_b] at hok; cases hok
                      | true =>
                          rw [hiso_b] at hok; dsimp only at hok
                          refine finishLeafSimd_sound (curR := rMask) (curB := bMask)
                            hnext hlo hend hmats (fun hall => ?_) hok
                          obtain ⟨hpar, hsh, hstack⟩ := himp hall
                          have ht_val := hsh srk (natBlt_eq_true_iff.mp hsrk_b) target hget_s
                          have hnv : NodeValid n N nextTrie rMask bMask := by
                            intro G hG hfp
                            obtain ⟨G', hG', hfp', hiso⟩ :=
                              checkSubIsoJoint_sound hN hG hmatR hmatB hiso_b
                            exact nodeOutcome_of_subIso (ht_val G' hG' (hfp'.trans_le hfp)) hiso
                          exact ⟨hpar, hsh, hnv, hstack⟩
          | false =>
              rw [ht5] at hok; dsimp only at hok
              cases ht6 : Nat.beq tag 6 with
              | true =>
                  rw [ht6] at hok; dsimp only at hok
                  cases hw6 : Nat.beq w 6 with
                  | false => rw [hw6] at hok; cases hok
                  | true =>
                      rw [hw6] at hok; dsimp only at hok
                      injection hok with hst; subst hst
                      set gPack := rMask ||| (bMask <<< 153)
                      have hgR : gRMask18 gPack = rMask := gRMask18_pack_eq hN hmatR.1
                      have hgB : gBMask18 gPack = bMask := gBMask18_pack_eq hN hmatR.1 hmatB.1
                      refine ⟨hmatR, hmatB, hmats, pIdx, hnext, hlo, hend, fun hall => ?_⟩
                      obtain ⟨hpar, hsh, hstack⟩ := himp hall
                      refine ⟨hpar, hsh, ?_⟩
                      change NodeValid n N nextTrie rMask bMask →
                        NodeValid n N nextTrie (gRMask18 gPack) (gBMask18 gPack) ∧
                        SimdStackInv n N parTrie nextTrie pIdx todo
                          (gRMask18 gPack) (gBMask18 gPack)
                      rw [hgR, hgB]
                      exact fun h => ⟨h, hstack⟩
              | false =>
                  rw [ht6] at hok; dsimp only at hok
                  cases ht2 : Nat.beq tag 2 with
                  | true =>
                      rw [ht2] at hok; dsimp only at hok
                      set sw := (w >>> 4) &&& 1
                      set tIdx := (w >>> 5) &&& 65535
                      set permPack := w >>> 21
                      cases hget_n : trieGet nextTrie tIdx with
                      | none => rw [hget_n] at hok; cases hok
                      | some target =>
                          rw [hget_n] at hok; dsimp only at hok
                          cases hiso_b : checkSubIsoJoint N (choose2Fast N) matR matB
                              target sw permPack with
                          | false => rw [hiso_b] at hok; cases hok
                          | true =>
                              rw [hiso_b] at hok; dsimp only at hok
                              have hnv : NodeValid n N nextTrie rMask bMask := by
                                intro G hG _
                                obtain ⟨G', hG', _, hiso⟩ :=
                                  checkSubIsoJoint_sound hN hG hmatR hmatB hiso_b
                                exact Or.inr ⟨tIdx, target, hget_n, G', hG', hiso⟩
                              refine finishLeafSimd_sound (curR := rMask) (curB := bMask)
                                hnext hlo hend hmats (fun hall => ?_) hok
                              obtain ⟨hpar, hsh, hstack⟩ := himp hall
                              exact ⟨hpar, hsh, hnv, hstack⟩
                  | false =>
                      rw [ht2] at hok; dsimp only at hok
                      cases ht3 : Nat.beq tag 3 with
                      | false => rw [ht3] at hok; cases hok
                      | true =>
                          rw [ht3] at hok; dsimp only at hok
                          cases hp17 : checkPentagon17Word N rMask bMask (w >>> 4) with
                          | false => rw [hp17] at hok; cases hok
                          | true =>
                              rw [hp17] at hok; dsimp only at hok
                              have h17 : N = 17 := by
                                unfold checkPentagon17Word at hp17
                                cases hh : (Nat.beq N 17 && Nat.beq ((w >>> 4) >>> 51) 0)
                                · rw [hh] at hp17; cases hp17
                                · rw [Bool.and_eq_true] at hh
                                  exact Nat.eq_of_beq_eq_true hh.1
                              have hnv : NodeValid n N nextTrie rMask bMask := by
                                subst h17
                                intro G hG _
                                exact Or.inl ⟨rfl, checkPentagon17Word_sound rfl hG hp17⟩
                              refine finishLeafSimd_sound (curR := rMask) (curB := bMask)
                                hnext hlo hend hmats (fun hall => ?_) hok
                              obtain ⟨hpar, hsh, hstack⟩ := himp hall
                              exact ⟨hpar, hsh, hnv, hstack⟩

private lemma stepChunkSimd_sound {n N startPar endPar w : ℕ}
    {parTrie sharedTrie nextTrie : NatTrie} {st st' : SimdChunkState}
    (hN_eq : N = n + 1) (hN : N ≤ 18)
    (hinv : SimdChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st)
    (hok : stepChunkSimdSpec N (choose2Fast n) (choose2Fast N)
      parTrie sharedTrie nextTrie w st = some st') :
    SimdChunkStateInv n N startPar endPar parTrie sharedTrie nextTrie st' := by
  cases st with
  | active nextP remP rM bM mR mB todo shIdx nL accR accB =>
      rcases hinv with ⟨hmatR, hmatB, hmats, pIdx, hnext, hlo, hend, himp⟩
      exact stepActiveSimd_sound hN hnext hlo hend hmatR hmatB hmats himp hok
  | waiting pIdx remP shIdx nL accR accB =>
      rcases hinv with ⟨hlo, hend, himp⟩
      cases remP with
      | zero => cases hok
      | succ rem' =>
          unfold stepChunkSimdSpec at hok; dsimp only at hok
          cases hget : trieGet parTrie pIdx with
          | none => rw [hget] at hok; cases hok
          | some pPack =>
              rw [hget] at hok; dsimp only at hok
              simp only [forceNat_eq] at hok
              set rM := gRMask18 pPack
              set bM := gBMask18 pPack
              cases hwf :
                  (Nat.beq (pPack >>> 306) 0 &&
                   Nat.beq (rM >>> choose2Fast n) 0 &&
                   Nat.beq (bM >>> choose2Fast n) 0 &&
                   Nat.beq (rM &&& bM) 0) with
              | false => rw [hwf] at hok; cases hok
              | true =>
                  rw [hwf] at hok; dsimp only at hok
                  simp only [Bool.and_eq_true] at hwf
                  have hr_high : rM >>> choose2Fast n = 0 := Nat.eq_of_beq_eq_true hwf.1.1.2
                  have hb_high : bM >>> choose2Fast n = 0 := Nat.eq_of_beq_eq_true hwf.1.2
                  have hcap_le : choose2Fast n ≤ choose2Fast N := choose2Fast_mono (by omega)
                  have hmatR := buildSymMat_sound hN hcap_le hr_high
                  have hmatB := buildSymMat_sound hN hcap_le hb_high
                  refine stepActiveSimd_sound (todo := []) hN rfl hlo (by omega)
                    hmatR hmatB trivial (fun hall => ?_) hok
                  obtain ⟨hpar, hsh⟩ := himp hall
                  exact ⟨hpar, hsh, fun hnv => ⟨pPack, hget, hr_high, hb_high, hnv⟩⟩

private lemma foldTreeThenSimd_sound
    (inv : SimdChunkState → Prop)
    (step : ℕ → SimdChunkState → Option SimdChunkState)
    (finish : SimdChunkState → List (List ℕ) → Bool)
    (hstep : ∀ w s s', inv s → step w s = some s' → inv s') :
    ∀ blocks s, inv s → foldTreeThenSimd step finish blocks s = true →
      ∃ sf rest, inv sf ∧ finish sf rest = true := by
  intro blocks
  induction blocks with
  | nil =>
      intro s hs hok
      exact ⟨s, [], hs, hok⟩
  | cons blk blks ih =>
      intro s hs hok
      cases blk with
      | nil =>
          exact ⟨s, blks, hs, hok⟩
      | cons w ws =>
          have hexp : foldTreeThenSimd step finish ((w :: ws) :: blks) s =
              Option.casesOn (foldStep18 step (w :: ws) s) false
                (fun st1 => foldTreeThenSimd step finish blks st1) := rfl
          rw [hexp] at hok
          cases h1 : foldStep18 step (w :: ws) s with
          | none => rw [h1] at hok; cases hok
          | some st1 =>
              rw [h1] at hok
              exact ih st1 (foldStep18_sound inv step hstep (w :: ws) s st1 hs h1) hok

theorem verifyParentChunk18Simd_sound {n startPar numPar startSh endSh : ℕ}
    {parTrie sharedTrie nextTrie : NatTrie} {allBlocks : List (List ℕ)}
    (hsh0 : SharedValid n (n + 1) sharedTrie nextTrie startSh)
    (hok : verifyParentChunk18Simd n startPar numPar startSh endSh
      parTrie sharedTrie nextTrie allBlocks = true) :
    n ≤ 17 ∧
    ParRangeValid n (n + 1) parTrie nextTrie startPar (startPar + numPar) ∧
    SharedValid n (n + 1) sharedTrie nextTrie endSh := by
  rw [verifyParentChunk18Simd_eq_fold] at hok
  cases hn_b : Nat.ble n 17 with
  | false => rw [hn_b] at hok; cases hok
  | true =>
      rw [hn_b] at hok; dsimp only at hok
      have hn17 : n ≤ 17 := natBle_eq_true_iff.mp hn_b
      have hN18 : n + 1 ≤ 18 := by omega
      have hinit : SimdChunkStateInv n (n + 1) startPar (startPar + numPar)
          parTrie sharedTrie nextTrie (.waiting startPar numPar startSh 0 0 0) :=
        ⟨le_rfl, rfl, fun _ => ⟨ParRangeValid.empty _ _ _ _ _, hsh0⟩⟩
      obtain ⟨sf, simdBlocks, hsf_inv, hsf_done⟩ :=
        foldTreeThenSimd_sound
          (SimdChunkStateInv n (n + 1) startPar (startPar + numPar) parTrie sharedTrie nextTrie)
          _ (finishChunkSimd (n * (n + 1)) (n + 1) (choose2Fast (n + 1)) (choose3Fast (n + 1)) endSh)
          (fun w _ _ hi hs => stepChunkSimd_sound rfl hN18 hi ((stepChunkSimd_eq_spec ..) ▸ hs))
          allBlocks _ hinit hok
      cases sf with
      | active _ _ _ _ _ _ _ _ _ _ _ => cases hsf_done
      | waiting nextP remP shEnd nL accR accB =>
          unfold finishChunkSimd at hsf_done
          dsimp only at hsf_done
          cases hhdr : (Nat.beq remP 0 && Nat.beq shEnd endSh) with
          | false => rw [hhdr] at hsf_done; cases hsf_done
          | true =>
              rw [hhdr] at hsf_done; dsimp only at hsf_done
              rw [Bool.and_eq_true] at hhdr
              have hrem0 : remP = 0 := Nat.eq_of_beq_eq_true hhdr.1
              have hsh_eq : shEnd = endSh := Nat.eq_of_beq_eq_true hhdr.2
              subst hrem0; subst hsh_eq
              have hall : AllLeavesValid n (n + 1) nextTrie nL accR accB := by
                intro l hl G hG hfp
                exact (verifySingleBatchSimd_sound hN18 hsf_done l hl G hG hfp).elim
              rcases hsf_inv with ⟨_, hend, himp⟩
              rw [Nat.add_zero] at hend
              subst hend
              obtain ⟨hpar, hsh_end⟩ := himp hall
              exact ⟨hn17, hpar, hsh_end⟩

/-- **Master Shard-Tree Soundness (`parentSeqVerified_sound`)**: any `ParentSeqVerified` proof
starting from `SharedValid ... sh0` yields `ParRangeValid ... s (s + c)` and `SharedValid ... sh1`. -/
theorem parentSeqVerified_sound {n s c sh0 sh1 : ℕ} {parTrie sharedTrie nextTrie : NatTrie}
    (_hn17 : n ≤ 17)
    (hseq : ParentSeqVerified n parTrie sharedTrie nextTrie s c sh0 sh1)
    (hsh0 : SharedValid n (n + 1) sharedTrie nextTrie sh0) :
    ParRangeValid n (n + 1) parTrie nextTrie s (s + c) ∧
    SharedValid n (n + 1) sharedTrie nextTrie sh1 := by
  induction hseq with
  | leaf hex =>
      rcases hex with ⟨blks, hok⟩
      obtain ⟨_, hpar, hsh1⟩ := verifyParentChunk18_sound hsh0 hok
      exact ⟨hpar, hsh1⟩
  | leafSimd hex =>
      rcases hex with ⟨blks, hok⟩
      obtain ⟨_, hpar, hsh1⟩ := verifyParentChunk18Simd_sound hsh0 hok
      exact ⟨hpar, hsh1⟩
  | join _ _ hs hc ih1 ih2 =>
      subst hs; subst hc
      obtain ⟨hpar1, hsh_mid⟩ := ih1 hsh0
      obtain ⟨hpar2, hsh2⟩ := ih2 hsh_mid
      rw [← Nat.add_assoc]
      exact ⟨hpar1.join hpar2, hsh2⟩

end StackMachineSoundness

/-! ### 3. One-Step Vertex-Extension Lifting (`level_step_sound : n → n + 1`) -/

section VertexExtensionStep

/-- Given `u : Fin (n + 1)` and `π₀ : Fin n ≃ Fin n`, construct a vertex bijection
`Φ : Fin (n + 1) ≃ Fin (n + 1)` extending `u.succAbove ∘ π₀` on `0 .. n - 1` and mapping `n` to `u`. -/
noncomputable def liftSuccAboveEquiv {n : ℕ} (u : Fin (n + 1)) (π₀ : Fin n ≃ Fin n) :
    Fin (n + 1) ≃ Fin (n + 1) := by
  let f : Fin (n + 1) → Fin (n + 1) := fun x ↦
    if hx : x.1 < n then u.succAbove (π₀ ⟨x.1, hx⟩) else u
  have hinj : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    by_cases hx : x.1 < n <;> by_cases hy : y.1 < n
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have h1 := π₀.injective (Fin.succAbove_right_injective hxy)
      have hv := congrArg (Fin.val : Fin n → ℕ) h1
      exact Fin.ext hv
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact (Fin.succAbove_ne u _ hxy).elim
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact (Fin.succAbove_ne u _ hxy.symm).elim
    · exact Fin.ext (by omega)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

lemma liftSuccAboveEquiv_apply_lt {n : ℕ} (u : Fin (n + 1)) (π₀ : Fin n ≃ Fin n)
    (x : Fin (n + 1)) (hx : x.1 < n) :
    liftSuccAboveEquiv u π₀ x = u.succAbove (π₀ ⟨x.1, hx⟩) := by
  change (if h : x.1 < n then u.succAbove (π₀ ⟨x.1, h⟩) else u) = _
  simp only [hx, ↓reduceDIte]

/-- **One-Step Level Lifting (`n → n + 1`)**:
If level `n` (`0 ≤ n ≤ 17`) is verified (`ParentSeqVerified n parTrie sharedTrie nextTrie 0 parCount 0 endSh`)
with `checkTrieSupportLt parTrie 0 1 parCount = true`, and `G : SimpleGraph (Fin (n + 1))` satisfies
`fpack G ≤ n(n + 1)/4` and has a vertex `u` whose deletion `deleteVertex G u` (or its complement)
embeds into some entry of `parTrie`, then `NodeOutcome (n + 1) nextTrie G` holds! -/
theorem level_step_sound {n parCount endSh : ℕ} {parTrie sharedTrie nextTrie : NatTrie}
    {G : SimpleGraph (Fin (n + 1))} {u : Fin (n + 1)}
    (hn17 : n ≤ 17)
    (hseq : ParentSeqVerified n parTrie sharedTrie nextTrie 0 parCount 0 endSh)
    (hsupp : checkTrieSupportLt parTrie 0 1 parCount = true)
    (hfpack : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    (hdel : ∃ pIdx target,
      trieGet parTrie pIdx = some target ∧
      ∃ H₀ : SimpleGraph (Fin n),
        RespectsMasks (gRMask18 target) (gBMask18 target) H₀ ∧
        ((∃ π₀ : Fin n ≃ Fin n, ∀ x y : Fin n, H₀.Adj x y ↔ (deleteVertex G u).Adj (π₀ x) (π₀ y)) ∨
         (∃ π₀ : Fin n ≃ Fin n, ∀ x y : Fin n, H₀.Adj x y ↔ (deleteVertex G u)ᶜ.Adj (π₀ x) (π₀ y)))) :
    NodeOutcome (n + 1) nextTrie G := by
  obtain ⟨hpar_all, _⟩ := parentSeqVerified_sound hn17 hseq (SharedValid.zero _ _ _ _)
  obtain ⟨pIdx, target, hget, H₀, hH₀_masks, hiso₀⟩ := hdel
  have hpIdx_lt : pIdx < parCount :=
    checkTrieSupportLt_sound hsupp ((trieGet_eq_get? parTrie pIdx).symm.trans hget)
  obtain ⟨pPack, hget', hr_high, hb_high, hnv⟩ :=
    hpar_all pIdx (Nat.zero_le _) (by simpa using hpIdx_lt)
  rw [hget] at hget'
  injection hget' with htp; subst htp
  rcases hiso₀ with ⟨π₀, hπ₀⟩ | ⟨π₀, hπ₀c⟩
  · let Φ := liftSuccAboveEquiv u π₀
    let G' : SimpleGraph (Fin (n + 1)) := G.comap Φ
    have hG'_masks : RespectsMasks (gRMask18 target) (gBMask18 target) G' := by
      refine ⟨fun x y hxy hr ↦ ?_, fun x y hxy hb ↦ ?_⟩
      · have hy_lt : y.1 < n := by
          by_contra hge
          have hge_rk : choose2Fast n ≤ pairRankOrd x.1 y.1 := by
            have := choose2Fast_mono (show n ≤ y.1 by omega)
            rw [pairRankOrd_eq]; omega
          rw [testBit_false_of_shiftRight_eq_zero hr_high hge_rk] at hr
          cases hr
        have hx_lt : x.1 < n := lt_trans hxy hy_lt
        have hadj₀ := hH₀_masks.1 ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩ hxy hr
        have hdel_adj := (hπ₀ ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩).mp hadj₀
        change G.Adj (Φ x) (Φ y)
        rw [liftSuccAboveEquiv_apply_lt u π₀ x hx_lt, liftSuccAboveEquiv_apply_lt u π₀ y hy_lt]
        exact hdel_adj
      · have hy_lt : y.1 < n := by
          by_contra hge
          have hge_rk : choose2Fast n ≤ pairRankOrd x.1 y.1 := by
            have := choose2Fast_mono (show n ≤ y.1 by omega)
            rw [pairRankOrd_eq]; omega
          rw [testBit_false_of_shiftRight_eq_zero hb_high hge_rk] at hb
          cases hb
        have hx_lt : x.1 < n := lt_trans hxy hy_lt
        have hnadj₀ := hH₀_masks.2 ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩ hxy hb
        change ¬ G.Adj (Φ x) (Φ y)
        rw [liftSuccAboveEquiv_apply_lt u π₀ x hx_lt, liftSuccAboveEquiv_apply_lt u π₀ y hy_lt]
        exact fun hadj ↦ hnadj₀ ((hπ₀ ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩).mpr hadj)
    have hfp' : fpack G' ≤ (n : ℝ) * ((n : ℝ) + 1) / 4 := by
      rw [fpack_comap_equiv]; exact hfpack
    exact nodeOutcome_of_subIso (hnv G' hG'_masks hfp') (Or.inl ⟨Φ, fun _ _ ↦ Iff.rfl⟩)
  · let Φ := liftSuccAboveEquiv u π₀
    let G' : SimpleGraph (Fin (n + 1)) := Gᶜ.comap Φ
    have hG'_masks : RespectsMasks (gRMask18 target) (gBMask18 target) G' := by
      refine ⟨fun x y hxy hr ↦ ?_, fun x y hxy hb ↦ ?_⟩
      · have hy_lt : y.1 < n := by
          by_contra hge
          have hge_rk : choose2Fast n ≤ pairRankOrd x.1 y.1 := by
            have := choose2Fast_mono (show n ≤ y.1 by omega)
            rw [pairRankOrd_eq]; omega
          rw [testBit_false_of_shiftRight_eq_zero hr_high hge_rk] at hr
          cases hr
        have hx_lt : x.1 < n := lt_trans hxy hy_lt
        have hadj₀ := hH₀_masks.1 ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩ hxy hr
        have hdel_cadj := (hπ₀c ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩).mp hadj₀
        rw [← deleteVertex_compl] at hdel_cadj
        change Gᶜ.Adj (Φ x) (Φ y)
        rw [liftSuccAboveEquiv_apply_lt u π₀ x hx_lt, liftSuccAboveEquiv_apply_lt u π₀ y hy_lt]
        exact hdel_cadj
      · have hy_lt : y.1 < n := by
          by_contra hge
          have hge_rk : choose2Fast n ≤ pairRankOrd x.1 y.1 := by
            have := choose2Fast_mono (show n ≤ y.1 by omega)
            rw [pairRankOrd_eq]; omega
          rw [testBit_false_of_shiftRight_eq_zero hb_high hge_rk] at hb
          cases hb
        have hx_lt : x.1 < n := lt_trans hxy hy_lt
        have hnadj₀ := hH₀_masks.2 ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩ hxy hb
        change ¬ Gᶜ.Adj (Φ x) (Φ y)
        rw [liftSuccAboveEquiv_apply_lt u π₀ x hx_lt, liftSuccAboveEquiv_apply_lt u π₀ y hy_lt]
        intro hcadj
        have hdel_cadj : (deleteVertex G u)ᶜ.Adj (π₀ ⟨x.1, hx_lt⟩) (π₀ ⟨y.1, hy_lt⟩) := by
          rw [← deleteVertex_compl]; exact hcadj
        exact hnadj₀ ((hπ₀c ⟨x.1, hx_lt⟩ ⟨y.1, hy_lt⟩).mpr hdel_cadj)
    have hfp' : fpack G' ≤ (n : ℝ) * ((n : ℝ) + 1) / 4 := by
      rw [fpack_comap_equiv, fpack_compl]; exact hfpack
    exact nodeOutcome_of_subIso (hnv G' hG'_masks hfp') (Or.inr ⟨Φ, fun _ _ ↦ Iff.rfl⟩)

end VertexExtensionStep

end Erdos76
