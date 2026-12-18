module

public import Lean
public meta import Lean
public import Erdos76.Lemma2RangeProps

/-!
# Stateless Mid-Tree `SimdChunkState` Slicing for Bounded Per-Declaration WHNF Caches

Splits high-isomorphism `Lemma 2` parent trees (`uw ≥ 350`) into stateless `SimdChunkState`
transitions (`∃ ws : List Nat, foldStep18 step ws st_i = some st_{i+1}`) chained into
`ParentSeqVerified` via `ParentSeqVerified.leafSimd`, keeping all witness word lists inside
`.olean.private` with zero axioms (`#print axioms` = `[]`) and zero changes to `Lemma2Checker`
or `Lemma2RangeProps`.
-/

@[expose] public section

namespace Erdos76.Lemma2Checker

open Lean Elab Command Term Meta
open Erdos76.CertStream

def fastSliceStart : SimdChunkState → FastChunkState
  | .waiting p rem sh _ _ _ => .waiting p rem sh 0 [] []
  | .active p rem rM bM mR mB todo sh _ _ _ => .active p rem rM bM mR mB todo sh 0 [] []

def simdNLeaves : SimdChunkState → Nat
  | .waiting _ _ _ nL _ _ => nL
  | .active _ _ _ _ _ _ _ _ nL _ _ => nL

def simdAccR : SimdChunkState → Nat
  | .waiting _ _ _ _ accR _ => accR
  | .active _ _ _ _ _ _ _ _ _ accR _ => accR

def simdAccB : SimdChunkState → Nat
  | .waiting _ _ _ _ _ accB => accB
  | .active _ _ _ _ _ _ _ _ _ _ accB => accB

noncomputable def fastSliceEnd (nL0 accR0 accB0 : Nat) : FastChunkState → SimdChunkState
  | .waiting p rem sh dL lR lB =>
      forceNat (nL0 + dL) fun nL1 =>
      forceNat (160 * dL) fun shL =>
      forceNat ((accR0 <<< shL) ||| packLeaves160 lR) fun accR1 =>
      forceNat ((accB0 <<< shL) ||| packLeaves160 lB) fun accB1 =>
      .waiting p rem sh nL1 accR1 accB1
  | .active p rem rM bM mR mB todo sh dL lR lB =>
      forceNat (nL0 + dL) fun nL1 =>
      forceNat (160 * dL) fun shL =>
      forceNat ((accR0 <<< shL) ||| packLeaves160 lR) fun accR1 =>
      forceNat ((accB0 <<< shL) ||| packLeaves160 lB) fun accB1 =>
      .active p rem rM bM mR mB todo sh nL1 accR1 accB1

noncomputable def fastSliceRun (N parPairCap maxPairRk : Nat)
    (parTrie sharedTrie nextTrie : NatTrie) (ws : List Nat) (st0 : SimdChunkState) :
    Option SimdChunkState :=
  match foldStep18 (stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie) ws (fastSliceStart st0) with
  | none => none
  | some stF => some (fastSliceEnd (simdNLeaves st0) (simdAccR st0) (simdAccB st0) stF)

def fastToSimdOffset (nL0 accR0 accB0 : Nat) : FastChunkState → SimdChunkState
  | .waiting p rem sh dL lR lB =>
      .waiting p rem sh (nL0 + dL)
        ((accR0 <<< (160 * dL)) ||| packSeq 160 lR)
        ((accB0 <<< (160 * dL)) ||| packSeq 160 lB)
  | .active p rem rM bM mR mB todo sh dL lR lB =>
      .active p rem rM bM mR mB todo sh (nL0 + dL)
        ((accR0 <<< (160 * dL)) ||| packSeq 160 lR)
        ((accB0 <<< (160 * dL)) ||| packSeq 160 lB)

private theorem shift160_offset_push (acc0 dL : Nat) (xs : List Nat) (m : Nat) :
    (acc0 <<< (160 * (dL + 1))) ||| packSeq 160 (m :: xs) =
      (((acc0 <<< (160 * dL)) ||| packSeq 160 xs) <<< 160) ||| m := by
  change (acc0 <<< (160 * (dL + 1))) ||| ((packSeq 160 xs <<< 160) ||| m) =
    (((acc0 <<< (160 * dL)) ||| packSeq 160 xs) <<< 160) ||| m
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h160 : k ≥ 160
  · by_cases htot : k ≥ 160 * (dL + 1)
    · have hsub_ge : k - 160 ≥ 160 * dL := by omega
      have hsub_eq : k - 160 * (dL + 1) = k - 160 - 160 * dL := by omega
      simp [h160, htot, hsub_ge, hsub_eq, Bool.or_assoc]
    · have hsub_not : ¬ (k - 160 ≥ 160 * dL) := by omega
      simp [h160, htot, hsub_not]
  · have htot : ¬ (k ≥ 160 * (dL + 1)) := by omega
    simp [h160, htot]

private theorem finishLeafV3_offset_sim (nL0 accR0 accB0 : Nat) (sharedTrie : NatTrie)
    (nextP remP : Nat) (todo : List SimdTreeCont) (shIdx dL : Nat) (lR lB : List Nat) :
    Option.map (fastToSimdOffset nL0 accR0 accB0)
        (finishLeafV3 sharedTrie nextP remP todo shIdx dL lR lB) =
      finishLeafSimdV4 sharedTrie nextP remP todo shIdx (nL0 + dL)
        ((accR0 <<< (160 * dL)) ||| packSeq 160 lR)
        ((accB0 <<< (160 * dL)) ||| packSeq 160 lB) := by
  unfold finishLeafV3 finishLeafSimdV4
  cases unwindSharedV3 sharedTrie todo shIdx <;> rfl

private theorem stepActiveV3_offset_sim (nL0 accR0 accB0 N maxPairRk : Nat)
    (sharedTrie nextTrie : NatTrie) (nextP remP rMask bMask matR matB : Nat)
    (todo : List SimdTreeCont) (shIdx dL : Nat) (lR lB : List Nat) (w : Nat) :
    Option.map (fastToSimdOffset nL0 accR0 accB0)
        (stepActiveV3 N maxPairRk sharedTrie nextTrie nextP remP rMask bMask matR matB todo shIdx dL lR lB w) =
      stepActiveSimd N maxPairRk sharedTrie nextTrie nextP remP rMask bMask matR matB todo shIdx
        (nL0 + dL) ((accR0 <<< (160 * dL)) ||| packSeq 160 lR)
        ((accB0 <<< (160 * dL)) ||| packSeq 160 lB) w := by
  unfold stepActiveV3 stepActiveSimd
  simp only [forceNat_eq]
  cases Nat.beq (w &&& 15) 0
  · dsimp only
    cases Nat.beq (w &&& 15) 1
    · dsimp only
      cases Nat.beq (w &&& 15) 5
      · dsimp only
        cases Nat.beq (w &&& 15) 6
        · dsimp only
          cases Nat.beq (w &&& 15) 2
          · dsimp only
            cases Nat.beq (w &&& 15) 3
            · rfl
            · dsimp only
              cases checkPentagon17Word N rMask bMask (w >>> 4)
              · rfl
              · exact finishLeafV3_offset_sim ..
          · dsimp only
            cases trieGetFast nextTrie ((w >>> 5) &&& 65535)
            · rfl
            · dsimp only
              cases checkSubIsoV4 N maxPairRk matR matB _ ((w >>> 4) &&& 1) (w >>> 21)
              · rfl
              · exact finishLeafV3_offset_sim ..
        · dsimp only
          cases Nat.beq w 6 <;> rfl
      · dsimp only
        cases natBlt ((w >>> 5) &&& 0xfffff) shIdx
        · rfl
        · dsimp only
          cases trieGetFast sharedTrie ((w >>> 5) &&& 0xfffff)
          · rfl
          · dsimp only
            cases checkSubIsoV4 N maxPairRk matR matB _ ((w >>> 4) &&& 1) (w >>> 25)
            · rfl
            · exact finishLeafV3_offset_sim ..
    · dsimp only
      cases Nat.beq w 1
      · rfl
      · dsimp only
        rw [finishLeafV3_offset_sim]
        change finishLeafSimdV4 sharedTrie nextP remP todo shIdx (nL0 + (dL + 1))
            ((accR0 <<< (160 * (dL + 1))) ||| packSeq 160 (rMask :: lR))
            ((accB0 <<< (160 * (dL + 1))) ||| packSeq 160 (bMask :: lB)) =
          finishLeafSimdV4 sharedTrie nextP remP todo shIdx ((nL0 + dL) + 1)
            ((((accR0 <<< (160 * dL)) ||| packSeq 160 lR) <<< 160) ||| rMask)
            ((((accB0 <<< (160 * dL)) ||| packSeq 160 lB) <<< 160) ||| bMask)
        rw [Nat.add_assoc, shift160_offset_push, shift160_offset_push]
  · dsimp only
    cases natBlt (w >>> 4) maxPairRk
    · rfl
    · dsimp only
      cases trieGetFast pairSymTrie18 (w >>> 4)
      · rfl
      · dsimp only
        cases Nat.beq ((rMask ||| bMask) &&& (1 <<< (w >>> 4))) 0 <;> rfl

private theorem stepChunkV3_offset_sim (nL0 accR0 accB0 N parPairCap maxPairRk : Nat)
    (parTrie sharedTrie nextTrie : NatTrie) (w : Nat) (st : FastChunkState) :
    Option.map (fastToSimdOffset nL0 accR0 accB0)
        (stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie w st) =
      stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie w
        (fastToSimdOffset nL0 accR0 accB0 st) := by
  cases st with
  | active => exact stepActiveV3_offset_sim ..
  | waiting pIdx remP shIdx dL lR lB =>
      cases remP with
      | zero => rfl
      | succ rem1 =>
          unfold stepChunkV3 stepChunkSimd
          dsimp only [fastToSimdOffset]
          cases trieGetFast parTrie pIdx
          · rfl
          · dsimp only
            simp only [forceNat_eq]
            cases (Nat.beq (_ >>> 306) 0 &&
                   Nat.beq (gRMask18 _ >>> parPairCap) 0 &&
                   Nat.beq (gBMask18 _ >>> parPairCap) 0 &&
                   Nat.beq (gRMask18 _ &&& gBMask18 _) 0)
            · rfl
            · exact stepActiveV3_offset_sim ..

private theorem foldStep18_offset_sim (nL0 accR0 accB0 N parPairCap maxPairRk : Nat)
    (parTrie sharedTrie nextTrie : NatTrie) (ws : List Nat) :
    ∀ st : FastChunkState,
      Option.map (fastToSimdOffset nL0 accR0 accB0)
          (foldStep18 (stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie) ws st) =
        foldStep18 (stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie) ws
          (fastToSimdOffset nL0 accR0 accB0 st) := by
  induction ws with
  | nil => intro st; rfl
  | cons w rest ih =>
      intro st
      have h1 : foldStep18 (stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie) (w :: rest) st =
          Option.casesOn (stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie w st) none
            (foldStep18 (stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie) rest) := rfl
      have h2 : foldStep18 (stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie) (w :: rest)
            (fastToSimdOffset nL0 accR0 accB0 st) =
          Option.casesOn (stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie w
            (fastToSimdOffset nL0 accR0 accB0 st)) none
            (foldStep18 (stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie) rest) := rfl
      rw [h1, h2, ← stepChunkV3_offset_sim nL0 accR0 accB0 N parPairCap maxPairRk parTrie sharedTrie nextTrie w st]
      cases stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie w st with
      | none => rfl
      | some st1 => exact ih st1

private theorem fastSliceEnd_eq_offset (nL0 accR0 accB0 : Nat) (st : FastChunkState) :
    fastSliceEnd nL0 accR0 accB0 st = fastToSimdOffset nL0 accR0 accB0 st := by
  cases st <;>
    (unfold fastSliceEnd fastToSimdOffset; simp only [forceNat_eq, packLeaves160_eq])

private theorem fastToSimdOffset_start (st0 : SimdChunkState) :
    fastToSimdOffset (simdNLeaves st0) (simdAccR st0) (simdAccB st0) (fastSliceStart st0) = st0 := by
  cases st0 <;>
    (dsimp [fastToSimdOffset, fastSliceStart, simdNLeaves, simdAccR, simdAccB, packSeq]; simp)

theorem fastSliceRun_eq (N cap mp : Nat) (par sh nxt : NatTrie)
    (ws : List Nat) (st0 : SimdChunkState) :
    fastSliceRun N cap mp par sh nxt ws st0 =
      foldStep18 (stepChunkSimd N cap mp par sh nxt) ws st0 := by
  unfold fastSliceRun
  have hsim := foldStep18_offset_sim (simdNLeaves st0) (simdAccR st0) (simdAccB st0)
    N cap mp par sh nxt ws (fastSliceStart st0)
  rw [fastToSimdOffset_start st0] at hsim
  rw [← hsim]
  cases foldStep18 (stepChunkV3 N cap mp par sh nxt) ws (fastSliceStart st0) with
  | none => rfl
  | some stF =>
      dsimp only [Option.map]
      rw [fastSliceEnd_eq_offset]

theorem exists_slice_of_fast (N cap mp : Nat) (par sh nxt : NatTrie)
    (ws0 : List Nat) (st0 st1 : SimdChunkState)
    (h : fastSliceRun N cap mp par sh nxt ws0 st0 = some st1) :
    ∃ ws : List Nat, foldStep18 (stepChunkSimd N cap mp par sh nxt) ws st0 = some st1 :=
  ⟨ws0, (fastSliceRun_eq N cap mp par sh nxt ws0 st0).symm.trans h⟩

/-- Submit `theorem <id> : ∃ ws : List Nat, foldStep18 <step> ws <st0> = some <st1>` directly to
Lean's pure C++ kernel (`addDecl` under `withExporting true`), executing `fastSliceRun` (`stepChunkV3`
+ single `O(L log L)` `packLeaves160`) via `exists_slice_of_fast` while keeping `ws` inside
`.olean.private` with `#print axioms` = `[]`. -/
elab "kernel_exists_slice_eq " id:ident " : " stepStx:term " | " st0Stx:term " => " st1Stx:term " := " wsStx:term : command => do
  let natTy := Lean.mkConst ``Nat
  let listNatTy := mkApp (Lean.mkConst ``List [0]) natTy
  let stateTy := Lean.mkConst ``SimdChunkState
  let optStateTy := mkApp (Lean.mkConst ``Option [0]) stateTy
  let stepTy := Lean.mkForall `_ .default natTy (Lean.mkForall `_ .default stateTy optStateTy)
  let (stepE, st0E, st1E, wsE) ← liftTermElabM do
    let s ← elabTerm stepStx (some stepTy)
    let a ← elabTerm st0Stx (some stateTy)
    let b ← elabTerm st1Stx (some stateTy)
    let w ← match wsStx with
      | `(Erdos76.ZHex.zhex_list $_) | `((Erdos76.ZHex.zhex_list $_)) => elabTerm wsStx none
      | _ => elabTerm wsStx (some listNatTy)
    synthesizeSyntheticMVarsNoPostponing
    let w' ← if w.hasMVar then instantiateMVars w else pure w
    pure (← instantiateMVars s, ← instantiateMVars a, ← instantiateMVars b, w')
  let declName := (← getCurrNamespace) ++ id.getId
  let someSt1 := mkApp2 (Lean.mkConst ``Option.some [0]) stateTy st1E
  let lhsBVar := mkApp4 (Lean.mkConst ``foldStep18) stateTy stepE (Lean.mkBVar 0) st0E
  let predLam := Lean.mkLambda `ws .default listNatTy
    (mkApp3 (Lean.mkConst ``Eq [1]) optStateTy lhsBVar someSt1)
  let exType := mkApp2 (Lean.mkConst ``Exists [1]) listNatTy predLam
  let reflSome := mkApp2 (Lean.mkConst ``Eq.refl [1]) optStateTy someSt1
  let exVal :=
    if stepE.isAppOfArity ``stepChunkSimd 6 then
      let args := stepE.getAppArgs
      mkAppN (Lean.mkConst ``exists_slice_of_fast)
        #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, wsE, st0E, st1E, reflSome]
    else
      mkApp4 (Lean.mkConst ``Exists.intro [1]) listNatTy predLam wsE reflSome
  liftCoreM <| withExporting (isExporting := true) do
    addDecl (.thmDecl {
      name := declName
      levelParams := []
      type := exType
      value := exVal
    })

/-- Existential witness-erased predicate asserting that `foldTreeThenSimd step finish` succeeds
starting from intermediate state `st`. -/
def SimdTreeVerified (step : Nat → SimdChunkState → Option SimdChunkState)
    (finish : SimdChunkState → List (List Nat) → Bool)
    (st : SimdChunkState) : Prop :=
  ∃ blks : List (List Nat), foldTreeThenSimd step finish blks st = true

theorem simdTreeVerified_finish {step : Nat → SimdChunkState → Option SimdChunkState}
    {finish : SimdChunkState → List (List Nat) → Bool} {st : SimdChunkState}
    (hfin : ∃ simdBlks : List (List Nat), finish st simdBlks = true) :
    SimdTreeVerified step finish st :=
  match hfin with
  | ⟨simdBlks, h⟩ => ⟨[] :: simdBlks, h⟩

theorem simdTreeVerified_step {step : Nat → SimdChunkState → Option SimdChunkState}
    {finish : SimdChunkState → List (List Nat) → Bool} {st0 st1 : SimdChunkState}
    (hstep : ∃ ws : List Nat, foldStep18 step ws st0 = some st1)
    (hnext : SimdTreeVerified step finish st1) :
    SimdTreeVerified step finish st0 := by
  rcases hstep with ⟨ws, hws⟩
  rcases hnext with ⟨rest, hrest⟩
  cases ws with
  | nil =>
      change some st0 = some st1 at hws
      injection hws with heq
      exact ⟨rest, heq ▸ hrest⟩
  | cons w ws' =>
      refine ⟨(w :: ws') :: rest, ?_⟩
      change Option.casesOn (foldStep18 step (w :: ws') st0) false
        (foldTreeThenSimd step finish rest) = true
      rw [hws]
      exact hrest

theorem verifyParentChunk18Simd_of_slice
    (n startPar numPar startSh endSh n12 N parPairCap maxPairRk maxTriRk : Nat)
    (parTrie sharedTrie nextTrie : NatTrie)
    (hchain : SimdTreeVerified
      (stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie)
      (finishChunkSimd n12 N maxPairRk maxTriRk endSh)
      (.waiting startPar numPar startSh 0 0 0))
    (hn : Nat.ble n 17 = true := by rfl)
    (hn12 : n * (n + 1) = n12 := by rfl)
    (hN : n + 1 = N := by rfl)
    (hcap : choose2Fast n = parPairCap := by rfl)
    (hmp : choose2Fast N = maxPairRk := by rfl)
    (hmt : choose3Fast N = maxTriRk := by rfl) :
    ∃ blks : List (List Nat),
      verifyParentChunk18Simd n startPar numPar startSh endSh parTrie sharedTrie nextTrie blks = true := by
  rcases hchain with ⟨blks, hblks⟩
  refine ⟨blks, ?_⟩
  rw [verifyParentChunk18Simd_eq_fold, hn]
  dsimp only
  rw [hn12, hN, hcap, hmp, hmt]
  exact hblks

theorem parentSeqVerified_of_slice
    (n startPar numPar startSh endSh n12 N parPairCap maxPairRk maxTriRk : Nat)
    (parTrie sharedTrie nextTrie : NatTrie)
    (hchain : SimdTreeVerified
      (stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie)
      (finishChunkSimd n12 N maxPairRk maxTriRk endSh)
      (.waiting startPar numPar startSh 0 0 0))
    (hn : Nat.ble n 17 = true := by rfl)
    (hn12 : n * (n + 1) = n12 := by rfl)
    (hN : n + 1 = N := by rfl)
    (hcap : choose2Fast n = parPairCap := by rfl)
    (hmp : choose2Fast N = maxPairRk := by rfl)
    (hmt : choose3Fast N = maxTriRk := by rfl) :
    ParentSeqVerified n parTrie sharedTrie nextTrie startPar numPar startSh endSh :=
  ParentSeqVerified.leafSimd
    (verifyParentChunk18Simd_of_slice n startPar numPar startSh endSh
      n12 N parPairCap maxPairRk maxTriRk parTrie sharedTrie nextTrie
      hchain hn hn12 hN hcap hmp hmt)

end Erdos76.Lemma2Checker
