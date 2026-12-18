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

/-- Submit `theorem <id> : ∃ ws : List Nat, foldStep18 <step> ws <st0> = some <st1>` directly to
Lean's pure C++ kernel (`addDecl` under `withExporting true`), keeping the `ws` witness list inside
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
    let w ← elabTerm wsStx (some listNatTy)
    synthesizeSyntheticMVarsNoPostponing
    pure (← instantiateMVars s, ← instantiateMVars a, ← instantiateMVars b, ← instantiateMVars w)
  let declName := (← getCurrNamespace) ++ id.getId
  let someSt1 := mkApp2 (Lean.mkConst ``Option.some [0]) stateTy st1E
  let lhsBVar := mkApp4 (Lean.mkConst ``foldStep18) stateTy stepE (Lean.mkBVar 0) st0E
  let predLam := Lean.mkLambda `ws .default listNatTy
    (mkApp3 (Lean.mkConst ``Eq [1]) optStateTy lhsBVar someSt1)
  let exType := mkApp2 (Lean.mkConst ``Exists [1]) listNatTy predLam
  let reflSome := mkApp2 (Lean.mkConst ``Eq.refl [1]) optStateTy someSt1
  let exVal := mkApp4 (Lean.mkConst ``Exists.intro [1]) listNatTy predLam wsE reflSome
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
  unfold verifyParentChunk18Simd
  rw [hn]
  dsimp only
  rw [forceNat_eq, hn12, forceNat_eq, hN, forceNat_eq, hcap, forceNat_eq, hmp, forceNat_eq, hmt]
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
