module

public import Lean
public meta import Lean

/-!
# Zero-Run-Compressed Hex Literal Elaborators (`Lean 4.36.0`)

Elaboration-time decoders that expand zero-run-compressed ASCII hex strings directly into raw kernel
`Expr.lit (.natVal n)` literals and `List Nat` / `List (List Nat)` constructor chains (`0` axioms,
`0` `native_decide`, bit-for-bit identical kernel `Expr`s to `rn`, `raw_nat_list`, and
`raw_nat_blocks`).

Encoding alphabet:
- `'0'..'9'`, `'a'..'f'`: literal 4-bit hex nibble (`0..15`)
- `'G'..'V'`: base-16 digit (`0..15`) of a consecutive `'0'`-nibble run length `z ≥ 2`
- `','`: separator between `Nat` elements in a `List Nat`
- `';'`: separator between inner `List Nat` blocks in a `List (List Nat)`
- `'!'`: empty inner block `([] : List Nat)` inside `zhex_blocks`
-/

@[expose] public meta section

namespace Erdos76.ZHex

open Lean Elab Term

@[inline] def hexNibVal (b : UInt8) : Nat :=
  if b ≤ 57 then (b - 48).toNat else (b - 87).toNat

partial def limbsToNat (limbs : Array UInt64) (lo hi : Nat) : Nat :=
  let len := hi - lo
  if len == 0 then
    0
  else if len == 1 then
    (limbs[lo]!).toNat
  else
    let half := len >>> 1
    let mid := lo + half
    let loNat := limbsToNat limbs lo mid
    let hiNat := limbsToNat limbs mid hi
    if hiNat == 0 then
      loNat
    else
      (hiNat <<< (half <<< 6)) ||| loNat

def decodeZHexSlice (bs : ByteArray) (start stop : Nat) : Nat := Id.run do
  -- Pass 1: compute total nibble count L
  let mut L : Nat := 0
  let mut zrun : Nat := 0
  let mut i : Nat := start
  while i < stop do
    let b := bs.get! i
    if b ≥ 71 && b ≤ 86 then
      zrun := (zrun <<< 4) + (b - 71).toNat
    else
      if zrun > 0 then
        L := L + zrun
        zrun := 0
      L := L + 1
    i := i + 1
  if zrun > 0 then
    L := L + zrun
  if L == 0 then
    return 0
  let numLimbs := (L + 15) >>> 4
  let mut limbs := Array.replicate numLimbs (0 : UInt64)
  -- Pass 2: populate non-zero nibbles in O(non-zero nibbles)
  let mut k : Nat := 0
  zrun := 0
  i := start
  while i < stop do
    let b := bs.get! i
    if b ≥ 71 && b ≤ 86 then
      zrun := (zrun <<< 4) + (b - 71).toNat
    else
      if zrun > 0 then
        k := k + zrun
        zrun := 0
      let nib := hexNibVal b
      if nib != 0 then
        let le := L - 1 - k
        let limbIdx := le >>> 4
        let bitShift := ((le &&& 15) <<< 2).toUInt64
        let cur := limbs[limbIdx]!
        limbs := limbs.set! limbIdx (cur ||| (nib.toUInt64 <<< bitShift))
      k := k + 1
    i := i + 1
  return limbsToNat limbs 0 numLimbs

def buildNatListExpr (bs : ByteArray) (start stop : Nat) (nilE consC : Expr) : Expr := Id.run do
  if start ≥ stop then
    return nilE
  if stop - start == 1 && bs.get! start == 33 then
    return nilE
  let mut ranges : Array (Nat × Nat) := #[]
  let mut segStart := start
  let mut i := start
  while i < stop do
    if bs.get! i == 44 then
      ranges := ranges.push (segStart, i)
      segStart := i + 1
    i := i + 1
  ranges := ranges.push (segStart, stop)
  let mut acc := nilE
  let mut idx := ranges.size
  while idx > 0 do
    idx := idx - 1
    let (a, b) := ranges[idx]!
    let n := decodeZHexSlice bs a b
    acc := mkApp2 consC (mkNatLit n) acc
  return acc

def buildNatBlocksExpr (bs : ByteArray) : Expr := Id.run do
  let natTy := Lean.mkConst ``Nat
  let listNatTy := mkApp (Lean.mkConst ``List [0]) natTy
  let nilInner := mkApp (Lean.mkConst ``List.nil [0]) natTy
  let consInner := mkApp (Lean.mkConst ``List.cons [0]) natTy
  let nilOuter := mkApp (Lean.mkConst ``List.nil [0]) listNatTy
  let consOuter := mkApp (Lean.mkConst ``List.cons [0]) listNatTy
  let sz := bs.size
  if sz == 0 then
    return nilOuter
  let mut blkRanges : Array (Nat × Nat) := #[]
  let mut blkStart : Nat := 0
  let mut i : Nat := 0
  while i < sz do
    if bs.get! i == 59 then
      blkRanges := blkRanges.push (blkStart, i)
      blkStart := i + 1
    i := i + 1
  blkRanges := blkRanges.push (blkStart, sz)
  let mut outerAcc := nilOuter
  let mut bi := blkRanges.size
  while bi > 0 do
    bi := bi - 1
    let (a, b) := blkRanges[bi]!
    let innerE := buildNatListExpr bs a b nilInner consInner
    outerAcc := mkApp2 consOuter innerE outerAcc
  return outerAcc

elab "zrn " s:str : term => do
  let bs := s.getString.toUTF8
  return mkNatLit (decodeZHexSlice bs 0 bs.size)

elab "zhex_list " s:str : term => do
  let bs := s.getString.toUTF8
  let natTy := Lean.mkConst ``Nat
  let nilE := mkApp (Lean.mkConst ``List.nil [0]) natTy
  let consC := mkApp (Lean.mkConst ``List.cons [0]) natTy
  return buildNatListExpr bs 0 bs.size nilE consC

elab "zhex_blocks " s:str : term => do
  let bs := s.getString.toUTF8
  return buildNatBlocksExpr bs

end Erdos76.ZHex
