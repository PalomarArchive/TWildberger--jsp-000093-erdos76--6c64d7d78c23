module

public import Erdos76.ByteStream

/-!
# Zero-`native_decide` Pure-Kernel Lemma 1 (`arXiv:2008.05313` Lemma 2.5) Verifier (`Lean 4.36.0`)

Direct `List Nat` word-record, single-`Nat`-packed, `forceNat`-strict, division-free, pure-`Bool`
verifier (`#print axioms` = `[]`) for the 22 Case-1/Case-2 compressed base-case families
(`7 ≤ n ≤ 13`, `72,704` integer primal LP certificates + `1,066,419` Shared Active Missing-Edge
Transition DAG steps across `r = 0 .. 13`):
- **DAG candidate word (`w : Nat`)**: `w = 0` for Case-1/Case-2 analytical prune (`tag == 0`);
  `w = 1 | (tIdx << 1) | (permPack << 24)` (`tIdx < 2^23`, 52-bit `permPack`) for isomorphism step.
- **LP certificate words**: one header word `gIdx | (denom << 24) | (nGroups << 40)`, followed by
  `nGroups` group words `w | (cnt << 16) | (rk_0 << 32) | (rk_1 << 41) | ...` (9 bits per triangle
  rank `0..285 < 512`).
-/

@[expose] public section

namespace Erdos76.Lemma1Checker

open Erdos76.CertStream

@[inline] def gK (gPack : Nat) : Nat := gPack &&& 15
@[inline] def gNumEdges (gPack : Nat) : Nat := (gPack >>> 4) &&& 15
@[inline] def gMaxDeg (gPack : Nat) : Nat := (gPack >>> 8) &&& 255
@[inline] def gDegAt (gPack u : Nat) : Nat := (gPack >>> (16 + 4 * u)) &&& 15
@[inline] def gEdgeMask (gPack : Nat) : Nat := (gPack >>> 68) &&& 0x3fffffffffffffffffff
@[inline] def gEdgesPack (gPack : Nat) : Nat := gPack >>> 146

@[inline] def gIsMissingOrd (gPack u v : Nat) : Bool :=
  Nat.beq ((gPack >>> (68 + pairRankOrd u v)) &&& 1) 1

@[inline] def gIsMissing (gPack u v : Nat) : Bool :=
  Nat.beq ((gPack >>> (68 + pairRank u v)) &&& 1) 1

/-- Tail-recursive helper computing maximum degree of `gPack ∪ {(eu, ev)}` across `0 .. rem - 1`. -/
def maxDegAfterAddLoop (gPack eu ev : Nat) : Nat → Nat → Nat
  | 0, best => best
  | z + 1, best =>
      let base := gDegAt gPack z
      let add1 := match Nat.beq z eu with | true => 1 | false => 0
      let add2 := match Nat.beq z ev with | true => 1 | false => 0
      forceNat (natMax best (base + add1 + add2)) fun best' =>
      maxDegAfterAddLoop gPack eu ev z best'

/-- Maximum missing-edge degree of `gPack ∪ {(eu, ev)}` across `0 .. newK - 1`. -/
def maxDegAfterAdd (gPack newK eu ev : Nat) : Nat :=
  maxDegAfterAddLoop gPack eu ev newK 0

/-- Extract the 4-bit image of vertex `i` from `permPack`. -/
@[inline] def permAt (permPack i : Nat) : Nat :=
  (permPack >>> (4 * i)) &&& 15

/-- Tail-recursive helper verifying `permAt permPack` maps `0 .. rem - 1` into `0 .. newK - 1`
and accumulates `seen` bitmask. -/
def checkPermBijectionLoop (newK permPack : Nat) : Nat → Nat → Bool
  | 0, seen => Nat.beq seen ((1 <<< newK) - 1)
  | i + 1, seen =>
      forceNat (permAt permPack i) fun pi =>
      match natBlt pi newK with
      | true =>
          forceNat (seen ||| (1 <<< pi)) fun seen' =>
          checkPermBijectionLoop newK permPack i seen'
      | false => false

/-- Verify that 4-bit-packed `permPack` encodes a bijection on `0 .. newK - 1`. -/
def checkPermBijection (newK permPack : Nat) : Bool :=
  checkPermBijectionLoop newK permPack newK 0

/-- Verify that all `rem` packed 8-bit edges in `edgesPack` map under injective `permPack` into
`origPlusMask = gEdgeMask parent ||| (1 <<< pairRankOrd eu ev)`. -/
def checkTargetEdgesMappedPack (origPlusMask permPack : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, ep =>
      forceNat (permAt permPack (ep &&& 15)) fun pi =>
      forceNat (permAt permPack ((ep >>> 4) &&& 15)) fun pj =>
      match Nat.beq ((origPlusMask >>> pairRank pi pj) &&& 1) 1 with
      | true =>
          forceNat (ep >>> 8) fun ep' =>
          checkTargetEdgesMappedPack origPlusMask permPack rem ep'
      | false => false

/-- Verify one candidate edge addition `(newK, eu, ev)` of `parent` by popping one word `w :: cs`:
* `w == 0`: Case-1 / Case-2 prune (`newK > maxKNext || maxDegAfterAdd > maxDegNext`),
* `w != 0` (`w &&& 1 == 1`): `tIdx = (w >>> 1) &&& 0x7fffff`, `permPack = w >>> 24`. -/
def verifyOneCandidateStep (maxKNext maxDegNext : Nat) (nextLayer : NatTrie)
    (parent newK eu ev : Nat) : List Nat → Option (List Nat)
  | [] => none
  | w :: cs1 =>
      match (!(natBlt eu ev && natBlt ev newK)) || gIsMissingOrd parent eu ev with
      | true => none
      | false =>
          match Nat.beq w 0 with
          | true =>
              forceNat (maxDegAfterAdd parent newK eu ev) fun md =>
              match natBlt maxKNext newK || natBlt maxDegNext md with
              | true => some cs1
              | false => none
          | false =>
              match Nat.beq (w &&& 1) 1 with
              | false => none
              | true =>
                  forceNat ((w >>> 1) &&& 0x7fffff) fun tIdx =>
                  forceNat (w >>> 24) fun permPack =>
                  match nextLayer.get? tIdx with
                  | none => none
                  | some target =>
                      forceNat (gNumEdges target) fun tne =>
                      forceNat (gEdgeMask parent ||| (1 <<< pairRankOrd eu ev)) fun origPlusMask =>
                      match Nat.beq (gK target) newK &&
                            Nat.beq tne (gNumEdges parent + 1) &&
                            checkPermBijection newK permPack &&
                            checkTargetEdgesMappedPack origPlusMask permPack tne (gEdgesPack target) with
                      | true => some cs1
                      | false => none

/-- Inner structural `Nat.rec` loop over `v ∈ [vStart, vStart + vFuel)` for fixed `u`. -/
def loopInternalV (maxKNext maxDegNext : Nat) (nextLayer : NatTrie)
    (parent k u : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, s => some s
  | vRem + 1, v, s =>
      forceNat (v + 1) fun v1 =>
      match gIsMissingOrd parent u v with
      | true =>
          loopInternalV maxKNext maxDegNext nextLayer parent k u vRem v1 s
      | false =>
          match verifyOneCandidateStep maxKNext maxDegNext nextLayer parent k u v s with
          | none => none
          | some s' =>
              loopInternalV maxKNext maxDegNext nextLayer parent k u vRem v1 s'

/-- Outer structural `Nat.rec` loop over `u ∈ [0, k)` for internal active non-edges `(k, u, v)`. -/
def loopInternalU (maxKNext maxDegNext : Nat) (nextLayer : NatTrie)
    (parent k : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, s => some s
  | uRem + 1, u, s =>
      forceNat (u + 1) fun u1 =>
      forceNat (k - u1) fun vf =>
      match loopInternalV maxKNext maxDegNext nextLayer parent k u vf u1 s with
      | none => none
      | some s' =>
          loopInternalU maxKNext maxDegNext nextLayer parent k uRem u1 s'

/-- Loop over all active-to-first-isolated edges `(k + 1, u, k)` (`0 ≤ u < k`). -/
def loopOneIsoCandidates (maxKNext maxDegNext : Nat) (nextLayer : NatTrie)
    (parent k k1 : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, s => some s
  | uRem + 1, u, s =>
      match verifyOneCandidateStep maxKNext maxDegNext nextLayer parent k1 u k s with
      | none => none
      | some s' =>
          forceNat (u + 1) fun u1 =>
          loopOneIsoCandidates maxKNext maxDegNext nextLayer parent k k1 uRem u1 s'

/-- Directly iterate over all symmetry-distinct candidate missing-edge additions of `parent` at layer `r`. -/
def verifyAllCandidatesOfParent (r maxKNext maxDegNext : Nat)
    (nextLayer : NatTrie) (parent : Nat) (cs : List Nat) :
    Option (List Nat) :=
  forceNat (gK parent) fun k =>
  match Nat.beq r 12 && natBlt 9 k with
  | true => some cs
  | false =>
      match loopInternalU maxKNext maxDegNext nextLayer parent k k 0 cs with
      | none => none
      | some cs1 =>
          forceNat (k + 1) fun k1 =>
          let optCs2 :=
            match Nat.ble k1 13 with
            | true => loopOneIsoCandidates maxKNext maxDegNext nextLayer parent k k1 k 0 cs1
            | false => some cs1
          match optCs2 with
          | none => none
          | some cs2 =>
              forceNat (k + 2) fun k2 =>
              match Nat.ble k2 13 with
              | true => verifyOneCandidateStep maxKNext maxDegNext nextLayer parent k2 k k1 cs2
              | false => some cs2

/-- Tail-recursive scanner for `verifyDAGWordChunk`, strictly forcing `idx + 1`. -/
def verifyDAGWordGo (r maxKNext maxDegNext : Nat)
    (layerR nextLayer : NatTrie) : Nat → Nat → List Nat → Bool
  | 0, _, [] => true
  | 0, _, _ :: _ => false
  | rem + 1, idx, cs =>
      match layerR.get? idx with
      | none => false
      | some parent =>
          match Nat.beq (gNumEdges parent) r with
          | false => false
          | true =>
              match verifyAllCandidatesOfParent r maxKNext maxDegNext nextLayer parent cs with
              | none => false
              | some cs' =>
                  forceNat (idx + 1) fun idx' =>
                  verifyDAGWordGo r maxKNext maxDegNext layerR nextLayer rem idx' cs'

/-- Verify DAG transitions for all `idx ∈ [startIdx, startIdx + numParents)` in `layerR`. -/
def verifyDAGWordChunk (r maxKNext maxDegNext startIdx numParents : Nat)
    (layerR nextLayer : NatTrie) (words : List Nat) : Bool :=
  verifyDAGWordGo r maxKNext maxDegNext layerR nextLayer numParents startIdx words

/-- Check all `rem` 16-bit edge-load slots in `loadsPack` are `≤ denom`, and remaining higher bits
are `0`. -/
def checkPackedEdgeLoads : Nat → Nat → Nat → Bool
  | 0, _, loadsPack => Nat.beq loadsPack 0
  | rem + 1, denom, loadsPack =>
      match Nat.ble (loadsPack &&& 65535) denom with
      | true =>
          forceNat (loadsPack >>> 16) fun lp' =>
          checkPackedEdgeLoads rem denom lp'
      | false => false

/-- Accumulate `rem` 9-bit triangle ranks from `ranksPack` in one constant-weight group, strictly
forcing `ranksPack >>> 9`, `grpAdd'`, and `seenMask'` via `forceNat`. -/
def loopLPGroupRanks (maxTriRk edgeMask : Nat) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, rp, grpAdd, seenMask =>
      match Nat.beq rp 0 with
      | true => some (grpAdd, seenMask)
      | false => none
  | rem + 1, rp, grpAdd, seenMask =>
      forceNat (rp &&& 511) fun rk =>
      match Nat.ble maxTriRk rk || !Nat.beq ((seenMask >>> rk) &&& 1) 0 with
      | true => none
      | false =>
          match triTrie13.get? rk with
          | none => none
          | some tPack =>
              match Nat.beq (edgeMask &&& triEdgeMask tPack) 0 with
              | false => none
              | true =>
                  forceNat (rp >>> 9) fun rp' =>
                  forceNat (grpAdd + triLoadAdd tPack) fun grpAdd' =>
                  forceNat (seenMask ||| (1 <<< rk)) fun seenMask' =>
                  loopLPGroupRanks maxTriRk edgeMask rem rp' grpAdd' seenMask'

/-- Accumulate `gRem` constant-weight group words `w | (cnt << 16) | (ranksPack << 32)`. -/
def loopLPGroupsWord (denom maxTriRk edgeMask : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Option (Nat × Nat × List Nat)
  | 0, loadsPack, sumW, _, cs => some (loadsPack, sumW, cs)
  | _ + 1, _, _, _, [] => none
  | gRem + 1, loadsPack, sumW, seenMask, gw :: cs1 =>
      forceNat (gw &&& 65535) fun w =>
      forceNat ((gw >>> 16) &&& 65535) fun cnt =>
      match natBlt 0 w && Nat.ble (2 * w) denom && natBlt 0 cnt with
      | false => none
      | true =>
          forceNat (gw >>> 32) fun rp =>
          match loopLPGroupRanks maxTriRk edgeMask cnt rp 0 seenMask with
          | none => none
          | some (grpAdd, seenMask') =>
              forceNat (sumW + w * cnt) fun sumW' =>
              match natBlt 21845 sumW' with
              | true => none
              | false =>
                  forceNat (loadsPack + w * grpAdd) fun loadsPack' =>
                  loopLPGroupsWord denom maxTriRk edgeMask gRem loadsPack' sumW' seenMask' cs1

/-- Verify one LP certificate on `gPack` at `expectedGIdx` from `List Nat`. -/
def verifyOneLPCertWord (n a m expectedGIdx gPack : Nat) :
    List Nat → Option (List Nat)
  | [] => none
  | hdr :: cs1 =>
      forceNat (hdr &&& 0xffffff) fun gIdx =>
      forceNat ((hdr >>> 24) &&& 65535) fun denom =>
      forceNat (hdr >>> 40) fun nGroups =>
      match !Nat.beq gIdx expectedGIdx || !Nat.beq (gNumEdges gPack) m || natBlt n (gK gPack) ||
            Nat.beq denom 0 || natBlt 21845 denom with
      | true => none
      | false =>
          forceNat (choose3Fast n) fun maxTriRk =>
          forceNat (choose2Fast n) fun numPairs =>
          forceNat (numPairs - m - a) fun targetCov =>
          forceNat (gEdgeMask gPack) fun em =>
          match loopLPGroupsWord denom maxTriRk em nGroups 0 0 0 cs1 with
          | none => none
          | some (loadsPack, sumW, cs2) =>
              match Nat.ble (targetCov * denom) (3 * sumW) &&
                    checkPackedEdgeLoads numPairs denom loadsPack with
              | true => some cs2
              | false => none

/-- Tail-recursive scanner for `verifyLPWordChunk`. -/
def verifyLPWordGo (n a m kCap degCap : Nat) (layerM : NatTrie) :
    Nat → Nat → List Nat → Bool
  | 0, _, [] => true
  | 0, _, _ :: _ => false
  | rem + 1, idx, cs =>
      match layerM.get? idx with
      | none => false
      | some gPack =>
          forceNat (idx + 1) fun idx' =>
          match natBlt kCap (gK gPack) || natBlt degCap (gMaxDeg gPack) with
          | true =>
              verifyLPWordGo n a m kCap degCap layerM rem idx' cs
          | false =>
              match verifyOneLPCertWord n a m idx gPack cs with
              | none => false
              | some cs' => verifyLPWordGo n a m kCap degCap layerM rem idx' cs'

/-- Scan consecutive indices `idx ∈ [startIdx, startIdx + numGraphs)` of `layerM`. -/
def verifyLPWordChunk (n a m kCap degCap startIdx numGraphs : Nat)
    (layerM : NatTrie) (words : List Nat) : Bool :=
  verifyLPWordGo n a m kCap degCap layerM numGraphs startIdx words

/-- Rebuild `(edgeMask, degPack)` from `r` 8-bit packed edges in `ep` (pure-`Bool` + `forceNat`). -/
def rebuildMaskAndDeg : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, ep, accMask, accDeg =>
      match Nat.beq ep 0 with
      | true => some (accMask, accDeg)
      | false => none
  | rem + 1, k, ep, accMask, accDeg =>
      forceNat (ep &&& 15) fun u =>
      forceNat ((ep >>> 4) &&& 15) fun v =>
      forceNat (pairRankOrd u v) fun prk =>
      match natBlt u v && natBlt v k && Nat.beq ((accMask >>> prk) &&& 1) 0 with
      | true =>
          forceNat (ep >>> 8) fun ep' =>
          forceNat (accMask ||| (1 <<< prk)) fun mask' =>
          forceNat (accDeg + (1 <<< (4 * u)) + (1 <<< (4 * v))) fun deg' =>
          rebuildMaskAndDeg rem k ep' mask' deg'
      | false => none

def computeMaxDegFromPack (dpack : Nat) : Nat → Nat → Nat
  | 0, best => best
  | u + 1, best =>
      forceNat (natMax best ((dpack >>> (4 * u)) &&& 15)) fun best' =>
      computeMaxDegFromPack dpack u best'

def checkPackedGraphWF (r gPack : Nat) : Bool :=
  forceNat (gK gPack) fun k =>
  forceNat (gNumEdges gPack) fun ne =>
  match Nat.ble k 13 && Nat.beq ne r && Nat.ble r 13 with
  | false => false
  | true =>
      match rebuildMaskAndDeg r k (gEdgesPack gPack) 0 0 with
      | none => false
      | some (mask, dpack) =>
          forceNat (computeMaxDegFromPack dpack k 0) fun md =>
          Nat.beq mask (gEdgeMask gPack) &&
          Nat.beq dpack ((gPack >>> 16) &&& ((1 <<< 52) - 1)) &&
          Nat.beq md (gMaxDeg gPack) &&
          Nat.beq gPack (k ||| (ne <<< 4) ||| (md <<< 8) ||| (dpack <<< 16) |||
            (mask <<< 68) ||| ((gEdgesPack gPack) <<< 146))

def checkLayerRangeWF (r : Nat) (layer : NatTrie) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
      match layer.get? idx with
      | none => false
      | some gPack =>
          match checkPackedGraphWF r gPack with
          | true =>
              forceNat (idx + 1) fun idx' =>
              checkLayerRangeWF r layer rem idx'
          | false => false

end Erdos76.Lemma1Checker
