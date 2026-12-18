module

public import Erdos76.Lemma2Checker
public import Erdos76.Lemma1RangeProps

/-!
# Range-Verification Propositions & Static Trie Specifications for Lemma 2 (`N ≤ 18`)

1. **`pairTrie18_entry_spec`, `triTrie18_entry_spec`, `ones16_hi16_spec`**: Pure-kernel verified
   specifications of `pairTrie18`, `pairSymTrie18`, `triTrie18`, `triFast18`, `ones16Trie`, and
   `hi16Trie` on `0 .. 18`.
2. **`ParentSeqVerified`**: Erase-witness inductive range proposition chaining `(startPar, count)`
   and post-order shared-DAG watermark `(startSh → endSh)` across stateless shards in `O(1)`.
3. **`L18CoverRangeVerified`**: Erase-witness range proposition for all `658` complete `18`-vertex
   templates of `layer18`.
-/

@[expose] public section

namespace Erdos76.Lemma2Checker

open Erdos76.CertStream Erdos76.Lemma1Checker

/-! ### 1. Static `pairTrie18` & `pairSymTrie18` Specification (`N ≤ 18`, `prk < choose2Fast N`) -/

noncomputable def checkOnePair18Entry (N prk : Nat) : Bool :=
  match trieGet pairTrie18 prk, trieGet pairSymTrie18 prk with
  | some pPack, some symBit =>
      let u := pair18U pPack
      let v := pair18V pPack
      natBlt u v && natBlt v N &&
      Nat.beq (pairRankOrd u v) prk &&
      Nat.beq (pair18Bit pPack) (1 <<< prk) &&
      Nat.beq (pair18LoadAdd pPack) (1 <<< (16 * prk)) &&
      Nat.beq symBit ((1 <<< (18 * u + v)) ||| (1 <<< (18 * v + u)))
  | _, _ => false

noncomputable def checkPair18Prefix (N : Nat) : Nat → Bool
  | 0 => true
  | prk + 1 => checkOnePair18Entry N prk && checkPair18Prefix N prk

noncomputable def checkAllPair18Prefixes : Nat → Bool
  | 0 => checkPair18Prefix 0 (choose2Fast 0)
  | N + 1 => checkPair18Prefix (N + 1) (choose2Fast (N + 1)) && checkAllPair18Prefixes N

kernel_bool_true pairTrie18_all_prefixes_true : checkAllPair18Prefixes 18

theorem checkPair18Prefix_sound {N bound prk : Nat}
    (hok : checkPair18Prefix N bound = true) (hprk : prk < bound) :
    checkOnePair18Entry N prk = true := by
  induction bound with
  | zero => omega
  | succ b ih =>
      unfold checkPair18Prefix at hok
      cases h1 : checkOnePair18Entry N b with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : prk = b
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem checkAllPair18Prefixes_sound {M N : Nat}
    (hok : checkAllPair18Prefixes M = true) (hN : N ≤ M) :
    checkPair18Prefix N (choose2Fast N) = true := by
  induction M with
  | zero =>
      have : N = 0 := by omega
      subst this; exact hok
  | succ M' ih =>
      unfold checkAllPair18Prefixes at hok
      cases h1 : checkPair18Prefix (M' + 1) (choose2Fast (M' + 1)) with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : N = M' + 1
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem pairTrie18_entry_spec {N prk : Nat} (hN : N ≤ 18) (hprk : prk < choose2Fast N) :
    ∃ pPack : Nat,
      trieGet pairTrie18 prk = some pPack ∧
      trieGet pairSymTrie18 prk =
        some ((1 <<< (18 * pair18U pPack + pair18V pPack)) |||
              (1 <<< (18 * pair18V pPack + pair18U pPack))) ∧
      pair18U pPack < pair18V pPack ∧
      pair18V pPack < N ∧
      pairRankOrd (pair18U pPack) (pair18V pPack) = prk ∧
      pair18Bit pPack = (1 <<< prk) ∧
      pair18LoadAdd pPack = (1 <<< (16 * prk)) := by
  have h1 := checkPair18Prefix_sound
    (checkAllPair18Prefixes_sound pairTrie18_all_prefixes_true hN) hprk
  unfold checkOnePair18Entry at h1
  cases hget : trieGet pairTrie18 prk with
  | none => rw [hget] at h1; cases h1
  | some pPack =>
      rw [hget] at h1
      cases hsym : trieGet pairSymTrie18 prk with
      | none => rw [hsym] at h1; cases h1
      | some symBit =>
          rw [hsym] at h1; dsimp only at h1
          simp only [Bool.and_eq_true] at h1
          rcases h1 with ⟨⟨⟨⟨⟨huv, hvN⟩, hrk⟩, hbit⟩, hla⟩, hsb⟩
          refine ⟨pPack, rfl, ?_, natBlt_eq_true_iff.mp huv, natBlt_eq_true_iff.mp hvN,
            Nat.eq_of_beq_eq_true hrk, Nat.eq_of_beq_eq_true hbit, Nat.eq_of_beq_eq_true hla⟩
          rw [Nat.eq_of_beq_eq_true hsb]

/-! ### 2. Static `triTrie18` & `triFast18` Specification (`N ≤ 18`, `rk < choose3Fast N`) -/

noncomputable def checkOneTri18Entry (N rk : Nat) : Bool :=
  match trieGet triTrie18 rk with
  | none => false
  | some tPack =>
      let a := tri18A tPack
      let b := tri18B tPack
      let c := tri18C tPack
      let e0 := pairRankOrd a b
      let e1 := pairRankOrd a c
      let e2 := pairRankOrd b c
      let expMask := (1 <<< e0) ||| (1 <<< e1) ||| (1 <<< e2)
      let expLoad := (1 <<< (16 * e0)) + (1 <<< (16 * e1)) + (1 <<< (16 * e2))
      match triFastGet triFast18 rk with
      | none => false
      | some (emF, laF) =>
          natBlt a b && natBlt b c && natBlt c N &&
          Nat.beq (tri18EdgeMask tPack) expMask &&
          Nat.beq (tri18LoadAdd tPack) expLoad &&
          Nat.beq emF expMask &&
          Nat.beq laF expLoad

noncomputable def checkTri18Prefix (N : Nat) : Nat → Bool
  | 0 => true
  | rk + 1 => checkOneTri18Entry N rk && checkTri18Prefix N rk

noncomputable def checkAllTri18Prefixes : Nat → Bool
  | 0 => checkTri18Prefix 0 (choose3Fast 0)
  | N + 1 => checkTri18Prefix (N + 1) (choose3Fast (N + 1)) && checkAllTri18Prefixes N

kernel_bool_true triTrie18_all_prefixes_true : checkAllTri18Prefixes 18

theorem checkTri18Prefix_sound {N bound rk : Nat}
    (hok : checkTri18Prefix N bound = true) (hrk : rk < bound) :
    checkOneTri18Entry N rk = true := by
  induction bound with
  | zero => omega
  | succ b ih =>
      unfold checkTri18Prefix at hok
      cases h1 : checkOneTri18Entry N b with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : rk = b
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem checkAllTri18Prefixes_sound {M N : Nat}
    (hok : checkAllTri18Prefixes M = true) (hN : N ≤ M) :
    checkTri18Prefix N (choose3Fast N) = true := by
  induction M with
  | zero =>
      have : N = 0 := by omega
      subst this; exact hok
  | succ M' ih =>
      unfold checkAllTri18Prefixes at hok
      cases h1 : checkTri18Prefix (M' + 1) (choose3Fast (M' + 1)) with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : N = M' + 1
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem triTrie18_entry_spec {N rk : Nat} (hN : N ≤ 18) (hrk : rk < choose3Fast N) :
    ∃ tPack : Nat,
      trieGet triTrie18 rk = some tPack ∧
      triFastGet triFast18 rk = some (tri18EdgeMask tPack, tri18LoadAdd tPack) ∧
      tri18A tPack < tri18B tPack ∧
      tri18B tPack < tri18C tPack ∧
      tri18C tPack < N ∧
      tri18EdgeMask tPack =
        ((1 <<< pairRankOrd (tri18A tPack) (tri18B tPack)) |||
         (1 <<< pairRankOrd (tri18A tPack) (tri18C tPack)) |||
         (1 <<< pairRankOrd (tri18B tPack) (tri18C tPack))) ∧
      tri18LoadAdd tPack =
        ((1 <<< (16 * pairRankOrd (tri18A tPack) (tri18B tPack))) +
         (1 <<< (16 * pairRankOrd (tri18A tPack) (tri18C tPack))) +
         (1 <<< (16 * pairRankOrd (tri18B tPack) (tri18C tPack)))) := by
  have h1 := checkTri18Prefix_sound
    (checkAllTri18Prefixes_sound triTrie18_all_prefixes_true hN) hrk
  unfold checkOneTri18Entry at h1
  cases hget : trieGet triTrie18 rk with
  | none => rw [hget] at h1; cases h1
  | some tPack =>
      rw [hget] at h1; dsimp only at h1
      cases hfast : triFastGet triFast18 rk with
      | none => rw [hfast] at h1; cases h1
      | some p =>
          cases p with
          | mk emF laF =>
              rw [hfast] at h1; dsimp only at h1
              simp only [Bool.and_eq_true] at h1
              rcases h1 with ⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcN⟩, hem⟩, hla⟩, hemF⟩, hlaF⟩
              have hem_eq := Nat.eq_of_beq_eq_true hem
              have hla_eq := Nat.eq_of_beq_eq_true hla
              have hemF_eq := Nat.eq_of_beq_eq_true hemF
              have hlaF_eq := Nat.eq_of_beq_eq_true hlaF
              refine ⟨tPack, rfl, ?_, natBlt_eq_true_iff.mp hab, natBlt_eq_true_iff.mp hbc,
                natBlt_eq_true_iff.mp hcN, hem_eq, hla_eq⟩
              rw [hemF_eq, hlaF_eq, hem_eq, hla_eq]

/-! ### 3. Static SWAR `ones16Trie` & `hi16Trie` Specification (`M ≤ 153`) -/

def ones16Spec : Nat → Nat
  | 0 => 0
  | m + 1 => ones16Spec m + (1 <<< (16 * m))

def hi16Spec : Nat → Nat
  | 0 => 0
  | m + 1 => hi16Spec m + (1 <<< (16 * m + 15))

noncomputable def checkOneSWAREntry (m : Nat) : Bool :=
  match trieGet ones16Trie m, trieGet hi16Trie m with
  | some oM, some hM => Nat.beq oM (ones16Spec m) && Nat.beq hM (hi16Spec m)
  | _, _ => false

noncomputable def checkAllSWAREntries : Nat → Bool
  | 0 => checkOneSWAREntry 0
  | m + 1 => checkOneSWAREntry (m + 1) && checkAllSWAREntries m

kernel_bool_true swarTries153_all_true : checkAllSWAREntries 153

theorem checkAllSWAREntries_sound {B m : Nat}
    (hok : checkAllSWAREntries B = true) (hm : m ≤ B) :
    checkOneSWAREntry m = true := by
  induction B with
  | zero =>
      have : m = 0 := by omega
      subst this; exact hok
  | succ B' ih =>
      unfold checkAllSWAREntries at hok
      cases h1 : checkOneSWAREntry (B' + 1) with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : m = B' + 1
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem ones16_hi16_spec {m : Nat} (hm : m ≤ 153) :
    trieGet ones16Trie m = some (ones16Spec m) ∧
    trieGet hi16Trie m = some (hi16Spec m) := by
  have h1 := checkAllSWAREntries_sound swarTries153_all_true hm
  unfold checkOneSWAREntry at h1
  cases ho : trieGet ones16Trie m with
  | none => rw [ho] at h1; cases h1
  | some oM =>
      rw [ho] at h1
      cases hh : trieGet hi16Trie m with
      | none => rw [hh] at h1; cases h1
      | some hM =>
          rw [hh] at h1; dsimp only at h1
          simp only [Bool.and_eq_true] at h1
          rw [Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2]
          exact ⟨rfl, rfl⟩

/-! ### 3b. Static SIMD `triEdgesTrie18` & `edgeIncTrie18` Specifications -/

def edgeIncRk (incPack j : Nat) : Nat :=
  (incPack >>> (12 * j)) &&& 1023

def edgeIncSlot (incPack j : Nat) : Nat :=
  (incPack >>> (12 * j + 10)) &&& 3

noncomputable def checkOneTriSimd18 (rk : Nat) : Bool :=
  match trieGet triTrie18 rk, trieGet triEdgesTrie18 rk with
  | some tPack, some e24 =>
      let a := tri18A tPack
      let b := tri18B tPack
      let c := tri18C tPack
      let e0 := pairRankOrd a b
      let e1 := pairRankOrd a c
      let e2 := pairRankOrd b c
      match trieGet edgeIncTrie18 e0, trieGet edgeIncTrie18 e1, trieGet edgeIncTrie18 e2 with
      | some inc0, some inc1, some inc2 =>
          natBlt a b && natBlt b c && natBlt c 18 &&
          natBlt rk (choose3Fast (c + 1)) &&
          Nat.beq (e24 &&& 255) e0 &&
          Nat.beq ((e24 >>> 8) &&& 255) e1 &&
          Nat.beq (e24 >>> 16) e2 &&
          Nat.beq (edgeIncRk inc0 (c - 2)) rk && Nat.beq (edgeIncSlot inc0 (c - 2)) 0 &&
          Nat.beq (edgeIncRk inc1 (b - 1)) rk && Nat.beq (edgeIncSlot inc1 (b - 1)) 1 &&
          Nat.beq (edgeIncRk inc2 a) rk && Nat.beq (edgeIncSlot inc2 a) 2
      | _, _, _ => false
  | _, _ => false

noncomputable def checkTriSimd18Prefix : Nat → Bool
  | 0 => true
  | rk + 1 => checkOneTriSimd18 rk && checkTriSimd18Prefix rk

kernel_bool_true triSimd18_all_true : checkTriSimd18Prefix 816

theorem checkTriSimd18Prefix_sound {bound rk : Nat}
    (hok : checkTriSimd18Prefix bound = true) (hrk : rk < bound) :
    checkOneTriSimd18 rk = true := by
  induction bound with
  | zero => omega
  | succ b ih =>
      unfold checkTriSimd18Prefix at hok
      cases h1 : checkOneTriSimd18 b with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : rk = b
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem triSimd18_entry_spec {rk : Nat} (hrk : rk < 816) :
    ∃ tPack e24 inc0 inc1 inc2 : Nat,
      trieGet triTrie18 rk = some tPack ∧
      trieGet triEdgesTrie18 rk = some e24 ∧
      tri18A tPack < tri18B tPack ∧
      tri18B tPack < tri18C tPack ∧
      tri18C tPack < 18 ∧
      rk < choose3Fast (tri18C tPack + 1) ∧
      (e24 &&& 255) = pairRankOrd (tri18A tPack) (tri18B tPack) ∧
      ((e24 >>> 8) &&& 255) = pairRankOrd (tri18A tPack) (tri18C tPack) ∧
      (e24 >>> 16) = pairRankOrd (tri18B tPack) (tri18C tPack) ∧
      trieGet edgeIncTrie18 (pairRankOrd (tri18A tPack) (tri18B tPack)) = some inc0 ∧
      edgeIncRk inc0 (tri18C tPack - 2) = rk ∧
      edgeIncSlot inc0 (tri18C tPack - 2) = 0 ∧
      trieGet edgeIncTrie18 (pairRankOrd (tri18A tPack) (tri18C tPack)) = some inc1 ∧
      edgeIncRk inc1 (tri18B tPack - 1) = rk ∧
      edgeIncSlot inc1 (tri18B tPack - 1) = 1 ∧
      trieGet edgeIncTrie18 (pairRankOrd (tri18B tPack) (tri18C tPack)) = some inc2 ∧
      edgeIncRk inc2 (tri18A tPack) = rk ∧
      edgeIncSlot inc2 (tri18A tPack) = 2 := by
  have h1 := checkTriSimd18Prefix_sound triSimd18_all_true hrk
  unfold checkOneTriSimd18 at h1
  cases ht : trieGet triTrie18 rk with
  | none => rw [ht] at h1; cases h1
  | some tPack =>
      rw [ht] at h1
      cases he : trieGet triEdgesTrie18 rk with
      | none => rw [he] at h1; cases h1
      | some e24 =>
          rw [he] at h1; dsimp only at h1
          cases hi0 : trieGet edgeIncTrie18 (pairRankOrd (tri18A tPack) (tri18B tPack)) with
          | none => rw [hi0] at h1; cases h1
          | some inc0 =>
              rw [hi0] at h1
              cases hi1 : trieGet edgeIncTrie18 (pairRankOrd (tri18A tPack) (tri18C tPack)) with
              | none => rw [hi1] at h1; cases h1
              | some inc1 =>
                  rw [hi1] at h1
                  cases hi2 : trieGet edgeIncTrie18 (pairRankOrd (tri18B tPack) (tri18C tPack)) with
                  | none => rw [hi2] at h1; cases h1
                  | some inc2 =>
                      rw [hi2] at h1; dsimp only at h1
                      simp only [Bool.and_eq_true] at h1
                      rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hc18⟩, hrkc⟩, he0⟩, he1⟩, he2⟩,
                        hr0⟩, hs0⟩, hr1⟩, hs1⟩, hr2⟩, hs2⟩
                      exact ⟨tPack, e24, inc0, inc1, inc2, rfl, rfl,
                        natBlt_eq_true_iff.mp hab, natBlt_eq_true_iff.mp hbc,
                        natBlt_eq_true_iff.mp hc18, natBlt_eq_true_iff.mp hrkc,
                        Nat.eq_of_beq_eq_true he0, Nat.eq_of_beq_eq_true he1,
                        Nat.eq_of_beq_eq_true he2, hi0,
                        Nat.eq_of_beq_eq_true hr0, Nat.eq_of_beq_eq_true hs0, hi1,
                        Nat.eq_of_beq_eq_true hr1, Nat.eq_of_beq_eq_true hs1, hi2,
                        Nat.eq_of_beq_eq_true hr2, Nat.eq_of_beq_eq_true hs2⟩

noncomputable def checkOneEdgeIncSlot18 (e incPack j : Nat) : Bool :=
  let rk := edgeIncRk incPack j
  let slot := edgeIncSlot incPack j
  let prevOk := match j with
    | 0 => true
    | j' + 1 => natBlt (edgeIncRk incPack j') rk
  match trieGet pairTrie18 e, trieGet triTrie18 rk, trieGet triEdgesTrie18 rk with
  | some pPack, some tPack, some e24 =>
      let v := pair18V pPack
      let c := tri18C tPack
      let expC := if Nat.ble v (j + 2) then j + 2 else v
      let slotOk :=
        (Nat.beq slot 0 && Nat.beq e (e24 &&& 255)) ||
        (Nat.beq slot 1 && Nat.beq e ((e24 >>> 8) &&& 255)) ||
        (Nat.beq slot 2 && Nat.beq e (e24 >>> 16))
      natBlt rk 816 && prevOk && Nat.beq c expC && slotOk
  | _, _, _ => false

noncomputable def checkEdgeIncSlots18 (e incPack : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => checkOneEdgeIncSlot18 e incPack j && checkEdgeIncSlots18 e incPack j

noncomputable def checkOneEdgeInc18 (e : Nat) : Bool :=
  match trieGet edgeIncTrie18 e with
  | none => false
  | some incPack => checkEdgeIncSlots18 e incPack 16

noncomputable def checkEdgeInc18Prefix : Nat → Bool
  | 0 => true
  | e + 1 => checkOneEdgeInc18 e && checkEdgeInc18Prefix e

kernel_bool_true edgeInc18_all_true : checkEdgeInc18Prefix 153

theorem checkEdgeInc18Prefix_sound {bound e : Nat}
    (hok : checkEdgeInc18Prefix bound = true) (he : e < bound) :
    checkOneEdgeInc18 e = true := by
  induction bound with
  | zero => omega
  | succ b ih =>
      unfold checkEdgeInc18Prefix at hok
      cases h1 : checkOneEdgeInc18 b with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : e = b
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem checkEdgeIncSlots18_sound {e incPack bound j : Nat}
    (hok : checkEdgeIncSlots18 e incPack bound = true) (hj : j < bound) :
    checkOneEdgeIncSlot18 e incPack j = true := by
  induction bound with
  | zero => omega
  | succ b ih =>
      unfold checkEdgeIncSlots18 at hok
      cases h1 : checkOneEdgeIncSlot18 e incPack b with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : j = b
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem edgeInc18_exists {e : Nat} (he : e < 153) :
    ∃ incPack : Nat, trieGet edgeIncTrie18 e = some incPack ∧
      ∀ j < 16, checkOneEdgeIncSlot18 e incPack j = true := by
  have h1 := checkEdgeInc18Prefix_sound edgeInc18_all_true he
  unfold checkOneEdgeInc18 at h1
  cases hg : trieGet edgeIncTrie18 e with
  | none => rw [hg] at h1; cases h1
  | some incPack =>
      rw [hg] at h1
      exact ⟨incPack, rfl, fun j hj => checkEdgeIncSlots18_sound h1 hj⟩

/-! ### 4. Stateless Parent-Shard Sequence Proposition (`ParentSeqVerified`) -/

inductive ParentSeqVerified (n : Nat) (parTrie sharedTrie nextTrie : NatTrie) :
    Nat → Nat → Nat → Nat → Prop where
  | leaf {s c sh0 sh1 : Nat}
      (h : ∃ blks : List (List Nat),
        verifyParentChunk18 n s c sh0 sh1 parTrie sharedTrie nextTrie blks = true) :
      ParentSeqVerified n parTrie sharedTrie nextTrie s c sh0 sh1
  | leafSimd {s c sh0 sh1 : Nat}
      (h : ∃ blks : List (List Nat),
        verifyParentChunk18Simd n s c sh0 sh1 parTrie sharedTrie nextTrie blks = true) :
      ParentSeqVerified n parTrie sharedTrie nextTrie s c sh0 sh1
  | join {s c1 s2 c2 cTot sh0 sh1 sh2 : Nat}
      (h1 : ParentSeqVerified n parTrie sharedTrie nextTrie s c1 sh0 sh1)
      (h2 : ParentSeqVerified n parTrie sharedTrie nextTrie s2 c2 sh1 sh2)
      (hs : s + c1 = s2 := by rfl) (hc : c1 + c2 = cTot := by rfl) :
      ParentSeqVerified n parTrie sharedTrie nextTrie s cTot sh0 sh2

/-! ### 5. `L_18` Complete-Template Cover Proposition (`L18CoverRangeVerified`) -/

def L18CoverRangeVerified (layer18 : NatTrie) (startIdx count : Nat) : Prop :=
  ∀ idx, startIdx ≤ idx → idx < startIdx + count →
    ∃ gPack wit, trieGet layer18 idx = some gPack ∧ checkOneL18Cover gPack wit = true

theorem l18CoverRangeVerified_of_exists {layer18 : NatTrie} {startIdx count : Nat}
    (hex : ∃ ws : List Nat, checkL18CoverRange layer18 count startIdx ws = true) :
    L18CoverRangeVerified layer18 startIdx count := by
  rcases hex with ⟨ws, hok⟩
  induction count generalizing startIdx ws with
  | zero =>
      intro idx hlo hhi; omega
  | succ rem ih =>
      cases ws with
      | nil => unfold checkL18CoverRange at hok; cases hok
      | cons wit ws' =>
          unfold checkL18CoverRange at hok
          cases hget : trieGet layer18 startIdx with
          | none => rw [hget] at hok; cases hok
          | some gPack =>
              rw [hget] at hok; dsimp only at hok
              cases hcov : checkOneL18Cover gPack wit with
              | false => rw [hcov] at hok; cases hok
              | true =>
                  rw [hcov] at hok; dsimp only at hok
                  rw [forceNat_eq] at hok
                  have htail := ih ws' hok
                  intro idx hlo hhi
                  by_cases heq : idx = startIdx
                  · subst heq; exact ⟨gPack, wit, hget, hcov⟩
                  · exact htail idx (by omega) (by omega)

theorem L18CoverRangeVerified.join {layer18 : NatTrie} {s c1 s2 c2 cTot : Nat}
    (h1 : L18CoverRangeVerified layer18 s c1)
    (h2 : L18CoverRangeVerified layer18 s2 c2)
    (hs : s + c1 = s2 := by rfl) (hc : c1 + c2 = cTot := by rfl) :
    L18CoverRangeVerified layer18 s cTot := by
  intro idx hlo hhi
  by_cases hlt : idx < s + c1
  · exact h1 idx hlo hlt
  · exact h2 idx (by omega) (by omega)

end Erdos76.Lemma2Checker
