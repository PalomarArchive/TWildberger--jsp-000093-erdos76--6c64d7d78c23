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

/-! ### 6. Pure-Core V4 Equivalences (`trieGetFast_eq`, `packLeaves160_eq`, `stepChunkSimd_eq_spec`) -/

theorem trieGetFuel_eq {k : Nat} :
    ∀ (t : NatTrie) (idx : Nat), idx < 2 ^ k → trieGetFuel (k + 1) t idx = trieGet t idx := by
  induction k with
  | zero =>
      intro t idx hlt
      have h0 : idx = 0 := by omega
      subst h0
      cases t <;> rfl
  | succ k' ih =>
      intro t idx hlt
      cases t with
      | empty =>
          cases idx <;> rfl
      | leaf v =>
          cases idx <;> rfl
      | node v l r =>
          cases idx with
          | zero => rfl
          | succ m =>
              have hm_sh : m >>> 1 < 2 ^ k' := by
                rw [Nat.shiftRight_eq_div_pow]
                have h2 : 2 ^ (k' + 1) = 2 ^ k' * 2 := Nat.pow_succ 2 k'
                omega
              change (forceNat (m >>> 1) fun m1 =>
                @Bool.casesOn (fun _ => Option Nat) (Nat.beq (m &&& 1) 0)
                  (trieGetFuel (k' + 1) r m1)
                  (trieGetFuel (k' + 1) l m1)) =
                @Bool.casesOn (fun _ => Option Nat) (Nat.beq (m &&& 1) 0)
                  (trieGet r (m >>> 1))
                  (trieGet l (m >>> 1))
              rw [forceNat_eq, ih r (m >>> 1) hm_sh, ih l (m >>> 1) hm_sh]

theorem trieGetFast_eq (t : NatTrie) (idx : Nat) :
    trieGetFast t idx = trieGet t idx := by
  unfold trieGetFast
  cases hb : Nat.ble 262144 idx with
  | true => rfl
  | false =>
      have hnot : ¬ (262144 ≤ idx) := by rw [← Nat.ble_eq]; simp [hb]
      have hlt : idx < 2 ^ 18 := by
        have h18 : (2 : Nat) ^ 18 = 262144 := by decide
        omega
      exact trieGetFuel_eq t idx hlt

theorem buildSymMatV4_eq (cap mask0 : Nat) :
    buildSymMatV4 cap mask0 = buildSymMat cap mask0 := by
  unfold buildSymMatV4 buildSymMat
  simp only [forceNat_eq, trieGetFast_eq]

theorem checkSubIsoV4_eq (N maxPairRk matR matB target sw permPack : Nat) :
    checkSubIsoV4 N maxPairRk matR matB target sw permPack =
      checkSubIsoJoint N maxPairRk matR matB target sw permPack :=
  rfl

theorem finishLeafSimdV4_eq (sharedTrie : NatTrie) (nextP remP : Nat)
    (todo : List SimdTreeCont) (shIdx nL accR accB : Nat) :
    finishLeafSimdV4 sharedTrie nextP remP todo shIdx nL accR accB =
      finishLeafSimd sharedTrie nextP remP todo shIdx nL accR accB := by
  unfold finishLeafSimdV4 finishLeafSimd
  suffices h : ∀ sh,
      (match unwindSharedV3 sharedTrie todo sh with
       | .fail => none
       | .done sh1 => some (sh1, (none : Option (Nat × Nat × Nat × Nat × List SimdTreeCont)))
       | .next sh1 rM1 bM1 mR1 mB1 todo1 => some (sh1, some (rM1, bM1, mR1, mB1, todo1))) =
      unwindSharedSimd sharedTrie todo sh by
    rw [← h shIdx]
    cases unwindSharedV3 sharedTrie todo shIdx <;> rfl
  induction todo with
  | nil => intro sh; rfl
  | cons hd tl ih =>
      intro sh
      cases hd with
      | branchBlue rM bM mR mB => rfl
      | popShared gPack =>
          change (match (match trieGetFast sharedTrie sh with
            | none => UnwindRes.fail
            | some shPack =>
                match Nat.beq shPack gPack with
                | false => UnwindRes.fail
                | true => forceNat (sh + 1) fun sh1 => unwindSharedV3 sharedTrie tl sh1) with
            | .fail => none
            | .done sh1 => some (sh1, none)
            | .next sh1 rM1 bM1 mR1 mB1 todo1 => some (sh1, some (rM1, bM1, mR1, mB1, todo1))) =
            (match trieGet sharedTrie sh with
            | none => none
            | some shPack =>
                match Nat.beq shPack gPack with
                | false => none
                | true => forceNat (sh + 1) fun sh1 => unwindSharedSimd sharedTrie tl sh1)
          rw [trieGetFast_eq]
          cases trieGet sharedTrie sh with
          | none => rfl
          | some shPack =>
              dsimp only
              cases Nat.beq shPack gPack with
              | false => rfl
              | true =>
                  dsimp only
                  simp only [forceNat_eq]
                  exact ih (sh + 1)

theorem stepActiveSimd_eq_spec (N maxPairRk : Nat) (sharedTrie nextTrie : NatTrie)
    (nextP remP rMask bMask matR matB : Nat) (todo : List SimdTreeCont)
    (shIdx nL accR accB w : Nat) :
    stepActiveSimd N maxPairRk sharedTrie nextTrie nextP remP rMask bMask matR matB todo shIdx nL accR accB w =
      stepActiveSimdSpec N maxPairRk sharedTrie nextTrie nextP remP rMask bMask matR matB todo shIdx nL accR accB w := by
  unfold stepActiveSimd stepActiveSimdSpec
  simp only [forceNat_eq, trieGetFast_eq, checkSubIsoV4_eq, finishLeafSimdV4_eq]

theorem stepChunkSimd_eq_spec (N parPairCap maxPairRk : Nat)
    (parTrie sharedTrie nextTrie : NatTrie) (w : Nat) (st : SimdChunkState) :
    stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie w st =
      stepChunkSimdSpec N parPairCap maxPairRk parTrie sharedTrie nextTrie w st := by
  cases st with
  | active => exact stepActiveSimd_eq_spec ..
  | waiting pIdx remP shIdx nL accR accB =>
      cases remP with
      | zero => rfl
      | succ rem1 =>
          unfold stepChunkSimd stepChunkSimdSpec
          dsimp only
          simp only [forceNat_eq, trieGetFast_eq, buildSymMatV4_eq, stepActiveSimd_eq_spec]

private theorem shift_or_pair_assoc (A x1 x0 sh : Nat) :
    (A <<< (sh <<< 1)) ||| ((x1 <<< sh) ||| x0) = (((A <<< sh) ||| x1) <<< sh) ||| x0 := by
  have hsh2 : sh <<< 1 = sh + sh := by
    rw [Nat.shiftLeft_eq]
    change sh * 2 = sh + sh
    omega
  rw [hsh2]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h1 : k ≥ sh
  · by_cases h2 : k ≥ sh + sh
    · have hsub1 : k - sh ≥ sh := by omega
      have hsub2 : k - (sh + sh) = k - sh - sh := by omega
      simp [h1, h2, hsub1, hsub2, Bool.or_assoc]
    · have hsub1 : ¬ (k - sh ≥ sh) := by omega
      simp [h1, h2, hsub1]
  · have h2 : ¬ (k ≥ sh + sh) := by omega
    simp [h1, h2]

private theorem packSeq_packPairsGo (sh : Nat) :
    ∀ (xs : List Nat),
      packSeq (sh <<< 1) (packPairsGo sh xs none) = packSeq sh xs ∧
      ∀ a : Nat, packSeq (sh <<< 1) (packPairsGo sh xs (some a)) = (packSeq sh xs <<< sh) ||| a := by
  intro xs
  induction xs with
  | nil =>
      refine ⟨rfl, fun a => ?_⟩
      change ((0 <<< (sh <<< 1)) ||| a) = ((0 <<< sh) ||| a)
      simp
  | cons x tl ih =>
      refine ⟨ih.2 x, fun a => ?_⟩
      change packSeq (sh <<< 1) (forceNat ((x <<< sh) ||| a) fun p => p :: packPairsGo sh tl none) =
        (((packSeq sh tl <<< sh) ||| x) <<< sh) ||| a
      rw [forceNat_eq]
      change (packSeq (sh <<< 1) (packPairsGo sh tl none) <<< (sh <<< 1)) ||| ((x <<< sh) ||| a) =
        (((packSeq sh tl <<< sh) ||| x) <<< sh) ||| a
      rw [ih.1]
      exact shift_or_pair_assoc (packSeq sh tl) x a sh

theorem packBalancedGo_eq (fuel : Nat) :
    ∀ (sh : Nat) (xs : List Nat), packBalancedGo fuel sh xs = packSeq sh xs := by
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
      intro sh xs
      cases xs with
      | nil => rfl
      | cons x0 tl =>
          cases tl with
          | nil =>
              change x0 = (0 <<< sh) ||| x0
              simp
          | cons x1 rest =>
              change forceNat (sh <<< 1) (fun sh2 => packBalancedGo f sh2 (packPairsStep sh (x0 :: x1 :: rest))) =
                packSeq sh (x0 :: x1 :: rest)
              rw [forceNat_eq, ih]
              exact (packSeq_packPairsGo sh (x0 :: x1 :: rest)).1

theorem packLeaves160_eq (xs : List Nat) :
    packLeaves160 xs = packSeq 160 xs :=
  packBalancedGo_eq 13 160 xs

def fastToSimdState : FastChunkState → SimdChunkState
  | .waiting p rem sh nL lR lB =>
      .waiting p rem sh nL (packSeq 160 lR) (packSeq 160 lB)
  | .active p rem rM bM mR mB todo sh nL lR lB =>
      .active p rem rM bM mR mB todo sh nL (packSeq 160 lR) (packSeq 160 lB)

theorem finishLeafV3_sim (sharedTrie : NatTrie) (nextP remP : Nat)
    (todo : List SimdTreeCont) (shIdx nL : Nat) (lR lB : List Nat) :
    Option.map fastToSimdState (finishLeafV3 sharedTrie nextP remP todo shIdx nL lR lB) =
      finishLeafSimdV4 sharedTrie nextP remP todo shIdx nL (packSeq 160 lR) (packSeq 160 lB) := by
  unfold finishLeafV3 finishLeafSimdV4
  cases unwindSharedV3 sharedTrie todo shIdx <;> rfl

theorem stepActiveV3_sim (N maxPairRk : Nat) (sharedTrie nextTrie : NatTrie)
    (nextP remP rMask bMask matR matB : Nat) (todo : List SimdTreeCont)
    (shIdx nL : Nat) (lR lB : List Nat) (w : Nat) :
    Option.map fastToSimdState
      (stepActiveV3 N maxPairRk sharedTrie nextTrie nextP remP rMask bMask matR matB todo shIdx nL lR lB w) =
    stepActiveSimd N maxPairRk sharedTrie nextTrie nextP remP rMask bMask matR matB todo shIdx nL
      (packSeq 160 lR) (packSeq 160 lB) w := by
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
              · exact finishLeafV3_sim ..
          · dsimp only
            cases trieGetFast nextTrie ((w >>> 5) &&& 65535)
            · rfl
            · dsimp only
              cases checkSubIsoV4 N maxPairRk matR matB _ ((w >>> 4) &&& 1) (w >>> 21)
              · rfl
              · exact finishLeafV3_sim ..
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
            · exact finishLeafV3_sim ..
    · dsimp only
      cases Nat.beq w 1
      · rfl
      · exact finishLeafV3_sim sharedTrie nextP remP todo shIdx (nL + 1) (rMask :: lR) (bMask :: lB)
  · dsimp only
    cases natBlt (w >>> 4) maxPairRk
    · rfl
    · dsimp only
      cases trieGetFast pairSymTrie18 (w >>> 4)
      · rfl
      · dsimp only
        cases Nat.beq ((rMask ||| bMask) &&& (1 <<< (w >>> 4))) 0 <;> rfl

theorem stepChunkV3_sim (N parPairCap maxPairRk : Nat)
    (parTrie sharedTrie nextTrie : NatTrie) (w : Nat) (st : FastChunkState) :
    Option.map fastToSimdState (stepChunkV3 N parPairCap maxPairRk parTrie sharedTrie nextTrie w st) =
      stepChunkSimd N parPairCap maxPairRk parTrie sharedTrie nextTrie w (fastToSimdState st) := by
  cases st with
  | active => exact stepActiveV3_sim ..
  | waiting pIdx remP shIdx nL lR lB =>
      cases remP with
      | zero => rfl
      | succ rem1 =>
          unfold stepChunkV3 stepChunkSimd
          dsimp only [fastToSimdState]
          cases trieGetFast parTrie pIdx
          · rfl
          · dsimp only
            simp only [forceNat_eq]
            cases (Nat.beq (_ >>> 306) 0 &&
                   Nat.beq (gRMask18 _ >>> parPairCap) 0 &&
                   Nat.beq (gBMask18 _ >>> parPairCap) 0 &&
                   Nat.beq (gRMask18 _ &&& gBMask18 _) 0)
            · rfl
            · exact stepActiveV3_sim ..

theorem foldStep18_fast_sim (stepF : Nat → FastChunkState → Option FastChunkState)
    (stepS : Nat → SimdChunkState → Option SimdChunkState)
    (hsim : ∀ w st, Option.map fastToSimdState (stepF w st) = stepS w (fastToSimdState st))
    (ws : List Nat) :
    ∀ st : FastChunkState,
      Option.map fastToSimdState (foldStep18 stepF ws st) =
        foldStep18 stepS ws (fastToSimdState st) := by
  induction ws with
  | nil => intro st; rfl
  | cons w rest ih =>
      intro st
      have h1 : foldStep18 stepF (w :: rest) st =
          Option.casesOn (stepF w st) none (foldStep18 stepF rest) := rfl
      have h2 : foldStep18 stepS (w :: rest) (fastToSimdState st) =
          Option.casesOn (stepS w (fastToSimdState st)) none (foldStep18 stepS rest) := rfl
      rw [h1, h2, ← hsim w st]
      cases stepF w st with
      | none => rfl
      | some st1 => exact ih st1

theorem finishChunkV3_sim (n12 N maxPairRk maxTriRk endSh : Nat)
    (st : FastChunkState) (simdBlocks : List (List Nat)) :
    finishChunkV3 n12 N maxPairRk maxTriRk endSh st simdBlocks =
      finishChunkSimd n12 N maxPairRk maxTriRk endSh (fastToSimdState st) simdBlocks := by
  cases st with
  | active => rfl
  | waiting _ remP shIdx nL lR lB =>
      unfold finishChunkV3 finishChunkSimd
      dsimp only [fastToSimdState]
      simp only [forceNat_eq, packLeaves160_eq]

theorem foldTreeV3_sim (stepF : Nat → FastChunkState → Option FastChunkState)
    (stepS : Nat → SimdChunkState → Option SimdChunkState)
    (finF : FastChunkState → List (List Nat) → Bool)
    (finS : SimdChunkState → List (List Nat) → Bool)
    (hsim : ∀ w st, Option.map fastToSimdState (stepF w st) = stepS w (fastToSimdState st))
    (hfin : ∀ st blks, finF st blks = finS (fastToSimdState st) blks)
    (blks : List (List Nat)) :
    ∀ st : FastChunkState,
      foldTreeV3 stepF finF blks st = foldTreeThenSimd stepS finS blks (fastToSimdState st) := by
  induction blks with
  | nil => intro st; exact hfin st []
  | cons blk rest ih =>
      intro st
      cases blk with
      | nil => exact hfin st rest
      | cons w ws =>
          have h1 : foldTreeV3 stepF finF ((w :: ws) :: rest) st =
            @Option.casesOn FastChunkState (fun _ => Bool) (foldStep18 stepF (w :: ws) st) false
              (foldTreeV3 stepF finF rest) := rfl
          have h2 : foldTreeThenSimd stepS finS ((w :: ws) :: rest) (fastToSimdState st) =
            @Option.casesOn SimdChunkState (fun _ => Bool)
              (foldStep18 stepS (w :: ws) (fastToSimdState st)) false
              (foldTreeThenSimd stepS finS rest) := rfl
          rw [h1, h2, ← foldStep18_fast_sim stepF stepS hsim (w :: ws) st]
          cases foldStep18 stepF (w :: ws) st with
          | none => rfl
          | some st1 => exact ih st1

theorem verifyParentChunk18Simd_eq_fold (n startPar numPar startSh endSh : Nat)
    (parTrie sharedTrie nextTrie : NatTrie) (allBlocks : List (List Nat)) :
    verifyParentChunk18Simd n startPar numPar startSh endSh parTrie sharedTrie nextTrie allBlocks =
      (match Nat.ble n 17 with
       | false => false
       | true =>
           foldTreeThenSimd
             (stepChunkSimd (n + 1) (choose2Fast n) (choose2Fast (n + 1)) parTrie sharedTrie nextTrie)
             (finishChunkSimd (n * (n + 1)) (n + 1) (choose2Fast (n + 1)) (choose3Fast (n + 1)) endSh)
             allBlocks
             (.waiting startPar numPar startSh 0 0 0)) := by
  unfold verifyParentChunk18Simd
  cases Nat.ble n 17 with
  | false => rfl
  | true =>
      dsimp only
      simp only [forceNat_eq]
      exact foldTreeV3_sim
        (stepChunkV3 (n + 1) (choose2Fast n) (choose2Fast (n + 1)) parTrie sharedTrie nextTrie)
        (stepChunkSimd (n + 1) (choose2Fast n) (choose2Fast (n + 1)) parTrie sharedTrie nextTrie)
        (finishChunkV3 (n * (n + 1)) (n + 1) (choose2Fast (n + 1)) (choose3Fast (n + 1)) endSh)
        (finishChunkSimd (n * (n + 1)) (n + 1) (choose2Fast (n + 1)) (choose3Fast (n + 1)) endSh)
        (fun w st => stepChunkV3_sim _ _ _ _ _ _ w st)
        (fun st blks => finishChunkV3_sim _ _ _ _ _ st blks)
        allBlocks
        (.waiting startPar numPar startSh 0 [] [])

end Erdos76.Lemma2Checker
