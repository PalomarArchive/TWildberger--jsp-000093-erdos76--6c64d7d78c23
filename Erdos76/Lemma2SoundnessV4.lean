module

public import Erdos76.Lemma2SoundnessSimd

/-!
# Soundness Bridge for V4 Multi-Kernel Accelerators (`verifySingleBatchSimd_sound`)

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves (`0` `sorry`s, `0` `native_decide`, standard axioms only):
1. Stream cursor equivalence (`PopRes.toOption`, `canonStream`, `popOptFastVecF_eq`).
2. Joint forbidden-lane quadtree equivalence (`forbidAt256_eq`, `forbid_and_zero_imp_nzSupport_sub`)
   and `buildQTabV3` ↔ `buildQTab` bisimulation.
3. Unconditional `qtabAt1024Fast_eq` and `loopEdgesQV3_eq`.
4. 32-bit even/odd SWAR objective equivalence (`checkHalf32_sound`, `checkObjectivesV4_imp_spec`)
   and `verifySingleBatchSimd_sound`.
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker Erdos76.Lemma2Checker
open scoped NNReal BigOperators

namespace Erdos76

section V4BatchSoundness

/-! ### 1. Monomorphic `PopRes` & `canonStream` Equivalence -/

def _root_.Erdos76.Lemma2Checker.PopRes.toOption : PopRes → Option (ℕ × List ℕ × List (List ℕ))
  | .none => none
  | .some w ws blks => some (w, ws, blks)

lemma popWordF_eq (ws : List ℕ) (blks : List (List ℕ)) :
    (popWordF ws blks).toOption = popWord ws blks := by
  cases ws with
  | cons w ws' => rfl
  | nil =>
      cases blks with
      | nil => rfl
      | cons b blks' =>
          cases b <;> rfl

lemma popSegChainF_eq (fuel : ℕ) :
    ∀ (acc : ℕ) (ws : List ℕ) (blks : List (List ℕ)),
      (popSegChainF fuel acc ws blks).toOption = popSegChain fuel acc ws blks := by
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
      intro acc ws blks
      have h1 : popSegChainF (f + 1) acc ws blks =
          (match popWordF ws blks with
           | .none => .none
           | .some sw ws1 blks1 =>
               let acc1 := acc + ((sw >>> 16) <<< (((sw >>> 2) &&& 0x3fff) <<< 4))
               match Nat.beq (sw &&& 1) 0 with
               | true => forceNat acc1 fun out => .some out ws1 blks1
               | false => popSegChainF f acc1 ws1 blks1) := rfl
      have h2 : popSegChain (f + 1) acc ws blks =
          (match popWord ws blks with
           | none => none
           | some (sw, ws1, blks1) =>
               forceNat (sw >>> 16) fun segVal =>
               forceNat (((sw >>> 2) &&& 0x3fff) <<< 4) fun shBits =>
               forceNat (acc + (segVal <<< shBits)) fun acc' =>
               match Nat.beq (sw &&& 1) 0 with
               | true => some (acc', ws1, blks1)
               | false => popSegChain f acc' ws1 blks1) := rfl
      rw [h1, h2, ← popWordF_eq ws blks]
      cases popWordF ws blks with
      | none => rfl
      | some sw ws1 blks1 =>
          dsimp only [PopRes.toOption]
          simp only [forceNat_eq]
          cases Nat.beq (sw &&& 1) 0
          · exact ih _ ws1 blks1
          · rfl

lemma popFastVecF_eq (ws : List ℕ) (blks : List (List ℕ)) :
    (popFastVecF ws blks).toOption = popFastVec ws blks := by
  unfold popFastVecF popFastVec
  rw [← popWordF_eq ws blks]
  cases popWordF ws blks with
  | none => rfl
  | some sw ws1 blks1 =>
      dsimp only [PopRes.toOption]
      simp only [forceNat_eq]
      cases Nat.beq (sw &&& 3) 0
      · dsimp only
        cases Nat.beq (sw &&& 1) 0
        · exact popSegChainF_eq 128 _ ws1 blks1
        · rfl
      · rfl

lemma popOptFastVecF_eq (pm bit : ℕ) (ws : List ℕ) (blks : List (List ℕ)) :
    (popOptFastVecF pm bit ws blks).toOption = popOptFastVec pm bit ws blks := by
  unfold popOptFastVecF popOptFastVec
  cases Nat.beq ((pm >>> bit) &&& 1) 1
  · rfl
  · exact popFastVecF_eq ws blks

def canonStream : List ℕ → List (List ℕ) → List ℕ × List (List ℕ)
  | [], (w :: ws) :: blks => (w :: ws, blks)
  | ws, blks => (ws, blks)

lemma popWord_canonStream (ws : List ℕ) (blks : List (List ℕ)) :
    popWord (canonStream ws blks).1 (canonStream ws blks).2 = popWord ws blks := by
  cases ws with
  | cons w ws' => rfl
  | nil =>
      cases blks with
      | nil => rfl
      | cons b blks' =>
          cases b <;> rfl

lemma curIsEmpty_canonStream (ws : List ℕ) (blks : List (List ℕ)) :
    curIsEmpty (canonStream ws blks).1 (canonStream ws blks).2 = curIsEmpty ws blks := by
  cases ws with
  | cons w ws' => rfl
  | nil =>
      cases blks with
      | nil => rfl
      | cons b blks' =>
          cases b <;> rfl

lemma peekRkF_of_popWord_none {ws : List ℕ} {blks : List (List ℕ)}
    (h : popWord ws blks = none) :
    peekRkF ws blks = 2048 := by
  cases ws with
  | cons w ws' => cases h
  | nil =>
      cases blks with
      | nil => rfl
      | cons b blks' =>
          cases b with
          | nil => rfl
          | cons w ws' => cases h

lemma peekRkF_of_popWord_some {ws : List ℕ} {blks : List (List ℕ)}
    {hdr : ℕ} {ws0 : List ℕ} {blks0 : List (List ℕ)}
    (h : popWord ws blks = some (hdr, ws0, blks0)) :
    peekRkF ws blks = (hdr &&& 1023) ∧ canonStream ws blks = (hdr :: ws0, blks0) := by
  cases ws with
  | cons w ws' =>
      change some (w, ws', blks) = some (hdr, ws0, blks0) at h
      injection h with hp
      injection hp with h1 hp2
      injection hp2 with h2 h3
      subst h1; subst h2; subst h3
      exact ⟨rfl, rfl⟩
  | nil =>
      cases blks with
      | nil => cases h
      | cons b blks' =>
          cases b with
          | nil => cases h
          | cons w ws' =>
              change some (w, ws', blks') = some (hdr, ws0, blks0) at h
              injection h with hp
              injection hp with h1 hp2
              injection hp2 with h2 h3
              subst h1; subst h2; subst h3
              exact ⟨rfl, rfl⟩

lemma and_1023_beq_2048 (hdr : ℕ) : Nat.beq (hdr &&& 1023) 2048 = false := by
  have hlt : hdr &&& 1023 < 1024 := by
    have h10 : (1023 : ℕ) = 2 ^ 10 - 1 := rfl
    rw [h10, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  cases hb : Nat.beq (hdr &&& 1023) 2048 with
  | false => rfl
  | true =>
      have heq := Nat.eq_of_beq_eq_true hb
      omega

/-! ### 2. `ForbidPairQ` ↔ `AvailQ` & Forbidden-Lane Bitwise Equivalence -/

private noncomputable def forbidAt16 (hq : ForbidPairQ) (e low15K : ℕ) : ForbidPairQ :=
  let defLeaf := ForbidPairQ.leaf low15K low15K
  @ForbidPairQ.casesOn (fun _ => ForbidPairQ) hq defLeaf (fun _ _ => defLeaf) fun c0 c1 c2 c3 =>
    @ForbidPairQ.casesOn (fun _ => ForbidPairQ) (fpick4 (e >>> 2) c0 c1 c2 c3) defLeaf
      (fun _ _ => defLeaf) fun d0 d1 d2 d3 =>
      @ForbidPairQ.casesOn (fun _ => ForbidPairQ) (fpick4 e d0 d1 d2 d3) defLeaf
        (fun r b => .leaf r b) (fun _ _ _ _ => defLeaf)

private noncomputable def availAt16V4 (hq : AvailQ) (e : ℕ) : ℕ :=
  match hq with
  | .node c0 c1 c2 c3 =>
      match apick4 (e >>> 2) c0 c1 c2 c3 with
      | .node d0 d1 d2 d3 =>
          match apick4 e d0 d1 d2 d3 with
          | .leaf v => v
          | _ => 0
      | _ => 0
  | _ => 0

private lemma buildForbidPair16_spec (onesK low15K pR pB e : ℕ) :
    forbidAt16 (buildForbidPair16 onesK low15K pR pB) e low15K =
      .leaf (low15K - availAt16V4 (buildAvail16 onesK pR) e * 32767)
            (low15K - availAt16V4 (buildAvail16 onesK pB) e * 32767) ∧
    availAt16V4 (buildAvail16 onesK pR) e &&& onesK = availAt16V4 (buildAvail16 onesK pR) e ∧
    availAt16V4 (buildAvail16 onesK pB) e &&& onesK = availAt16V4 (buildAvail16 onesK pB) e := by
  unfold buildForbidPair16 buildAvail16 mkForbidLeaf forbidAt16 availAt16V4 fpick4 apick4
  simp only [forceNat_eq]
  have h_or : Nat.beq (pR ||| pB) 0 = (Nat.beq pR 0 && Nat.beq pB 0) := by
    cases hr : Nat.beq pR 0 <;> cases hb : Nat.beq pB 0
    · simp only [Bool.false_and]
      cases hor : Nat.beq (pR ||| pB) 0 with
      | false => rfl
      | true =>
          have h0 := Nat.eq_of_beq_eq_true hor
          have hr0 : pR = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.zero_testBit]
            have hk := congrArg (fun x => x.testBit k) h0
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
            exact hk.1
          rw [hr0] at hr; cases hr
    · simp only [Bool.false_and]
      cases hor : Nat.beq (pR ||| pB) 0 with
      | false => rfl
      | true =>
          have h0 := Nat.eq_of_beq_eq_true hor
          have hr0 : pR = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.zero_testBit]
            have hk := congrArg (fun x => x.testBit k) h0
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
            exact hk.1
          rw [hr0] at hr; cases hr
    · simp only [Bool.true_and]
      cases hor : Nat.beq (pR ||| pB) 0 with
      | false => rfl
      | true =>
          have h0 := Nat.eq_of_beq_eq_true hor
          have hb0 : pB = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.zero_testBit]
            have hk := congrArg (fun x => x.testBit k) h0
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
            exact hk.2
          rw [hb0] at hb; cases hb
    · rw [Nat.eq_of_beq_eq_true hr, Nat.eq_of_beq_eq_true hb]; rfl
  rw [h_or]
  cases hr : Nat.beq pR 0 <;> cases hb : Nat.beq pB 0
  · dsimp only
    cases Nat.beq ((e >>> 2) &&& 2) 0 <;> cases Nat.beq ((e >>> 2) &&& 1) 0 <;>
      cases Nat.beq (e &&& 2) 0 <;> cases Nat.beq (e &&& 1) 0 <;>
      dsimp only <;> simp [Nat.and_assoc]
  · have hb0 : pB = 0 := Nat.eq_of_beq_eq_true hb
    subst hb0
    dsimp only
    cases Nat.beq ((e >>> 2) &&& 2) 0 <;> cases Nat.beq ((e >>> 2) &&& 1) 0 <;>
      cases Nat.beq (e &&& 2) 0 <;> cases Nat.beq (e &&& 1) 0 <;>
      dsimp only <;> simp [Nat.and_assoc]
  · have hr0 : pR = 0 := Nat.eq_of_beq_eq_true hr
    subst hr0
    dsimp only
    cases Nat.beq ((e >>> 2) &&& 2) 0 <;> cases Nat.beq ((e >>> 2) &&& 1) 0 <;>
      cases Nat.beq (e &&& 2) 0 <;> cases Nat.beq (e &&& 1) 0 <;>
      dsimp only <;> simp [Nat.and_assoc]
  · dsimp only; simp

private noncomputable def mkForbidPair256 (bm : BflyMasks) (onesK low15K maxPairRk accR accB : ℕ) :
    ForbidPairQ :=
  let h0 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 0 accR)   (compress160To16 bm maxPairRk 0 accB)
  let h1 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 16 accR)  (compress160To16 bm maxPairRk 16 accB)
  let h2 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 32 accR)  (compress160To16 bm maxPairRk 32 accB)
  let h3 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 48 accR)  (compress160To16 bm maxPairRk 48 accB)
  let h4 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 64 accR)  (compress160To16 bm maxPairRk 64 accB)
  let h5 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 80 accR)  (compress160To16 bm maxPairRk 80 accB)
  let h6 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 96 accR)  (compress160To16 bm maxPairRk 96 accB)
  let h7 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 112 accR) (compress160To16 bm maxPairRk 112 accB)
  let h8 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 128 accR) (compress160To16 bm maxPairRk 128 accB)
  let h9 := buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk 144 accR) (compress160To16 bm maxPairRk 144 accB)
  .node (.node h0 h1 h2 h3) (.node h4 h5 h6 h7) (.node h8 h9 .zero .zero) .zero

private noncomputable def mkAvail256V4 (bm : BflyMasks) (onesK maxPairRk acc : ℕ) : AvailQ :=
  let h0 := buildAvail16 onesK (compress160To16 bm maxPairRk 0 acc)
  let h1 := buildAvail16 onesK (compress160To16 bm maxPairRk 16 acc)
  let h2 := buildAvail16 onesK (compress160To16 bm maxPairRk 32 acc)
  let h3 := buildAvail16 onesK (compress160To16 bm maxPairRk 48 acc)
  let h4 := buildAvail16 onesK (compress160To16 bm maxPairRk 64 acc)
  let h5 := buildAvail16 onesK (compress160To16 bm maxPairRk 80 acc)
  let h6 := buildAvail16 onesK (compress160To16 bm maxPairRk 96 acc)
  let h7 := buildAvail16 onesK (compress160To16 bm maxPairRk 112 acc)
  let h8 := buildAvail16 onesK (compress160To16 bm maxPairRk 128 acc)
  let h9 := buildAvail16 onesK (compress160To16 bm maxPairRk 144 acc)
  .node (.node h0 h1 h2 h3) (.node h4 h5 h6 h7) (.node h8 h9 .zero .zero) .zero

private lemma forceFPQ_eq {β : Type} (fq : ForbidPairQ) (k : ForbidPairQ → β) :
    forceFPQ fq k = k fq := by
  cases fq <;> rfl

private lemma forceQTab_eq {β : Type} (qt : QTab) (k : QTab → β) :
    forceQTab qt k = k qt := by
  cases qt <;> rfl

private lemma ones16Fast_eq (k0 : ℕ) : ones16Fast k0 = ones16Loop k0 := by
  induction k0 with
  | zero => rfl
  | succ m ih =>
      have h1 : ones16Fast (m + 1) = ones16Fast m + (1 <<< (16 * m)) := rfl
      have h2 : ones16Loop (m + 1) = forceNat (ones16Loop m + (1 <<< (16 * m))) (fun r => r) := rfl
      rw [h1, h2, forceNat_eq, ih]

private lemma forceAvailQV4_eq {β : Type} (aq : AvailQ) (k : AvailQ → β) :
    forceAvailQ aq k = k aq := by
  cases aq <;> rfl

private lemma withBflyMasksV4_eq {β : Type} (K : ℕ) (k : BflyMasks → β) :
    withBflyMasks K k = k (makeBflyMasks K) := by
  unfold withBflyMasks
  cases makeBflyMasks K
  dsimp only
  simp only [forceNat_eq]

private lemma withForbidPair16_eq {β : Type} (bm : BflyMasks) (onesK low15K maxPairRk sh accR accB : ℕ)
    (k : ForbidPairQ → β) :
    withForbidPair16 bm onesK low15K maxPairRk sh accR accB k =
      k (buildForbidPair16 onesK low15K (compress160To16 bm maxPairRk sh accR)
           (compress160To16 bm maxPairRk sh accB)) := by
  unfold withForbidPair16 buildForbidPair16 withForbidLeaf mkForbidLeaf
  simp only [forceNat_eq]
  cases Nat.beq (compress160To16 bm maxPairRk sh accR ||| compress160To16 bm maxPairRk sh accB) 0 <;> rfl

private lemma withForbidPair256_eq {β : Type} (bm : BflyMasks) (onesK low15K maxPairRk accR accB : ℕ)
    (k : ForbidPairQ → β) :
    withForbidPair256 bm onesK low15K maxPairRk accR accB k =
      k (mkForbidPair256 bm onesK low15K maxPairRk accR accB) := by
  unfold withForbidPair256 mkForbidPair256
  simp only [withForbidPair16_eq]

private lemma withAvail256V4_eq {β : Type} (bm : BflyMasks) (onesK maxPairRk acc : ℕ)
    (k : AvailQ → β) :
    withAvail256 bm onesK maxPairRk acc k = k (mkAvail256V4 bm onesK maxPairRk acc) := by
  unfold withAvail256 mkAvail256V4
  simp only [forceAvailQV4_eq]

private lemma forbidAt256_mk_spec (bm : BflyMasks) (onesK low15K maxPairRk accR accB e : ℕ) :
    forbidAt256 (mkForbidPair256 bm onesK low15K maxPairRk accR accB) e low15K =
      .leaf (low15K - availAt256 (mkAvail256V4 bm onesK maxPairRk accR) e * 32767)
            (low15K - availAt256 (mkAvail256V4 bm onesK maxPairRk accB) e * 32767) ∧
    availAt256 (mkAvail256V4 bm onesK maxPairRk accR) e &&& onesK =
      availAt256 (mkAvail256V4 bm onesK maxPairRk accR) e ∧
    availAt256 (mkAvail256V4 bm onesK maxPairRk accB) e &&& onesK =
      availAt256 (mkAvail256V4 bm onesK maxPairRk accB) e := by
  unfold mkForbidPair256 mkAvail256V4 forbidAt256 availAt256 fpick4 apick4
  cases Nat.beq ((e >>> 6) &&& 2) 0 <;> cases Nat.beq ((e >>> 6) &&& 1) 0 <;>
    cases Nat.beq ((e >>> 4) &&& 2) 0 <;> cases Nat.beq ((e >>> 4) &&& 1) 0 <;>
    dsimp only
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 144 accR) (compress160To16 bm maxPairRk 144 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 128 accR) (compress160To16 bm maxPairRk 128 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 112 accR) (compress160To16 bm maxPairRk 112 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 96 accR) (compress160To16 bm maxPairRk 96 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 80 accR) (compress160To16 bm maxPairRk 80 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 64 accR) (compress160To16 bm maxPairRk 64 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 48 accR) (compress160To16 bm maxPairRk 48 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 32 accR) (compress160To16 bm maxPairRk 32 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 16 accR) (compress160To16 bm maxPairRk 16 accB) e
  · exact buildForbidPair16_spec onesK low15K (compress160To16 bm maxPairRk 0 accR) (compress160To16 bm maxPairRk 0 accB) e

private lemma ones16Spec_testBit_iff {K k : ℕ}
    (h : (ones16Spec K).testBit k = true) :
    ∃ l < K, k = 16 * l := by
  have hlt_pow : ones16Spec K < 2 ^ (16 * K) := by
    rw [ones16Spec_eq_packSlots]
    exact packSlots_lt fun _ _ => by decide
  have hk_lt : k < 16 * K := by
    by_contra hge
    have hf : (ones16Spec K).testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_pow (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hf] at h; cases h
  let l := k / 16
  let r := k % 16
  have hl : l < K := by omega
  have hr : r < 16 := Nat.mod_lt k (by decide)
  have hk_eq : 16 * l + r = k := Nat.div_add_mod k 16
  have hex : ((ones16Spec K >>> (16 * l)) &&& (2 ^ 16 - 1)) = 1 := by
    rw [ones16Spec_eq_packSlots]
    exact packSlots_extract (fun _ _ => by decide) hl
  have htb := congrArg (fun x => x.testBit r) hex
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
    Nat.testBit_shiftRight, hk_eq, h] at htb
  have hr0 : r = 0 := by
    by_contra hne
    have h1f : (1 : ℕ).testBit r = false := by
      rw [show r = 1 + (r - 1) by omega, ← Nat.testBit_shiftRight]
      exact Nat.zero_testBit _
    rw [h1f] at htb; cases htb
  exact ⟨l, hl, by omega⟩

private lemma and_le_right_of_testBit (x m B : ℕ) (hm : m < 2 ^ B) :
    (x &&& m) < 2 ^ B := by
  by_contra hge
  have hmod : (x &&& m) = (x &&& m) % 2 ^ B := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < B
    · simp [hk]
    · simp only [hk, decide_false, Bool.false_and, Nat.testBit_and]
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.and_false]
  have hlt := Nat.mod_lt (x &&& m) (Nat.two_pow_pos B)
  omega

private lemma packSlots_of_and_ones16 {K av : ℕ} (hav : av &&& ones16Spec K = av) :
    av = packSlots 16 K (fun i => if av.testBit (16 * i) then 1 else 0) := by
  have hones_lt : ones16Spec K < 2 ^ (16 * K) := by
    rw [ones16Spec_eq_packSlots]
    exact packSlots_lt fun _ _ => by decide
  have hav_lt : av < 2 ^ (16 * K) := by
    rw [← hav]
    exact and_le_right_of_testBit av (ones16Spec K) (16 * K) hones_lt
  conv_lhs => rw [(Nat.mod_eq_of_lt hav_lt).symm, mod_two_pow_16_mul_eq_packSlots av K]
  refine packSlots_congr fun i hi => ?_
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 16
  · unfold slot16
    have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
    rw [h65, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr,
      Bool.true_and, Nat.testBit_shiftRight]
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.add_zero]
      cases av.testBit (16 * i) <;> rfl
    · have hnot : ¬ (∃ l < K, 16 * i + r = 16 * l) := by
        rintro ⟨l, _, heq⟩; omega
      have hof : (ones16Spec K).testBit (16 * i + r) = false := by
        cases ho : (ones16Spec K).testBit (16 * i + r)
        · rfl
        · exact (hnot (ones16Spec_testBit_iff ho)).elim
      have haf : av.testBit (16 * i + r) = false := by
        rw [← hav, Nat.testBit_and, hof, Bool.and_false]
      rw [haf]
      have h1f : (1 : ℕ).testBit r = false := by
        rw [show r = 1 + (r - 1) by omega, ← Nat.testBit_shiftRight]
        exact Nat.zero_testBit _
      cases av.testBit (16 * i) <;> simp [h1f]
  · have hpow16 : 2 ^ 16 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hsl : slot16 av i < 2 ^ r := lt_of_lt_of_le (slot16_lt av i) hpow16
    have hrhs : (if av.testBit (16 * i) then 1 else 0) < 2 ^ r := by
      have h1_16 : (if av.testBit (16 * i) then 1 else 0) < 2 ^ 16 := by
        cases av.testBit (16 * i) <;> decide
      exact lt_of_lt_of_le h1_16 hpow16
    rw [Nat.testBit_lt_two_pow hsl, Nat.testBit_lt_two_pow hrhs]

private lemma forbid_and_zero_imp_nzSupport_sub {K v av : ℕ}
    (hv : v &&& hi16Spec K = 0)
    (hav : av &&& ones16Spec K = av)
    (hforb : v &&& (ones16Spec K * 32767 - av * 32767) = 0) :
    nzSupport (ones16Spec K) (ones16Spec K * 32767) v &&& av =
      nzSupport (ones16Spec K) (ones16Spec K * 32767) v := by
  set onesK := ones16Spec K
  set low15K := onesK * 32767
  set fr := low15K - av * 32767
  have hfr_pack : fr = packSlots 16 K (fun i => 32767 - (if av.testBit (16 * i) then 1 else 0) * 32767) := by
    have h1 : low15K = packSlots 16 K (fun _ => 32767) := by
      dsimp [low15K, onesK]
      rw [Nat.mul_comm, ones16Spec_eq_packSlots, packSlots_const_mul]
    have h2 : av * 32767 = packSlots 16 K (fun i => (if av.testBit (16 * i) then 1 else 0) * 32767) := by
      conv_lhs => rw [packSlots_of_and_ones16 hav]
      rw [Nat.mul_comm, packSlots_const_mul]
      exact packSlots_congr fun i _ => Nat.mul_comm _ _
    dsimp [fr]
    rw [h1, h2]
    refine (packSlots_sub fun i _ => ?_).symm
    cases av.testBit (16 * i) <;> decide
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and]
  cases hnz : (nzSupport onesK low15K v).testBit k with
  | false => rfl
  | true =>
      rw [Bool.true_and]
      have hones_tb : onesK.testBit k = true := by
        unfold nzSupport at hnz
        rw [Nat.testBit_and, Bool.and_eq_true] at hnz
        exact hnz.2
      obtain ⟨l, hl, rfl⟩ := ones16Spec_testBit_iff hones_tb
      cases hav_l : av.testBit (16 * l) with
      | true => rfl
      | false =>
          exfalso
          have hfr_slot : ((fr >>> (16 * l)) &&& (2 ^ 16 - 1)) = 32767 := by
            rw [hfr_pack, packSlots_extract (fun i _ => by cases av.testBit (16 * i) <;> decide) hl]
            simp [hav_l]
          have hv_slot0 : slot16 v l = 0 := by
            have hv_lt := slot16_lt_32768_of_and_hi_zero hv hl
            apply Nat.eq_of_testBit_eq; intro r
            rw [Nat.zero_testBit]
            by_cases hr15 : r < 15
            · have hr16 : r < 16 := by omega
              have hfr_r : fr.testBit (16 * l + r) = true := by
                have htb := congrArg (fun x => x.testBit r) hfr_slot
                rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr16,
                  Bool.true_and, Nat.testBit_shiftRight] at htb
                have h32 : (32767 : ℕ).testBit r = true := by
                  have h32_eq : (32767 : ℕ) = 2 ^ 15 - 1 := rfl
                  rw [h32_eq]
                  have hm := Nat.testBit_mod_two_pow (2 ^ 15 - 1) 15 r
                  have : (2 ^ 15 - 1 : ℕ).testBit r = decide (r < 15) := by
                    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
                      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
                    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                  rw [this, decide_eq_true hr15]
                exact htb.trans h32
              have hvf := congrArg (fun x => x.testBit (16 * l + r)) hforb
              rw [Nat.testBit_and, hfr_r, Bool.and_true, Nat.zero_testBit] at hvf
              unfold slot16
              have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
              rw [h65, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
                decide_eq_true hr16, Bool.true_and, Nat.testBit_shiftRight, hvf]
            · have hpow15 : 2 ^ 15 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have hsl15 : slot16 v l < 2 ^ r := lt_of_lt_of_le hv_lt hpow15
              exact Nat.testBit_lt_two_pow hsl15
          -- Now `slot16 v l = 0` contradicts `hnz : (nzSupport onesK low15K v).testBit (16 * l) = true`!
          unfold nzSupport at hnz
          rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
            Nat.add_comm 15 (16 * l)] at hnz
          have hlow : low15K = packSlots 16 K (fun _ => 32767) := by
            dsimp [low15K, onesK]
            rw [Nat.mul_comm, ones16Spec_eq_packSlots, packSlots_const_mul]
          have hsum_lt : ∀ i < K, slot16 v i + 32767 < 2 ^ 16 := by
            intro i hi; have := slot16_lt_32768_of_and_hi_zero hv hi; omega
          have hmod : (v + low15K) % 2 ^ (16 * K) =
              packSlots 16 K (fun i => slot16 v i + 32767) := by
            rw [Nat.add_mod, mod_two_pow_16_mul_eq_packSlots v K, hlow,
              Nat.mod_eq_of_lt (packSlots_lt (fun _ _ => by decide)), ← packSlots_add,
              Nat.mod_eq_of_lt (packSlots_lt hsum_lt)]
          have hbit_lt : 16 * l + 15 < 16 * K := by omega
          have htb_mod : (v + low15K).testBit (16 * l + 15) =
              ((v + low15K) % 2 ^ (16 * K)).testBit (16 * l + 15) := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hbit_lt, Bool.true_and]
          have hsum_tb := hnz.1
          rw [htb_mod, hmod] at hsum_tb
          have hex := packSlots_extract hsum_lt hl
          have htb15 := congrArg (fun x => x.testBit 15) hex
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
            show decide (15 < 16) = true by decide, Bool.true_and, Nat.testBit_shiftRight,
            hv_slot0, Nat.zero_add] at htb15
          rw [hsum_tb] at htb15
          revert htb15; decide

private lemma checkNz2_of_forbid {K v av1 av2 : ℕ}
    (hv : v &&& hi16Spec K = 0)
    (hav1 : av1 &&& ones16Spec K = av1)
    (hav2 : av2 &&& ones16Spec K = av2)
    (hf1 : v &&& (ones16Spec K * 32767 - av1 * 32767) = 0)
    (hf2 : v &&& (ones16Spec K * 32767 - av2 * 32767) = 0) :
    checkNz2 (ones16Spec K) (ones16Spec K * 32767) v av1 av2 = true := by
  unfold checkNz2
  cases Nat.beq v 0
  · dsimp only
    rw [forceNat_eq, forbid_and_zero_imp_nzSupport_sub hv hav1 hf1,
      forbid_and_zero_imp_nzSupport_sub hv hav2 hf2]
    exact Nat.beq_refl _
  · rfl

private lemma checkNz3_of_forbid {K v av0 av1 av2 : ℕ}
    (hv : v &&& hi16Spec K = 0)
    (hav0 : av0 &&& ones16Spec K = av0)
    (hav1 : av1 &&& ones16Spec K = av1)
    (hav2 : av2 &&& ones16Spec K = av2)
    (hf0 : v &&& (ones16Spec K * 32767 - av0 * 32767) = 0)
    (hf1 : v &&& (ones16Spec K * 32767 - av1 * 32767) = 0)
    (hf2 : v &&& (ones16Spec K * 32767 - av2 * 32767) = 0) :
    checkNz3 (ones16Spec K) (ones16Spec K * 32767) v av0 av1 av2 = true := by
  unfold checkNz3
  cases Nat.beq v 0
  · dsimp only
    rw [forceNat_eq, forbid_and_zero_imp_nzSupport_sub hv hav0 hf0,
      forbid_and_zero_imp_nzSupport_sub hv hav1 hf1,
      forbid_and_zero_imp_nzSupport_sub hv hav2 hf2]
    exact Nat.beq_refl _
  · rfl

private lemma eq_zero_left_of_or {a b : ℕ} (h : a ||| b = 0) : a = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.zero_testBit]
  have hk := congrArg (fun x => x.testBit k) h
  simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
  exact hk.1

private lemma eq_zero_right_of_or {a b : ℕ} (h : a ||| b = 0) : b = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.zero_testBit]
  have hk := congrArg (fun x => x.testBit k) h
  simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
  exact hk.2

private lemma and_or_eq_zero {v a b c : ℕ} (h : v &&& (a ||| b ||| c) = 0) :
    v &&& a = 0 ∧ v &&& b = 0 ∧ v &&& c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro k <;>
    have hk := congrArg (fun x => x.testBit k) h <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢ <;>
    cases hv : v.testBit k <;> cases ha : a.testBit k <;> cases hb : b.testBit k <;>
    cases hc : c.testBit k <;> simp_all

/-! ### 3. `evalWildSlotV3`, `stepSlotQV3` & `buildQTabV3` Soundness -/

private lemma evalWildSlotV3_imp_spec {K pm e0 e1 e2 nRem1 fTot actE1 : ℕ}
    {bm : BflyMasks} {maxPairRk accR accB : ℕ}
    {ws0 : List ℕ} {blks0 : List (List ℕ)}
    {qt : QTab} {nOut fOut eOut : ℕ} {wsOut : List ℕ} {blksOut : List (List ℕ)}
    (hok : evalWildSlotV3 (hi16Spec K) pm
      (ones16Spec K * 32767 - availAt256 (mkAvail256V4 bm (ones16Spec K) maxPairRk accR) e0 * 32767)
      (ones16Spec K * 32767 - availAt256 (mkAvail256V4 bm (ones16Spec K) maxPairRk accB) e0 * 32767)
      (ones16Spec K * 32767 - availAt256 (mkAvail256V4 bm (ones16Spec K) maxPairRk accR) e1 * 32767)
      (ones16Spec K * 32767 - availAt256 (mkAvail256V4 bm (ones16Spec K) maxPairRk accB) e1 * 32767)
      (ones16Spec K * 32767 - availAt256 (mkAvail256V4 bm (ones16Spec K) maxPairRk accR) e2 * 32767)
      (ones16Spec K * 32767 - availAt256 (mkAvail256V4 bm (ones16Spec K) maxPairRk accB) e2 * 32767)
      nRem1 fTot actE1 ws0 blks0 = .some qt nOut fOut eOut wsOut blksOut) :
    evalWildSlot (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767) pm e0 e1 e2 nRem1 fTot actE1
      (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
      (mkAvail256V4 bm (ones16Spec K) maxPairRk accB) ws0 blks0 =
      some (qt, nOut, fOut, eOut, wsOut, blksOut) := by
  unfold evalWildSlotV3 at hok
  unfold evalWildSlot
  rw [← popOptFastVecF_eq pm 0 ws0 blks0]
  cases hp0 : popOptFastVecF pm 0 ws0 blks0 with
  | none => rw [hp0] at hok; cases hok
  | some wFR ws1 b1 =>
  rw [hp0] at hok; dsimp only [PopRes.toOption] at hok ⊢
  rw [← popOptFastVecF_eq pm 1 ws1 b1]
  cases hp1 : popOptFastVecF pm 1 ws1 b1 with
  | none => rw [hp1] at hok; cases hok
  | some wFB ws2 b2 =>
  rw [hp1] at hok; dsimp only [PopRes.toOption] at hok ⊢
  rw [← popOptFastVecF_eq pm 2 ws2 b2]
  cases hp2 : popOptFastVecF pm 2 ws2 b2 with
  | none => rw [hp2] at hok; cases hok
  | some yR0 ws3 b3 =>
  rw [hp2] at hok; dsimp only [PopRes.toOption] at hok ⊢
  rw [← popOptFastVecF_eq pm 3 ws3 b3]
  cases hp3 : popOptFastVecF pm 3 ws3 b3 with
  | none => rw [hp3] at hok; cases hok
  | some yB0 ws4 b4 =>
  rw [hp3] at hok; dsimp only [PopRes.toOption] at hok ⊢
  rw [← popOptFastVecF_eq pm 4 ws4 b4]
  cases hp4 : popOptFastVecF pm 4 ws4 b4 with
  | none => rw [hp4] at hok; cases hok
  | some yR1 ws5 b5 =>
  rw [hp4] at hok; dsimp only [PopRes.toOption] at hok ⊢
  rw [← popOptFastVecF_eq pm 5 ws5 b5]
  cases hp5 : popOptFastVecF pm 5 ws5 b5 with
  | none => rw [hp5] at hok; cases hok
  | some yB1 ws6 b6 =>
  rw [hp5] at hok; dsimp only [PopRes.toOption] at hok ⊢
  rw [← popOptFastVecF_eq pm 6 ws6 b6]
  cases hp6 : popOptFastVecF pm 6 ws6 b6 with
  | none => rw [hp6] at hok; cases hok
  | some yR2 ws7 b7 =>
  rw [hp6] at hok; dsimp only [PopRes.toOption] at hok ⊢
  rw [← popOptFastVecF_eq pm 7 ws7 b7]
  cases hp7 : popOptFastVecF pm 7 ws7 b7 with
  | none => rw [hp7] at hok; cases hok
  | some yB2 ws8 b8 =>
  rw [hp7] at hok; dsimp only [PopRes.toOption] at hok ⊢
  simp only [forceNat_eq] at hok ⊢
  set hiK := hi16Spec K
  set onesK := ones16Spec K
  set low15K := onesK * 32767
  set avR := mkAvail256V4 bm onesK maxPairRk accR
  set avB := mkAvail256V4 bm onesK maxPairRk accB
  set badHi := (wFR ||| wFB ||| yR0 ||| yB0 ||| yR1 ||| yB1 ||| yR2 ||| yB2 |||
    (wFR + yR0) ||| (wFR + yR0 + yR1) ||| (wFR + yR0 + yR1 + yR2) |||
    (wFB + yB0) ||| (wFB + yB0 + yB1) ||| (wFB + yB0 + yB1 + yB2) |||
    (fTot + wFR) ||| (fTot + wFR + wFB)) &&& hiK
  set fr0 := low15K - availAt256 avR e0 * 32767
  set fb0 := low15K - availAt256 avB e0 * 32767
  set fr1 := low15K - availAt256 avR e1 * 32767
  set fb1 := low15K - availAt256 avB e1 * 32767
  set fr2 := low15K - availAt256 avR e2 * 32767
  set fb2 := low15K - availAt256 avB e2 * 32767
  set badAv := ((wFR ||| yR1 ||| yR2) &&& fr0) |||
               ((wFR ||| yR0 ||| yR2) &&& fr1) |||
               ((wFR ||| yR0 ||| yR1) &&& fr2) |||
               ((wFB ||| yB1 ||| yB2) &&& fb0) |||
               ((wFB ||| yB0 ||| yB2) &&& fb1) |||
               ((wFB ||| yB0 ||| yB1) &&& fb2)
  cases hbad_b : Nat.beq (badHi ||| badAv) 0 with
  | false => rw [hbad_b] at hok; cases hok
  | true =>
      rw [hbad_b] at hok; dsimp only at hok
      injection hok with h1 h2 h3 h4 h5 h6
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
      have hbad0 := Nat.eq_of_beq_eq_true hbad_b
      have hhi0 : badHi = 0 := eq_zero_left_of_or hbad0
      have hav0 : badAv = 0 := eq_zero_right_of_or hbad0
      rw [hhi0, Nat.beq_refl]; dsimp only
      -- Extract individual `&&& hiK = 0` bounds from `badHi = 0`
      have h15 := (or_and_eq_zero hhi0).1
      have h14 := (or_and_eq_zero h15).1
      have h13 := (or_and_eq_zero h14).1
      have h12 := (or_and_eq_zero h13).1
      have h11 := (or_and_eq_zero h12).1
      have h10 := (or_and_eq_zero h11).1
      have h9 := (or_and_eq_zero h10).1
      have h8 := (or_and_eq_zero h9).1
      have hyB2_hi := (or_and_eq_zero h8).2
      have h7 := (or_and_eq_zero h8).1
      have hyR2_hi := (or_and_eq_zero h7).2
      have h6' := (or_and_eq_zero h7).1
      have hyB1_hi := (or_and_eq_zero h6').2
      have h5' := (or_and_eq_zero h6').1
      have hyR1_hi := (or_and_eq_zero h5').2
      have h4' := (or_and_eq_zero h5').1
      have hyB0_hi := (or_and_eq_zero h4').2
      have h3' := (or_and_eq_zero h4').1
      have hyR0_hi := (or_and_eq_zero h3').2
      have h2' := (or_and_eq_zero h3').1
      have hwFB_hi := (or_and_eq_zero h2').2
      have hwFR_hi := (or_and_eq_zero h2').1
      -- Extract individual `&&& fr / fb = 0` bounds from `badAv = 0`
      have a5 := eq_zero_left_of_or hav0
      have hb_fb2 := eq_zero_right_of_or hav0
      have a4 := eq_zero_left_of_or a5
      have hb_fb1 := eq_zero_right_of_or a5
      have a3 := eq_zero_left_of_or a4
      have hb_fb0 := eq_zero_right_of_or a4
      have a2 := eq_zero_left_of_or a3
      have hr_fr2 := eq_zero_right_of_or a3
      have hr_fr0 := eq_zero_left_of_or a2
      have hr_fr1 := eq_zero_right_of_or a2
      have ⟨hwFR_0_1, hyR2_0⟩ := or_and_eq_zero hr_fr0
      have ⟨hwFR_0, hyR1_0⟩ := or_and_eq_zero hwFR_0_1
      have ⟨hwFR_1_2, hyR2_1⟩ := or_and_eq_zero hr_fr1
      have ⟨hwFR_1, hyR0_1⟩ := or_and_eq_zero hwFR_1_2
      have ⟨hwFR_2_1, hyR1_2⟩ := or_and_eq_zero hr_fr2
      have ⟨hwFR_2, hyR0_2⟩ := or_and_eq_zero hwFR_2_1
      have ⟨hwFB_0_1, hyB2_0⟩ := or_and_eq_zero hb_fb0
      have ⟨hwFB_0, hyB1_0⟩ := or_and_eq_zero hwFB_0_1
      have ⟨hwFB_1_2, hyB2_1⟩ := or_and_eq_zero hb_fb1
      have ⟨hwFB_1, hyB0_1⟩ := or_and_eq_zero hwFB_1_2
      have ⟨hwFB_2_1, hyB1_2⟩ := or_and_eq_zero hb_fb2
      have ⟨hwFB_2, hyB0_2⟩ := or_and_eq_zero hwFB_2_1
      have ⟨_, har0, hab0⟩ := forbidAt256_mk_spec bm onesK low15K maxPairRk accR accB e0
      have ⟨_, har1, hab1⟩ := forbidAt256_mk_spec bm onesK low15K maxPairRk accR accB e1
      have ⟨_, har2, hab2⟩ := forbidAt256_mk_spec bm onesK low15K maxPairRk accR accB e2
      rw [checkNz3_of_forbid hwFR_hi har0 har1 har2 hwFR_0 hwFR_1 hwFR_2,
          checkNz3_of_forbid hwFB_hi hab0 hab1 hab2 hwFB_0 hwFB_1 hwFB_2,
          checkNz2_of_forbid hyR0_hi har1 har2 hyR0_1 hyR0_2,
          checkNz2_of_forbid hyB0_hi hab1 hab2 hyB0_1 hyB0_2,
          checkNz2_of_forbid hyR1_hi har0 har2 hyR1_0 hyR1_2,
          checkNz2_of_forbid hyB1_hi hab0 hab2 hyB1_0 hyB1_2,
          checkNz2_of_forbid hyR2_hi har0 har1 hyR2_0 hyR2_1,
          checkNz2_of_forbid hyB2_hi hab0 hab1 hyB2_0 hyB2_1]
      rfl

private lemma stepSlotQV3_imp_spec {K maxTriRk maxPairRk accR accB rk nRem fTot actE : ℕ}
    {bm : BflyMasks} {wsA wsB : List ℕ} {blksA blksB : List (List ℕ)}
    {qt : QTab} {nOut fOut eOut : ℕ} {wsOut : List ℕ} {blksOut : List (List ℕ)}
    (hstream : canonStream wsA blksA = canonStream wsB blksB)
    (hok : stepSlotQV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
      (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
      rk nRem fTot actE wsA blksA = .some qt nOut fOut eOut wsOut blksOut) :
    ∃ wsOutB blksOutB,
      canonStream wsOut blksOut = canonStream wsOutB blksOutB ∧
      stepSlotQ maxTriRk (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
        (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
        (mkAvail256V4 bm (ones16Spec K) maxPairRk accB)
        rk nRem fTot actE wsB blksB = some (qt, nOut, fOut, eOut, wsOutB, blksOutB) := by
  unfold stepSlotQV3 at hok
  unfold stepSlotQ
  cases nRem with
  | zero =>
      injection hok with h1 h2 h3 h4 h5 h6
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
      exact ⟨wsB, blksB, hstream, rfl⟩
  | succ nRem1 =>
      dsimp only at hok ⊢
      have hpop_eq : popWord wsA blksA = popWord wsB blksB := by
        rw [← popWord_canonStream wsA blksA, hstream, popWord_canonStream wsB blksB]
      cases hpopB : popWord wsB blksB with
      | none =>
          have hpopA : popWord wsA blksA = none := hpop_eq.trans hpopB
          rw [peekRkF_of_popWord_none hpopA] at hok
          cases hok
      | some pB =>
          rcases pB with ⟨hdr, ws0, blks0⟩
          have hpopA : popWord wsA blksA = some (hdr, ws0, blks0) := hpop_eq.trans hpopB
          obtain ⟨hpeek, hcanA⟩ := peekRkF_of_popWord_some hpopA
          rw [hpeek, and_1023_beq_2048 hdr] at hok
          dsimp only at hok ⊢
          simp only [forceNat_eq]
          cases hrk_b : Nat.beq rk (hdr &&& 1023) with
          | false =>
              rw [hrk_b] at hok; dsimp only at hok ⊢
              injection hok with h1 h2 h3 h4 h5 h6
              subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
              exact ⟨hdr :: ws0, blks0, hcanA, rfl⟩
          | true =>
              rw [hrk_b] at hok; dsimp only at hok ⊢
              have hpopF : popWordF wsA blksA = .some hdr ws0 blks0 := by
                have hopt := (popWordF_eq wsA blksA).trans hpopA
                cases hpw : popWordF wsA blksA with
                | none => rw [hpw] at hopt; cases hopt
                | some a b c =>
                    rw [hpw] at hopt
                    dsimp only [PopRes.toOption] at hopt
                    injection hopt with hp
                    injection hp with e1 ep2
                    injection ep2 with e2 e3
                    subst e1; subst e2; subst e3; rfl
              rw [hpopF] at hok; dsimp only at hok
              cases hlt_b : natBlt (hdr &&& 1023) maxTriRk with
              | false => rw [hlt_b] at hok; cases hok
              | true =>
                  rw [hlt_b] at hok; dsimp only at hok ⊢
                  rw [trieGetFast_eq] at hok
                  cases htr : trieGet triEdgesTrie18 (hdr &&& 1023) with
                  | none => rw [htr] at hok; cases hok
                  | some e24 =>
                      rw [htr] at hok; dsimp only at hok ⊢
                      simp only [forceNat_eq] at hok ⊢
                      set e0 := e24 &&& 255
                      set e1 := (e24 >>> 8) &&& 255
                      set e2 := e24 >>> 16
                      have ⟨hfq0, har0, hab0⟩ := forbidAt256_mk_spec bm (ones16Spec K)
                        (ones16Spec K * 32767) maxPairRk accR accB e0
                      have ⟨hfq1, har1, hab1⟩ := forbidAt256_mk_spec bm (ones16Spec K)
                        (ones16Spec K * 32767) maxPairRk accR accB e1
                      have ⟨hfq2, har2, hab2⟩ := forbidAt256_mk_spec bm (ones16Spec K)
                        (ones16Spec K * 32767) maxPairRk accR accB e2
                      rw [hfq0, hfq1, hfq2] at hok
                      dsimp only at hok
                      set pm := hdr >>> 10
                      cases hpm1 : Nat.beq pm 1 with
                      | true =>
                          rw [hpm1] at hok; dsimp only at hok ⊢
                          rw [← popFastVecF_eq ws0 blks0]
                          cases hpv : popFastVecF ws0 blks0 with
                          | none => rw [hpv] at hok; cases hok
                          | some wFR ws1 blks1 =>
                              rw [hpv] at hok; dsimp only [PopRes.toOption] at hok ⊢
                              cases hchk : Nat.beq (((wFR ||| (fTot + wFR)) &&& hi16Spec K) |||
                                  (wFR &&& (_ ||| _ ||| _))) 0 with
                              | false => rw [hchk] at hok; cases hok
                              | true =>
                                  rw [hchk] at hok; dsimp only at hok
                                  injection hok with h1 h2 h3 h4 h5 h6
                                  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                                  have hz := Nat.eq_of_beq_eq_true hchk
                                  have hhi := eq_zero_left_of_or hz
                                  have hwFR_hi := (or_and_eq_zero hhi).1
                                  have ⟨hf0, hf1, hf2⟩ := and_or_eq_zero (eq_zero_right_of_or hz)
                                  rw [hhi, Nat.beq_refl,
                                    forbid_and_zero_imp_nzSupport_sub hwFR_hi har0 hf0,
                                    forbid_and_zero_imp_nzSupport_sub hwFR_hi har1 hf1,
                                    forbid_and_zero_imp_nzSupport_sub hwFR_hi har2 hf2,
                                    Nat.beq_refl]
                                  exact ⟨ws1, blks1, rfl, rfl⟩
                      | false =>
                      rw [hpm1] at hok; dsimp only at hok ⊢
                      cases hpm2 : Nat.beq pm 2 with
                      | true =>
                          rw [hpm2] at hok; dsimp only at hok ⊢
                          rw [← popFastVecF_eq ws0 blks0]
                          cases hpv : popFastVecF ws0 blks0 with
                          | none => rw [hpv] at hok; cases hok
                          | some wFB ws1 blks1 =>
                              rw [hpv] at hok; dsimp only [PopRes.toOption] at hok ⊢
                              cases hchk : Nat.beq (((wFB ||| (fTot + wFB)) &&& hi16Spec K) |||
                                  (wFB &&& (_ ||| _ ||| _))) 0 with
                              | false => rw [hchk] at hok; cases hok
                              | true =>
                                  rw [hchk] at hok; dsimp only at hok
                                  injection hok with h1 h2 h3 h4 h5 h6
                                  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                                  have hz := Nat.eq_of_beq_eq_true hchk
                                  have hhi := eq_zero_left_of_or hz
                                  have hwFB_hi := (or_and_eq_zero hhi).1
                                  have ⟨hf0, hf1, hf2⟩ := and_or_eq_zero (eq_zero_right_of_or hz)
                                  rw [hhi, Nat.beq_refl,
                                    forbid_and_zero_imp_nzSupport_sub hwFB_hi hab0 hf0,
                                    forbid_and_zero_imp_nzSupport_sub hwFB_hi hab1 hf1,
                                    forbid_and_zero_imp_nzSupport_sub hwFB_hi hab2 hf2,
                                    Nat.beq_refl]
                                  exact ⟨ws1, blks1, rfl, rfl⟩
                      | false =>
                      rw [hpm2] at hok; dsimp only at hok ⊢
                      cases hpm3 : Nat.beq pm 3 with
                      | true =>
                          rw [hpm3] at hok; dsimp only at hok ⊢
                          rw [← popFastVecF_eq ws0 blks0]
                          cases hpv1 : popFastVecF ws0 blks0 with
                          | none => rw [hpv1] at hok; cases hok
                          | some wFR ws1 blks1 =>
                          rw [hpv1] at hok; dsimp only [PopRes.toOption] at hok ⊢
                          rw [← popFastVecF_eq ws1 blks1]
                          cases hpv2 : popFastVecF ws1 blks1 with
                          | none => rw [hpv2] at hok; cases hok
                          | some wFB ws2 blks2 =>
                              rw [hpv2] at hok; dsimp only [PopRes.toOption] at hok ⊢
                              cases hchk : Nat.beq ((((wFR ||| wFB ||| (fTot + wFR) ||| (fTot + wFR + wFB)) &&& hi16Spec K) |||
                                  (wFR &&& (_ ||| _ ||| _))) ||| (wFB &&& (_ ||| _ ||| _))) 0 with
                              | false => rw [hchk] at hok; cases hok
                              | true =>
                                  rw [hchk] at hok; dsimp only at hok
                                  injection hok with h1 h2 h3 h4 h5 h6
                                  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
                                  have hz := Nat.eq_of_beq_eq_true hchk
                                  have hza := eq_zero_left_of_or hz
                                  have hzb := eq_zero_right_of_or hz
                                  have hhi := eq_zero_left_of_or hza
                                  have hzr := eq_zero_right_of_or hza
                                  have hhi2 := (or_and_eq_zero ((or_and_eq_zero hhi).1)).1
                                  have hwFR_hi := (or_and_eq_zero hhi2).1
                                  have hwFB_hi := (or_and_eq_zero hhi2).2
                                  have ⟨hfr0, hfr1, hfr2⟩ := and_or_eq_zero hzr
                                  have ⟨hfb0, hfb1, hfb2⟩ := and_or_eq_zero hzb
                                  rw [hhi, Nat.beq_refl,
                                    forbid_and_zero_imp_nzSupport_sub hwFR_hi har0 hfr0,
                                    forbid_and_zero_imp_nzSupport_sub hwFR_hi har1 hfr1,
                                    forbid_and_zero_imp_nzSupport_sub hwFR_hi har2 hfr2,
                                    forbid_and_zero_imp_nzSupport_sub hwFB_hi hab0 hfb0,
                                    forbid_and_zero_imp_nzSupport_sub hwFB_hi hab1 hfb1,
                                    forbid_and_zero_imp_nzSupport_sub hwFB_hi hab2 hfb2,
                                    Nat.beq_refl, Nat.beq_refl]
                                  exact ⟨ws2, blks2, rfl, rfl⟩
                      | false =>
                      rw [hpm3] at hok; dsimp only at hok ⊢
                      cases hpmW : (natBlt 0 pm && natBlt pm 256) with
                      | false => rw [hpmW] at hok; cases hok
                      | true =>
                          rw [hpmW] at hok; dsimp only at hok ⊢
                          exact ⟨wsOut, blksOut, rfl, evalWildSlotV3_imp_spec hok⟩

private lemma buildQTabV3_imp_spec {K maxTriRk maxPairRk accR accB : ℕ} {bm : BflyMasks}
    (depth : ℕ) :
    ∀ {baseRk span nRem fTot actE : ℕ} {wsA wsB : List ℕ} {blksA blksB : List (List ℕ)}
      {qt : QTab} {nOut fOut eOut : ℕ} {wsOut : List ℕ} {blksOut : List (List ℕ)},
      canonStream wsA blksA = canonStream wsB blksB →
      buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
        (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
        depth baseRk span nRem fTot actE wsA blksA = .some qt nOut fOut eOut wsOut blksOut →
      ∃ wsOutB blksOutB,
        canonStream wsOut blksOut = canonStream wsOutB blksOutB ∧
        buildQTab maxTriRk (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
          (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
          (mkAvail256V4 bm (ones16Spec K) maxPairRk accB)
          depth baseRk span nRem fTot actE wsB blksB = some (qt, nOut, fOut, eOut, wsOutB, blksOutB) := by
  induction depth with
  | zero =>
      intro baseRk span nRem fTot actE wsA wsB blksA blksB qt nOut fOut eOut wsOut blksOut hstr hok
      exact stepSlotQV3_imp_spec hstr hok
  | succ d ih =>
      intro baseRk span nRem fTot actE wsA wsB blksA blksB qt nOut fOut eOut wsOut blksOut hstr hok
      have h1 : buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
          (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
          (d + 1) baseRk span nRem fTot actE wsA blksA =
          (match nRem with
           | 0 => .some .zero 0 fTot actE wsA blksA
           | _ + 1 =>
               let prk := peekRkF wsA blksA
               match Nat.beq prk 2048 with
               | true => .none
               | false =>
                   match Nat.ble (baseRk + span) prk with
                   | true => .some .zero nRem fTot actE wsA blksA
                   | false =>
                       let sub := span >>> 2
                       let b1 := baseRk + sub
                       let b2 := b1 + sub
                       let b3 := b2 + sub
                       match buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                           (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                           d baseRk sub nRem fTot actE wsA blksA with
                       | .none => .none
                       | .some c0 n1 f1 e1 w1 bl1 =>
                       match buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                           (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                           d b1 sub n1 f1 e1 w1 bl1 with
                       | .none => .none
                       | .some c1 n2 f2 e2 w2 bl2 =>
                       match buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                           (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                           d b2 sub n2 f2 e2 w2 bl2 with
                       | .none => .none
                       | .some c2 n3 f3 e3 w3 bl3 =>
                       match buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                           (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                           d b3 sub n3 f3 e3 w3 bl3 with
                       | .none => .none
                       | .some c3 n4 f4 e4 w4 bl4 =>
                       forceQTab (mkQNode c0 c1 c2 c3) fun qn =>
                       .some qn n4 f4 e4 w4 bl4) := by
        cases nRem <;> rfl
      have h2 : buildQTab maxTriRk (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
          (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
          (mkAvail256V4 bm (ones16Spec K) maxPairRk accB)
          (d + 1) baseRk span nRem fTot actE wsB blksB =
          (match nRem with
           | 0 => some (.zero, 0, fTot, actE, wsB, blksB)
           | _ + 1 =>
               match popWord wsB blksB with
               | none => none
               | some (hdr, ws0, blks0) =>
                   let wsP := hdr :: ws0
                   match Nat.ble (baseRk + span) (hdr &&& 1023) with
                   | true => some (.zero, nRem, fTot, actE, wsP, blks0)
                   | false =>
                       forceNat (span >>> 2) fun sub =>
                       forceNat (baseRk + sub) fun b1 =>
                       forceNat (b1 + sub) fun b2 =>
                       forceNat (b2 + sub) fun b3 =>
                       match buildQTab maxTriRk (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accB)
                           d baseRk sub nRem fTot actE wsP blks0 with
                       | none => none
                       | some (c0, n1, f1, e1, w1, bl1) =>
                       match buildQTab maxTriRk (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accB)
                           d b1 sub n1 f1 e1 w1 bl1 with
                       | none => none
                       | some (c1, n2, f2, e2, w2, bl2) =>
                       match buildQTab maxTriRk (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accB)
                           d b2 sub n2 f2 e2 w2 bl2 with
                       | none => none
                       | some (c2, n3, f3, e3, w3, bl3) =>
                       match buildQTab maxTriRk (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accR)
                           (mkAvail256V4 bm (ones16Spec K) maxPairRk accB)
                           d b3 sub n3 f3 e3 w3 bl3 with
                       | none => none
                       | some (c3, n4, f4, e4, w4, bl4) =>
                       some (mkQNode c0 c1 c2 c3, n4, f4, e4, w4, bl4)) := by
        cases nRem <;> rfl
      rw [h1] at hok; rw [h2]
      cases nRem with
      | zero =>
          injection hok with e1 e2 e3 e4 e5 e6
          subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
          exact ⟨wsB, blksB, hstr, rfl⟩
      | succ nRem1 =>
          dsimp only at hok ⊢
          have hpop_eq : popWord wsA blksA = popWord wsB blksB := by
            rw [← popWord_canonStream wsA blksA, hstr, popWord_canonStream wsB blksB]
          cases hpopB : popWord wsB blksB with
          | none =>
              rw [peekRkF_of_popWord_none (hpop_eq.trans hpopB)] at hok
              cases hok
          | some pB =>
              rcases pB with ⟨hdr, ws0, blks0⟩
              obtain ⟨hpeek, hcanA⟩ := peekRkF_of_popWord_some (hpop_eq.trans hpopB)
              rw [hpeek, and_1023_beq_2048 hdr] at hok
              dsimp only at hok ⊢
              cases hble : Nat.ble (baseRk + span) (hdr &&& 1023) with
              | true =>
                  rw [hble] at hok; dsimp only at hok ⊢
                  injection hok with e1 e2 e3 e4 e5 e6
                  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
                  exact ⟨hdr :: ws0, blks0, hcanA, rfl⟩
              | false =>
                  rw [hble] at hok; dsimp only at hok ⊢
                  simp only [forceNat_eq, forceQTab_eq] at hok ⊢
                  cases hc0 : buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                      (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                      d baseRk (span >>> 2) (nRem1 + 1) fTot actE wsA blksA with
                  | none => rw [hc0] at hok; cases hok
                  | some c0 n1 f1 e1 w1 bl1 =>
                  rw [hc0] at hok; dsimp only at hok
                  obtain ⟨w1B, bl1B, hstr1, hspec0⟩ :=
                    ih (wsB := hdr :: ws0) (blksB := blks0) hcanA hc0
                  rw [hspec0]; dsimp only
                  cases hc1 : buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                      (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                      d (baseRk + (span >>> 2)) (span >>> 2) n1 f1 e1 w1 bl1 with
                  | none => rw [hc1] at hok; cases hok
                  | some c1 n2 f2 e2 w2 bl2 =>
                  rw [hc1] at hok; dsimp only at hok
                  obtain ⟨w2B, bl2B, hstr2, hspec1⟩ := ih hstr1 hc1
                  rw [hspec1]; dsimp only
                  cases hc2 : buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                      (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                      d (baseRk + (span >>> 2) + (span >>> 2)) (span >>> 2) n2 f2 e2 w2 bl2 with
                  | none => rw [hc2] at hok; cases hok
                  | some c2 n3 f3 e3 w3 bl3 =>
                  rw [hc2] at hok; dsimp only at hok
                  obtain ⟨w3B, bl3B, hstr3, hspec2⟩ := ih hstr2 hc2
                  rw [hspec2]; dsimp only
                  cases hc3 : buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                      (mkForbidPair256 bm (ones16Spec K) (ones16Spec K * 32767) maxPairRk accR accB)
                      d (baseRk + (span >>> 2) + (span >>> 2) + (span >>> 2)) (span >>> 2) n3 f3 e3 w3 bl3 with
                  | none => rw [hc3] at hok; cases hok
                  | some c3 n4 f4 e4 w4 bl4 =>
                  rw [hc3] at hok; dsimp only at hok
                  obtain ⟨w4B, bl4B, hstr4, hspec3⟩ := ih hstr3 hc3
                  rw [hspec3]; dsimp only
                  injection hok with q1 q2 q3 q4 q5 q6
                  subst q1; subst q2; subst q3; subst q4; subst q5; subst q6
                  exact ⟨w4B, bl4B, hstr4, rfl⟩

/-! ### 4. `qtabAt1024Fast`, `sumEdgeIncGoV3`, `loopEdgesQV3` & `checkObjectivesV4` -/

lemma qtabAt1024Fast_eq (qt : QTab) (rk : ℕ) :
    qtabAt1024Fast qt rk = qtabAt1024 qt rk := by
  unfold qtabAt1024Fast qtabAt1024
  cases qt with
  | zero | leaf _ => rfl
  | node a0 a1 a2 a3 =>
      dsimp only
      cases qpick4 (rk >>> 8) a0 a1 a2 a3 with
      | zero | leaf _ => rfl
      | node b0 b1 b2 b3 =>
          dsimp only
          cases qpick4 (rk >>> 6) b0 b1 b2 b3 with
          | zero | leaf _ => rfl
          | node c0 c1 c2 c3 =>
              dsimp only
              cases qpick4 (rk >>> 4) c0 c1 c2 c3 with
              | zero | leaf _ => rfl
              | node d0 d1 d2 d3 =>
                  dsimp only
                  cases qpick4 (rk >>> 2) d0 d1 d2 d3 with
                  | zero | leaf _ => rfl
                  | node e0 e1 e2 e3 =>
                      dsimp only
                      cases qpick4 rk e0 e1 e2 e3 <;> rfl

lemma sumEdgeIncGoV3_eq (triTab : QTab) (rem : ℕ) :
    ∀ (inc lR lB wR wB ovf : ℕ),
      (match sumEdgeIncGoV3 triTab rem inc lR lB wR wB ovf with
       | .mk a b c d e => (a, b, c, d, e)) =
      sumEdgeIncGo triTab rem inc lR lB wR wB ovf := by
  induction rem with
  | zero => intros; rfl
  | succ r ih =>
      intro inc lR lB wR wB ovf
      have h1 : sumEdgeIncGoV3 triTab (r + 1) inc lR lB wR wB ovf =
          (let rk := inc &&& 1023
           forceNat (inc >>> 12) fun incPack1 =>
           @TriSimdRec.casesOn (fun _ => EdgeSumRes) (qtabAt1024Fast triTab rk)
             (sumEdgeIncGoV3 triTab r incPack1 lR lB wR wB ovf)
             (fun tR =>
               forceNat (lR + tR) fun lR1 =>
               sumEdgeIncGoV3 triTab r incPack1 lR1 lB wR wB (ovf ||| lR1))
             (fun tB =>
               forceNat (lB + tB) fun lB1 =>
               sumEdgeIncGoV3 triTab r incPack1 lR lB1 wR wB (ovf ||| lB1))
             (fun tR tB =>
               forceNat (lR + tR) fun lR1 =>
               forceNat (lB + tB) fun lB1 =>
               sumEdgeIncGoV3 triTab r incPack1 lR1 lB1 wR wB (ovf ||| lR1 ||| lB1))
             (fun tR tB yr0 yb0 yr1 yb1 yr2 yb2 =>
               let slot := (inc >>> 10) &&& 3
               let yr := @Bool.casesOn (fun _ => ℕ) (Nat.beq slot 0)
                 (@Bool.casesOn (fun _ => ℕ) (Nat.beq slot 1) yr2 yr1) yr0
               let yb := @Bool.casesOn (fun _ => ℕ) (Nat.beq slot 0)
                 (@Bool.casesOn (fun _ => ℕ) (Nat.beq slot 1) yb2 yb1) yb0
               forceNat (lR + tR) fun lR1 =>
               forceNat (lB + tB) fun lB1 =>
               forceNat (wR + yr) fun wR1 =>
               forceNat (wB + yb) fun wB1 =>
               sumEdgeIncGoV3 triTab r incPack1 lR1 lB1 wR1 wB1 (ovf ||| lR1 ||| lB1 ||| wR1 ||| wB1))) := rfl
      have h2 : sumEdgeIncGo triTab (r + 1) inc lR lB wR wB ovf =
          (forceNat (inc &&& 1023) fun rk =>
           forceNat (inc >>> 12) fun inc' =>
           match qtabAt1024 triTab rk with
           | .zero => sumEdgeIncGo triTab r inc' lR lB wR wB ovf
           | .fixedR tR =>
               forceNat (lR + tR) fun lR' =>
               forceNat (ovf ||| lR') fun ovf' =>
               sumEdgeIncGo triTab r inc' lR' lB wR wB ovf'
           | .fixedB tB =>
               forceNat (lB + tB) fun lB' =>
               forceNat (ovf ||| lB') fun ovf' =>
               sumEdgeIncGo triTab r inc' lR lB' wR wB ovf'
           | .fixedRB tR tB =>
               forceNat (lR + tR) fun lR' =>
               forceNat (lB + tB) fun lB' =>
               forceNat (ovf ||| lR' ||| lB') fun ovf' =>
               sumEdgeIncGo triTab r inc' lR' lB' wR wB ovf'
           | .full tR tB yr0 yb0 yr1 yb1 yr2 yb2 =>
               forceNat ((inc >>> 10) &&& 3) fun slot =>
               let yr := @Bool.casesOn (fun _ => ℕ) (Nat.beq slot 0)
                 (@Bool.casesOn (fun _ => ℕ) (Nat.beq slot 1) yr2 yr1) yr0
               let yb := @Bool.casesOn (fun _ => ℕ) (Nat.beq slot 0)
                 (@Bool.casesOn (fun _ => ℕ) (Nat.beq slot 1) yb2 yb1) yb0
               forceNat (lR + tR) fun lR' =>
               forceNat (lB + tB) fun lB' =>
               forceNat (wR + yr) fun wR' =>
               forceNat (wB + yb) fun wB' =>
               forceNat (ovf ||| lR' ||| lB' ||| wR' ||| wB') fun ovf' =>
               sumEdgeIncGo triTab r inc' lR' lB' wR' wB' ovf') := rfl
      rw [h1, h2]
      simp only [forceNat_eq, qtabAt1024Fast_eq]
      cases qtabAt1024 triTab (inc &&& 1023) <;> dsimp only <;> exact ih ..

lemma loopEdgesQV3_eq (nm2 hiK ceilVec : ℕ) (triTab : QTab) (rem : ℕ) :
    ∀ (e actMask totVec : ℕ),
      loopEdgesQV3 nm2 hiK ceilVec triTab rem e actMask totVec =
        loopEdgesQ nm2 hiK ceilVec triTab rem e actMask totVec := by
  induction rem with
  | zero => intros; rfl
  | succ r ih =>
      intro e actMask totVec
      have h1 : loopEdgesQV3 nm2 hiK ceilVec triTab (r + 1) e actMask totVec =
          (forceNat (e + 1) fun e1 =>
           forceNat (actMask >>> 1) fun actMask1 =>
           match Nat.beq (actMask &&& 1) 0 with
           | true => loopEdgesQV3 nm2 hiK ceilVec triTab r e1 actMask1 totVec
           | false =>
               match trieGetFast edgeIncTrie18 e with
               | none => none
               | some incPack =>
                   @EdgeSumRes.casesOn (fun _ => Option ℕ) (sumEdgeIncGoV3 triTab nm2 incPack 0 0 0 0 0)
                     fun lR lB wR wB ovf =>
                       forceNat (totVec + wR) fun totVec1 =>
                       match Nat.beq wR wB &&
                             Nat.beq ((lR ||| lB ||| wR ||| ovf ||| totVec1) &&& hiK) 0 &&
                             Nat.beq ((ceilVec - lR) &&& hiK) hiK &&
                             Nat.beq ((ceilVec - lB) &&& hiK) hiK with
                       | false => none
                       | true => loopEdgesQV3 nm2 hiK ceilVec triTab r e1 actMask1 totVec1) := rfl
      have h2 : loopEdgesQ nm2 hiK ceilVec triTab (r + 1) e actMask totVec =
          (forceNat (e + 1) fun e' =>
           forceNat (actMask >>> 1) fun actMask' =>
           match Nat.beq (actMask &&& 1) 0 with
           | true => loopEdgesQ nm2 hiK ceilVec triTab r e' actMask' totVec
           | false =>
               match trieGet edgeIncTrie18 e with
               | none => none
               | some incPack =>
                   @Prod.casesOn ℕ (ℕ × ℕ × ℕ × ℕ) (fun _ => Option ℕ)
                     (sumEdgeIncQ triTab nm2 incPack) fun lR p1 =>
                   @Prod.casesOn ℕ (ℕ × ℕ × ℕ) (fun _ => Option ℕ) p1 fun lB p2 =>
                   @Prod.casesOn ℕ (ℕ × ℕ) (fun _ => Option ℕ) p2 fun wR p3 =>
                   @Prod.casesOn ℕ ℕ (fun _ => Option ℕ) p3 fun wB ovf =>
                   forceNat (totVec + wR) fun totVec' =>
                   match Nat.beq wR wB &&
                         Nat.beq ((lR ||| lB ||| wR ||| ovf ||| totVec') &&& hiK) 0 &&
                         Nat.beq ((ceilVec - lR) &&& hiK) hiK &&
                         Nat.beq ((ceilVec - lB) &&& hiK) hiK with
                   | false => none
                   | true => loopEdgesQ nm2 hiK ceilVec triTab r e' actMask' totVec') := rfl
      rw [h1, h2]
      simp only [forceNat_eq, trieGetFast_eq]
      cases Nat.beq (actMask &&& 1) 0
      · dsimp only
        cases trieGet edgeIncTrie18 e with
        | none => rfl
        | some incPack =>
            dsimp only [sumEdgeIncQ]
            rw [← sumEdgeIncGoV3_eq triTab nm2 incPack 0 0 0 0 0]
            cases sumEdgeIncGoV3 triTab nm2 incPack 0 0 0 0 0 with
            | mk lR lB wR wB ovf =>
                dsimp only
                cases (Nat.beq wR wB &&
                       Nat.beq ((lR ||| lB ||| wR ||| ovf ||| (totVec + wR)) &&& hiK) 0 &&
                       Nat.beq ((ceilVec - lR) &&& hiK) hiK &&
                       Nat.beq ((ceilVec - lB) &&& hiK) hiK)
                · rfl
                · exact ih (e + 1) (actMask >>> 1) (totVec + wR)
      · exact ih (e + 1) (actMask >>> 1) totVec

private lemma ones32Loop_eq_packSlots (cnt : ℕ) :
    ones32Loop cnt = packSlots 32 cnt (fun _ => 1) := by
  induction cnt with
  | zero => rfl
  | succ m ih =>
      have hs : ones32Loop (m + 1) = ones32Loop m + (1 <<< (32 * m)) := rfl
      rw [hs, ih]
      unfold packSlots
      rw [Finset.sum_range_succ, Nat.shiftLeft_eq, Nat.one_mul]

private lemma and_mask16_32_eq_packSlots (x cnt : ℕ) :
    x &&& (packSlots 32 cnt (fun _ => 1) * 65535) =
      packSlots 32 cnt (fun m => slot16 x (2 * m)) := by
  have hm_pack : packSlots 32 cnt (fun _ => 1) * 65535 = packSlots 32 cnt (fun _ => 65535) := by
    rw [Nat.mul_comm, packSlots_const_mul]
  rw [hm_pack]
  have hm_lt : packSlots 32 cnt (fun _ => 65535) < 2 ^ (32 * cnt) :=
    packSlots_lt fun _ _ => by decide
  have hlhs_lt : (x &&& packSlots 32 cnt (fun _ => 65535)) < 2 ^ (32 * cnt) :=
    and_le_right_of_testBit x _ (32 * cnt) hm_lt
  have hrhs_lt : packSlots 32 cnt (fun m => slot16 x (2 * m)) < 2 ^ (32 * cnt) :=
    packSlots_lt fun m _ => lt_trans (slot16_lt x (2 * m)) (by decide)
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 32 * cnt
  · let m := k / 32
    let r := k % 32
    have hm : m < cnt := by omega
    have hr : r < 32 := Nat.mod_lt k (by decide)
    have hk_eq : 32 * m + r = k := Nat.div_add_mod k 32
    rw [← hk_eq, Nat.testBit_and]
    have hex_m := packSlots_extract (B := 32) (M := cnt) (f := fun _ => 65535)
      (fun _ _ => by decide) hm
    have htb_m := congrArg (fun v => v.testBit r) hex_m
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
      Nat.testBit_shiftRight] at htb_m
    have hex_r := packSlots_extract (B := 32) (M := cnt) (f := fun m => slot16 x (2 * m))
      (fun i _ => lt_trans (slot16_lt x (2 * i)) (by decide)) hm
    have htb_r := congrArg (fun v => v.testBit r) hex_r
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
      Nat.testBit_shiftRight] at htb_r
    rw [htb_m, htb_r]
    by_cases hr16 : r < 16
    · have h65_t : (65535 : ℕ).testBit r = true :=
        (show ∀ j < 16, (65535 : ℕ).testBit j = true by decide) r hr16
      rw [h65_t, Bool.and_true]
      unfold slot16
      have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
      rw [h65, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr16,
        Bool.true_and, Nat.testBit_shiftRight, show 16 * (2 * m) + r = 32 * m + r by ring]
    · have hpow16 : 2 ^ 16 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h65_f : (65535 : ℕ).testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 65535 < 2 ^ 16) hpow16)
      have hsl_f : (slot16 x (2 * m)).testBit r = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (slot16_lt x (2 * m)) hpow16)
      rw [h65_f, Bool.and_false, hsl_f]
  · have hpow : 2 ^ (32 * cnt) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlhs_lt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hrhs_lt hpow)]

private lemma checkHalf32_sound {n12 cnt dShift tShift : ℕ}
    (hn12 : n12 ≤ 306)
    (hd_lt : ∀ m < cnt, slot16 dShift (2 * m) < 32768)
    (ht_lt : ∀ m < cnt, slot16 tShift (2 * m) < 32768)
    (hok : checkHalf32 n12 cnt dShift tShift = true) :
    ∀ m < cnt, n12 * slot16 dShift (2 * m) < 12 * slot16 tShift (2 * m) := by
  unfold checkHalf32 at hok
  cases hc0 : Nat.beq cnt 0 with
  | true =>
      have : cnt = 0 := Nat.eq_of_beq_eq_true hc0
      subst this; intro _ hm; omega
  | false =>
      rw [hc0] at hok; dsimp only at hok
      simp only [forceNat_eq, ones32Loop_eq_packSlots] at hok
      rw [and_mask16_32_eq_packSlots dShift cnt, and_mask16_32_eq_packSlots tShift cnt] at hok
      have hhi_pack : (packSlots 32 cnt (fun _ => 1)) <<< 31 =
          packSlots 32 cnt (fun _ => 2 ^ 31) := by
        rw [Nat.shiftLeft_eq, Nat.mul_comm, packSlots_const_mul]
        exact packSlots_congr fun _ _ => Nat.mul_one _
      rw [hhi_pack] at hok
      have hA_pack : packSlots 32 cnt (fun _ => 2 ^ 31) +
          12 * packSlots 32 cnt (fun m => slot16 tShift (2 * m)) =
          packSlots 32 cnt (fun m => 2 ^ 31 + 12 * slot16 tShift (2 * m)) := by
        rw [packSlots_const_mul, ← packSlots_add]
      have hB_pack : n12 * packSlots 32 cnt (fun m => slot16 dShift (2 * m)) +
          packSlots 32 cnt (fun _ => 1) =
          packSlots 32 cnt (fun m => n12 * slot16 dShift (2 * m) + 1) := by
        rw [packSlots_const_mul, ← packSlots_add]
      rw [hA_pack, hB_pack] at hok
      have hle : ∀ m < cnt,
          n12 * slot16 dShift (2 * m) + 1 ≤ 2 ^ 31 + 12 * slot16 tShift (2 * m) := by
        intro m hm
        have := hd_lt m hm
        have : n12 * slot16 dShift (2 * m) ≤ 306 * 32767 := Nat.mul_le_mul hn12 (by omega)
        omega
      rw [← packSlots_sub hle] at hok
      have hsub_eq := Nat.eq_of_beq_eq_true hok
      let g : ℕ → ℕ := fun m =>
        2 ^ 31 + 12 * slot16 tShift (2 * m) - (n12 * slot16 dShift (2 * m) + 1)
      have hg_lt : ∀ m < cnt, g m < 2 ^ 32 := by
        intro m hm
        have := ht_lt m hm
        dsimp [g]; omega
      intro m hm
      have htb := congrArg (fun x => x.testBit (32 * m + 31)) hsub_eq
      rw [Nat.testBit_and] at htb
      have hhi_tb : (packSlots 32 cnt (fun _ => 2 ^ 31)).testBit (32 * m + 31) = true := by
        have hex := packSlots_extract (B := 32) (M := cnt) (f := fun _ => 2 ^ 31)
          (fun _ _ => by decide) hm
        have h31 := congrArg (fun v => v.testBit 31) hex
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
          show decide (31 < 32) = true by decide, Bool.true_and, Nat.testBit_shiftRight] at h31
        exact h31.trans (by decide)
      rw [hhi_tb, Bool.and_true] at htb
      have hex_g := packSlots_extract hg_lt hm
      have hg31 := congrArg (fun v => v.testBit 31) hex_g
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        show decide (31 < 32) = true by decide, Bool.true_and, Nat.testBit_shiftRight,
        htb] at hg31
      by_contra hnot
      have hg_small : g m < 2 ^ 31 := by dsimp [g]; omega
      rw [Nat.testBit_lt_two_pow hg_small] at hg31
      cases hg31

private lemma checkObjectivesSimd_of_lanes {n12 K : ℕ} :
    ∀ {dV tV : ℕ},
      dV >>> (16 * K) = 0 →
      tV >>> (16 * K) = 0 →
      (∀ l < K, 0 < slot16 dV l ∧ slot16 dV l < 32768 ∧ n12 * slot16 dV l < 12 * slot16 tV l) →
      checkObjectivesSimd n12 K dV tV = true := by
  induction K with
  | zero =>
      intro dV tV hd0 ht0 _
      simp only [Nat.mul_zero, Nat.shiftRight_zero] at hd0 ht0
      subst hd0; subst ht0
      rfl
  | succ k ih =>
      intro dV tV hd_sh ht_sh hlanes
      have hs : checkObjectivesSimd n12 (k + 1) dV tV =
          (forceNat (dV &&& 65535) fun d =>
           forceNat (tV &&& 65535) fun t =>
           match natBlt 0 d && natBlt d 32768 && natBlt (n12 * d) (12 * t) with
           | false => false
           | true =>
               forceNat (dV >>> 16) fun dV' =>
               forceNat (tV >>> 16) fun tV' =>
               checkObjectivesSimd n12 k dV' tV') := rfl
      rw [hs]
      simp only [forceNat_eq]
      obtain ⟨hp0, hlt0, hobj0⟩ := hlanes 0 (Nat.zero_lt_succ k)
      rw [slot16_zero_idx] at hp0 hlt0 hobj0
      rw [slot16_zero_idx] at hobj0
      rw [natBlt_eq_true_iff.mpr hp0, natBlt_eq_true_iff.mpr hlt0, natBlt_eq_true_iff.mpr hobj0]
      refine ih ?_ ?_ (fun l hl => ?_)
      · rw [← Nat.shiftRight_add, show 16 + 16 * k = 16 * (k + 1) by ring, hd_sh]
      · rw [← Nat.shiftRight_add, show 16 + 16 * k = 16 * (k + 1) by ring, ht_sh]
      · rw [slot16_shiftRight16, slot16_shiftRight16]
        exact hlanes (l + 1) (Nat.succ_lt_succ hl)

lemma checkObjectivesV4_imp_spec {n12 K dV tV : ℕ}
    (hok : checkObjectivesV4 n12 K (ones16Spec K * 32767) (hi16Spec K) dV tV = true) :
    checkObjectivesSimd n12 K dV tV = true := by
  unfold checkObjectivesV4 at hok
  cases hn_b : Nat.ble n12 306 with
  | false => rw [hn_b] at hok; exact hok
  | true =>
      rw [hn_b] at hok; dsimp only at hok
      have hn12 : n12 ≤ 306 := natBle_eq_true_iff.mp hn_b
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨⟨hd_sh_b, ht_sh_b⟩, hhi_b⟩, hpos_b⟩, heven_b⟩, hodd_b⟩
      have hd_sh : dV >>> (16 * K) = 0 := Nat.eq_of_beq_eq_true hd_sh_b
      have ht_sh : tV >>> (16 * K) = 0 := Nat.eq_of_beq_eq_true ht_sh_b
      have ⟨hd_hi, ht_hi⟩ := or_and_eq_zero (Nat.eq_of_beq_eq_true hhi_b)
      have hpos_eq := Nat.eq_of_beq_eq_true hpos_b
      have heven := checkHalf32_sound hn12
        (fun m hm => slot16_lt_32768_of_and_hi_zero hd_hi (by
          rw [Nat.shiftRight_eq_div_pow] at hm; change m < (K + 1) / 2 at hm; omega))
        (fun m hm => slot16_lt_32768_of_and_hi_zero ht_hi (by
          rw [Nat.shiftRight_eq_div_pow] at hm; change m < (K + 1) / 2 at hm; omega))
        heven_b
      have hodd := checkHalf32_sound hn12
        (fun m hm => by
          rw [slot16_shiftRight16]
          exact slot16_lt_32768_of_and_hi_zero hd_hi (by
            rw [Nat.shiftRight_eq_div_pow] at hm; change m < K / 2 at hm; omega))
        (fun m hm => by
          rw [slot16_shiftRight16]
          exact slot16_lt_32768_of_and_hi_zero ht_hi (by
            rw [Nat.shiftRight_eq_div_pow] at hm; change m < K / 2 at hm; omega))
        hodd_b
      refine checkObjectivesSimd_of_lanes hd_sh ht_sh fun l hl => ⟨?_,
        slot16_lt_32768_of_and_hi_zero hd_hi hl, ?_⟩
      · -- `0 < slot16 dV l` from `((dV + ones16Spec K * 32767) &&& hi16Spec K) = hi16Spec K`
        by_contra h0
        have hsl0 : slot16 dV l = 0 := by omega
        have hlow : ones16Spec K * 32767 = packSlots 16 K (fun _ => 32767) := by
          rw [Nat.mul_comm, ones16Spec_eq_packSlots, packSlots_const_mul]
        have hsum_lt : ∀ i < K, slot16 dV i + 32767 < 2 ^ 16 := by
          intro i hi; have := slot16_lt_32768_of_and_hi_zero hd_hi hi; omega
        have hmod : (dV + ones16Spec K * 32767) % 2 ^ (16 * K) =
            packSlots 16 K (fun i => slot16 dV i + 32767) := by
          rw [Nat.add_mod, mod_two_pow_16_mul_eq_packSlots dV K, hlow,
            Nat.mod_eq_of_lt (packSlots_lt (fun _ _ => by decide)), ← packSlots_add,
            Nat.mod_eq_of_lt (packSlots_lt hsum_lt)]
        have htb := congrArg (fun x => x.testBit (16 * l + 15)) hpos_eq
        rw [Nat.testBit_and, hi16Spec_testBit_15 hl, Bool.and_true] at htb
        have hbit_lt : 16 * l + 15 < 16 * K := by omega
        have htb_mod : (dV + ones16Spec K * 32767).testBit (16 * l + 15) =
            ((dV + ones16Spec K * 32767) % 2 ^ (16 * K)).testBit (16 * l + 15) := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hbit_lt, Bool.true_and]
        rw [htb_mod, hmod] at htb
        have hex := packSlots_extract hsum_lt hl
        have h15 := congrArg (fun v => v.testBit 15) hex
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
          show decide (15 < 16) = true by decide, Bool.true_and, Nat.testBit_shiftRight,
          hsl0, Nat.zero_add, htb] at h15
        revert h15; decide
      · -- Even / odd split for `l < K`
        by_cases hev : l % 2 = 0
        · have hl_eq : l = 2 * (l / 2) := by omega
          have hm : l / 2 < ((K + 1) >>> 1) := by
            rw [Nat.shiftRight_eq_div_pow]; change l / 2 < (K + 1) / 2; omega
          have := heven (l / 2) hm
          rwa [← hl_eq] at this
        · have hl_eq : l = 2 * (l / 2) + 1 := by omega
          have hm : l / 2 < (K >>> 1) := by
            rw [Nat.shiftRight_eq_div_pow]; change l / 2 < K / 2; omega
          have := hodd (l / 2) hm
          rwa [slot16_shiftRight16, slot16_shiftRight16, ← hl_eq] at this

/-! ### 5. Master V4 → Spec Implications (`verifySingleBatchSimd_sound`) -/

theorem verifySingleBatchSimd_imp_spec {n12 N maxPairRk maxTriRk K accR accB : ℕ}
    {simdBlocks : List (List ℕ)}
    (hok : verifySingleBatchSimd n12 N maxPairRk maxTriRk K accR accB simdBlocks = true) :
    verifySingleBatchSimdSpec n12 N maxPairRk maxTriRk K accR accB simdBlocks = true := by
  unfold verifySingleBatchSimd at hok
  unfold verifySingleBatchSimdSpec
  cases hK0 : Nat.beq K 0 with
  | true => rw [hK0] at hok; exact hok
  | false =>
      rw [hK0] at hok; dsimp only at hok ⊢
      cases hK4 : Nat.ble K 4096 with
      | false => rw [hK4] at hok; cases hok
      | true =>
          rw [hK4] at hok; dsimp only at hok ⊢
          rw [← popWordF_eq [] simdBlocks]
          cases hp1 : popWordF [] simdBlocks with
          | none => rw [hp1] at hok; cases hok
          | some nAct ws1 blks1 =>
              rw [hp1] at hok; dsimp only [PopRes.toOption] at hok ⊢
              rw [← popWordF_eq ws1 blks1]
              cases hp2 : popWordF ws1 blks1 with
              | none => rw [hp2] at hok; cases hok
              | some denomVec ws0 blks0 =>
                  rw [hp2] at hok; dsimp only [PopRes.toOption] at hok ⊢
                  simp only [forceNat_eq, ones16Fast_eq, ones16Loop_eq, ones16Spec_shiftLeft_15,
                    withBflyMasksV4_eq, withForbidPair256_eq, withAvail256V4_eq] at hok ⊢
                  cases hd0 : Nat.beq (denomVec &&& hi16Spec K) 0 with
                  | false => rw [hd0] at hok; cases hok
                  | true =>
                      rw [hd0] at hok; dsimp only at hok ⊢
                      cases hqt : buildQTabV3 maxTriRk (hi16Spec K) (ones16Spec K * 32767)
                          (mkForbidPair256 (makeBflyMasks K) (ones16Spec K) (ones16Spec K * 32767)
                            maxPairRk accR accB)
                          5 0 1024 nAct 0 0 ws0 blks0 with
                      | none => rw [hqt] at hok; cases hok
                      | some triTab nEnd fTot actE wsAfter blksAfter =>
                          rw [hqt] at hok; dsimp only at hok
                          obtain ⟨wsAfterB, blksAfterB, hstr_end, hqt_spec⟩ :=
                            buildQTabV3_imp_spec 5 rfl hqt
                          rw [hqt_spec]; dsimp only
                          have hempty_eq : curIsEmpty wsAfterB blksAfterB =
                              curIsEmpty wsAfter blksAfter := by
                            rw [← curIsEmpty_canonStream wsAfterB blksAfterB, ← hstr_end,
                              curIsEmpty_canonStream wsAfter blksAfter]
                          rw [hempty_eq]
                          cases hend : (Nat.beq nEnd 0 && curIsEmpty wsAfter blksAfter) with
                          | false => rw [hend] at hok; cases hok
                          | true =>
                              rw [hend] at hok; dsimp only at hok ⊢
                              rw [loopEdgesQV3_eq] at hok
                              cases hlp : loopEdgesQ (N - 2) (hi16Spec K) (hi16Spec K + denomVec)
                                  triTab maxPairRk 0 actE fTot with
                              | none => rw [hlp] at hok; cases hok
                              | some totVec =>
                                  rw [hlp] at hok; dsimp only at hok ⊢
                                  exact checkObjectivesV4_imp_spec hok

theorem verifySingleBatchSimd_sound {n N K accR accB : ℕ} {simdBlocks : List (List ℕ)}
    (hN : N ≤ 18)
    (hok : verifySingleBatchSimd (n * (n + 1)) N (choose2Fast N) (choose3Fast N) K accR accB
      simdBlocks = true) :
    ∀ l < K, ∀ G : SimpleGraph (Fin N),
      RespectsMasks ((accR >>> (160 * l)) &&& mask153) ((accB >>> (160 * l)) &&& mask153) G →
      ¬ (fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4) :=
  verifySingleBatchSimdSpec_sound hN (verifySingleBatchSimd_imp_spec hok)

end V4BatchSoundness

end Erdos76
