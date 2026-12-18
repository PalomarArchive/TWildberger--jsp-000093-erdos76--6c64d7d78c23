module

public import Erdos76.Lemma2SoundnessLP

/-!
# Soundness of `Lemma2Checker` SIMD Butterfly Batch Verifier (`verifySingleBatchSimd_sound`)

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Proves (`0` `sorry`s, `0` `native_decide`, standard axioms only):
1. 16-bit SWAR lane projection algebra (`slot16`, `ones16Loop_eq`, `slot16_add_of_and_hi_zero`,
   `nzSupport_testBit`, `ceil_sub_sound`, `checkObjectivesSimd_sound`).
2. `O(log₂ K)` SWAR butterfly bit-packing soundness (`repeatMask2Pow_testBit`, `bfly_step_sound`,
   `compress160To16_testBit`, `withAvail256_sound`).
3. 4-ary `QTab` decoder soundness (`buildQTab_sound`), incidence sum bijection
   (`sum_edgeInc_eq_sum_tri`, `sumEdgeIncGo_sound`, `loopEdgesQ_sound`), and full multi-leaf LP
   refutation (`verifySingleBatchSimd_sound`).
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker Erdos76.Lemma2Checker
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. 16-Bit SWAR Lane Algebra (`slot16`) -/

section SWARLaneAlgebra

/-- Extract 16-bit lane `l` from an arbitrary-precision SWAR integer `x`. -/
def slot16 (x l : ℕ) : ℕ :=
  (x >>> (16 * l)) &&& 65535

lemma slot16_zero (l : ℕ) : slot16 0 l = 0 := by
  simp [slot16]

lemma slot16_lt (x l : ℕ) : slot16 x l < 2 ^ 16 := by
  unfold slot16
  have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
  rw [h65, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

lemma slot16_zero_idx (x : ℕ) : slot16 x 0 = x &&& 65535 := by
  simp [slot16]

lemma slot16_shiftRight16 (x l : ℕ) : slot16 (x >>> 16) l = slot16 x (l + 1) := by
  unfold slot16
  rw [← Nat.shiftRight_add]
  have heq : 16 + 16 * l = 16 * (l + 1) := by ring
  rw [heq]

private lemma mod_mul_split (a P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q) :
    a % (P * Q) = a % P + ((a / P) % Q) * P := by
  have h1 : a = a % P + P * (a / P) := (Nat.mod_add_div a P).symm
  have h2 : a / P = (a / P) % Q + Q * ((a / P) / Q) := (Nat.mod_add_div (a / P) Q).symm
  have hlt : a % P + ((a / P) % Q) * P < P * Q := by
    have := Nat.mod_lt a hP
    have := Nat.mod_lt (a / P) hQ
    nlinarith
  have heq : a = (a % P + ((a / P) % Q) * P) + (P * Q) * ((a / P) / Q) := by
    calc a = a % P + P * ((a / P) % Q + Q * ((a / P) / Q)) := by rw [← h2]; exact h1
      _ = (a % P + ((a / P) % Q) * P) + (P * Q) * ((a / P) / Q) := by ring
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma mod_two_pow_16_mul_eq_packSlots (x M : ℕ) :
    x % 2 ^ (16 * M) = packSlots 16 M (slot16 x) := by
  induction M with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
      have hexp : 2 ^ (16 * (m + 1)) = 2 ^ (16 * m) * 2 ^ 16 := by
        rw [Nat.mul_succ, pow_add]
      rw [hexp, mod_mul_split x (2 ^ (16 * m)) (2 ^ 16) (Nat.two_pow_pos _) (Nat.two_pow_pos 16), ih]
      have hlast : ((x / 2 ^ (16 * m)) % 2 ^ 16) * 2 ^ (16 * m) =
          slot16 x m * 2 ^ (16 * m) := by
        refine congrArg (· * 2 ^ (16 * m)) ?_
        unfold slot16
        have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
        rw [h65, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      rw [hlast]
      unfold packSlots
      rw [Finset.sum_range_succ]

lemma slot16_mod (x M l : ℕ) (hl : l < M) :
    slot16 (x % 2 ^ (16 * M)) l = slot16 x l := by
  rw [mod_two_pow_16_mul_eq_packSlots]
  have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
  unfold slot16
  rw [h65]
  exact packSlots_extract (fun i _ => slot16_lt x i) hl

lemma or_and_eq_zero {a b m : ℕ} (h : (a ||| b) &&& m = 0) :
    a &&& m = 0 ∧ b &&& m = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro k <;>
    have hk := congrArg (fun x => x.testBit k) h <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢ <;>
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hm : m.testBit k <;>
    simp_all

lemma hi16Spec_testBit_15 {K l : ℕ} (hl : l < K) :
    (hi16Spec K).testBit (16 * l + 15) = true := by
  rw [hi16Spec_eq_packSlots, ← testBit_15_of_shift_and_65535,
    packSlots_extract (fun _ _ => by decide) hl]
  decide

lemma ones16Spec_testBit {K l : ℕ} (hl : l < K) :
    (ones16Spec K).testBit (16 * l) = true := by
  rw [ones16Spec_eq_packSlots]
  have hex := packSlots_extract (B := 16) (M := K) (f := fun _ => 1) (fun _ _ => by decide) hl
  have htb := congrArg (fun v => v.testBit 0) hex
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow] at htb
  have h0 : decide (0 < 16) = true := by decide
  rw [h0, Bool.true_and, Nat.testBit_shiftRight, Nat.add_zero] at htb
  exact htb

lemma slot16_lt_32768_of_and_hi_zero {x K l : ℕ}
    (hhi : x &&& hi16Spec K = 0) (hl : l < K) :
    slot16 x l < 32768 := by
  have htb0 : x.testBit (16 * l + 15) = false := by
    have h1 := congrArg (fun v => v.testBit (16 * l + 15)) hhi
    rw [Nat.testBit_and, hi16Spec_testBit_15 hl, Bool.and_true, Nat.zero_testBit] at h1
    exact h1
  have hsl_lt : slot16 x l < 65536 := slot16_lt x l
  have hsl_tb : (slot16 x l).testBit 15 = false := by
    unfold slot16
    have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
    rw [h65, testBit_15_of_shift_and_65535, htb0]
  have hsh_lt : (slot16 x l) >>> 15 < 2 := by
    rw [Nat.shiftRight_eq_div_pow]
    change slot16 x l / 32768 < 2
    omega
  have hsh_tb : ((slot16 x l) >>> 15).testBit 0 = false := by
    rw [Nat.testBit_shiftRight, Nat.add_zero, hsl_tb]
  have hsh0 : (slot16 x l) >>> 15 = 0 := by
    rcases (show (slot16 x l) >>> 15 = 0 ∨ (slot16 x l) >>> 15 = 1 by omega) with h0 | h1
    · exact h0
    · rw [h1] at hsh_tb; cases hsh_tb
  rw [Nat.shiftRight_eq_div_pow] at hsh0
  change slot16 x l / 32768 = 0 at hsh0
  omega

lemma slot16_add_of_and_hi_zero {a b K l : ℕ}
    (ha : a &&& hi16Spec K = 0) (hb : b &&& hi16Spec K = 0) (hl : l < K) :
    slot16 (a + b) l = slot16 a l + slot16 b l := by
  have hsum_lt : ∀ i < K, slot16 a i + slot16 b i < 2 ^ 16 := by
    intro i hi
    have := slot16_lt_32768_of_and_hi_zero ha hi
    have := slot16_lt_32768_of_and_hi_zero hb hi
    omega
  have hmod : (a + b) % 2 ^ (16 * K) = packSlots 16 K (fun i => slot16 a i + slot16 b i) := by
    rw [Nat.add_mod, mod_two_pow_16_mul_eq_packSlots a K, mod_two_pow_16_mul_eq_packSlots b K,
      ← packSlots_add, Nat.mod_eq_of_lt (packSlots_lt hsum_lt)]
  rw [← slot16_mod (a + b) K l hl, hmod]
  unfold slot16
  have h65 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
  rw [h65]
  exact packSlots_extract hsum_lt hl

private lemma ones16Loop_zero : ones16Loop 0 = 0 := rfl
private lemma ones16Loop_succ (m : ℕ) :
    ones16Loop (m + 1) = forceNat (ones16Loop m + (1 <<< (16 * m))) (fun r => r) := rfl

lemma ones16Loop_eq (K : ℕ) : ones16Loop K = ones16Spec K := by
  induction K with
  | zero => rfl
  | succ m ih =>
      rw [ones16Loop_succ, forceNat_eq, ih, ones16Spec]

lemma ones16Spec_shiftLeft_15 (K : ℕ) : (ones16Spec K) <<< 15 = hi16Spec K := by
  induction K with
  | zero => rfl
  | succ m ih =>
      rw [ones16Spec, hi16Spec, Nat.shiftLeft_eq, Nat.add_mul, ← Nat.shiftLeft_eq, ih]
      congr 1
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, pow_add]

lemma nzSupport_testBit {K v l : ℕ}
    (hv : v &&& hi16Spec K = 0) (hl : l < K) (hpos : 0 < slot16 v l) :
    (nzSupport (ones16Spec K) (ones16Spec K * 32767) v).testBit (16 * l) = true := by
  unfold nzSupport
  rw [Nat.testBit_and, ones16Spec_testBit hl, Bool.and_true, Nat.testBit_shiftRight,
    Nat.add_comm 15 (16 * l)]
  have hlow : ones16Spec K * 32767 = packSlots 16 K (fun _ => 32767) := by
    rw [Nat.mul_comm, ones16Spec_eq_packSlots, packSlots_const_mul]
  have hsum_lt : ∀ i < K, slot16 v i + 32767 < 2 ^ 16 := by
    intro i hi
    have := slot16_lt_32768_of_and_hi_zero hv hi
    omega
  have hmod : (v + ones16Spec K * 32767) % 2 ^ (16 * K) =
      packSlots 16 K (fun i => slot16 v i + 32767) := by
    rw [Nat.add_mod, mod_two_pow_16_mul_eq_packSlots v K, hlow,
      Nat.mod_eq_of_lt (packSlots_lt (fun _ _ => by decide)), ← packSlots_add,
      Nat.mod_eq_of_lt (packSlots_lt hsum_lt)]
  have hbit_lt : 16 * l + 15 < 16 * K := by omega
  have htb_mod : (v + ones16Spec K * 32767).testBit (16 * l + 15) =
      ((v + ones16Spec K * 32767) % 2 ^ (16 * K)).testBit (16 * l + 15) := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hbit_lt, Bool.true_and]
  rw [htb_mod, hmod, ← testBit_15_of_shift_and_65535, packSlots_extract hsum_lt hl]
  have hv_lt := slot16_lt_32768_of_and_hi_zero hv hl
  have hsh1 : (slot16 v l + 32767) >>> 15 = 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    change (slot16 v l + 32767) / 32768 = 1
    omega
  have h0 : ((slot16 v l + 32767) >>> 15).testBit 0 = (slot16 v l + 32767).testBit 15 := by
    rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← h0, hsh1]
  rfl

lemma checkNz2_sound {K v av1 av2 l : ℕ}
    (hv : v &&& hi16Spec K = 0) (hl : l < K) (hpos : 0 < slot16 v l)
    (hok : checkNz2 (ones16Spec K) (ones16Spec K * 32767) v av1 av2 = true) :
    av1.testBit (16 * l) = true ∧ av2.testBit (16 * l) = true := by
  unfold checkNz2 at hok
  cases hv0 : Nat.beq v 0 with
  | true =>
      have : v = 0 := Nat.eq_of_beq_eq_true hv0
      subst this; rw [slot16_zero] at hpos; omega
  | false =>
      rw [hv0] at hok; dsimp only at hok; rw [forceNat_eq] at hok
      have heq := Nat.eq_of_beq_eq_true hok
      have hnz := nzSupport_testBit hv hl hpos
      have htb := congrArg (fun x => x.testBit (16 * l)) heq
      rw [Nat.testBit_and, Nat.testBit_and, hnz, Bool.true_and] at htb
      cases h1 : av1.testBit (16 * l) <;> cases h2 : av2.testBit (16 * l) <;> simp_all

lemma checkNz3_sound {K v av0 av1 av2 l : ℕ}
    (hv : v &&& hi16Spec K = 0) (hl : l < K) (hpos : 0 < slot16 v l)
    (hok : checkNz3 (ones16Spec K) (ones16Spec K * 32767) v av0 av1 av2 = true) :
    av0.testBit (16 * l) = true ∧ av1.testBit (16 * l) = true ∧ av2.testBit (16 * l) = true := by
  unfold checkNz3 at hok
  cases hv0 : Nat.beq v 0 with
  | true =>
      have : v = 0 := Nat.eq_of_beq_eq_true hv0
      subst this; rw [slot16_zero] at hpos; omega
  | false =>
      rw [hv0] at hok; dsimp only at hok; rw [forceNat_eq] at hok
      have heq := Nat.eq_of_beq_eq_true hok
      have hnz := nzSupport_testBit hv hl hpos
      have htb := congrArg (fun x => x.testBit (16 * l)) heq
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, hnz, Bool.true_and] at htb
      cases h0 : av0.testBit (16 * l) <;> cases h1 : av1.testBit (16 * l) <;>
        cases h2 : av2.testBit (16 * l) <;> simp_all

private lemma checkObjectivesSimd_zero (n12 dV tV : ℕ) :
    checkObjectivesSimd n12 0 dV tV = (Nat.beq dV 0 && Nat.beq tV 0) := rfl

private lemma checkObjectivesSimd_succ (n12 k dV tV : ℕ) :
    checkObjectivesSimd n12 (k + 1) dV tV =
      (forceNat (dV &&& 65535) fun d =>
       forceNat (tV &&& 65535) fun t =>
       match natBlt 0 d && natBlt d 32768 && natBlt (n12 * d) (12 * t) with
       | false => false
       | true =>
           forceNat (dV >>> 16) fun dV' =>
           forceNat (tV >>> 16) fun tV' =>
           checkObjectivesSimd n12 k dV' tV') := rfl

lemma checkObjectivesSimd_sound {n12 K dV tV : ℕ}
    (hok : checkObjectivesSimd n12 K dV tV = true) :
    dV < 2 ^ (16 * K) ∧
    ∀ l < K, 0 < slot16 dV l ∧ slot16 dV l < 32768 ∧ n12 * slot16 dV l < 12 * slot16 tV l := by
  induction K generalizing dV tV with
  | zero =>
      rw [checkObjectivesSimd_zero, Bool.and_eq_true] at hok
      have hd0 : dV = 0 := Nat.eq_of_beq_eq_true hok.1
      subst hd0
      exact ⟨by simp, fun _ hl => by omega⟩
  | succ k ih =>
      rw [checkObjectivesSimd_succ] at hok
      simp only [forceNat_eq] at hok
      cases hc : (natBlt 0 (dV &&& 65535) && natBlt (dV &&& 65535) 32768 &&
          natBlt (n12 * (dV &&& 65535)) (12 * (tV &&& 65535))) with
      | false => rw [hc] at hok; cases hok
      | true =>
          rw [hc] at hok; dsimp only at hok
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hd_sh, htail⟩ := ih hok
          refine ⟨?_, fun l hl => ?_⟩
          · rw [Nat.shiftRight_eq_div_pow] at hd_sh
            have h65 : dV % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
            have hdiv : dV = dV % 2 ^ 16 + 2 ^ 16 * (dV / 2 ^ 16) := (Nat.mod_add_div dV _).symm
            have hexp : 2 ^ (16 * (k + 1)) = 2 ^ 16 * 2 ^ (16 * k) := by
              rw [← pow_add]; congr 1; ring
            rw [hexp]; nlinarith
          · cases l with
            | zero =>
                rw [slot16_zero_idx, slot16_zero_idx]
                exact ⟨natBlt_eq_true_iff.mp hc.1.1, natBlt_eq_true_iff.mp hc.1.2,
                  natBlt_eq_true_iff.mp hc.2⟩
            | succ l' =>
                rw [← slot16_shiftRight16, ← slot16_shiftRight16]
                exact htail l' (by omega)

lemma ceil_sub_sound {K denomVec loadVec : ℕ}
    (hK : 0 < K)
    (hd_lt : denomVec < 2 ^ (16 * K))
    (hd_hi : denomVec &&& hi16Spec K = 0)
    (hl_hi : loadVec &&& hi16Spec K = 0)
    (hsub : (((hi16Spec K + denomVec) - loadVec) &&& hi16Spec K) = hi16Spec K) :
    ∀ l < K, slot16 loadVec l ≤ slot16 denomVec l := by
  have hhi_pos : 0 < hi16Spec K := by
    have htb := hi16Spec_testBit_15 (K := K) (l := 0) hK
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at htb; cases htb
  have hceil_eq : hi16Spec K + denomVec =
      packSlots 16 K (fun i => 32768 + slot16 denomVec i) := by
    have hd_pack : denomVec = packSlots 16 K (slot16 denomVec) :=
      (Nat.mod_eq_of_lt hd_lt).symm.trans (mod_two_pow_16_mul_eq_packSlots denomVec K)
    conv_lhs => rw [hi16Spec_eq_packSlots, hd_pack]
    rw [← packSlots_add]
  have hceil_lt : hi16Spec K + denomVec < 2 ^ (16 * K) := by
    rw [hceil_eq]
    refine packSlots_lt fun i hi => ?_
    have := slot16_lt_32768_of_and_hi_zero hd_hi hi
    omega
  have hsub_pos : 0 < (hi16Spec K + denomVec) - loadVec := by
    by_contra h0
    have hz : (hi16Spec K + denomVec) - loadVec = 0 := by omega
    rw [hz, Nat.zero_and] at hsub
    omega
  have hload_lt : loadVec < 2 ^ (16 * K) := by omega
  have hload_pack : loadVec = packSlots 16 K (slot16 loadVec) :=
    (Nat.mod_eq_of_lt hload_lt).symm.trans (mod_two_pow_16_mul_eq_packSlots loadVec K)
  let g : ℕ → ℕ := fun i => 32768 + slot16 denomVec i - slot16 loadVec i
  have hg_lt : ∀ i < K, g i < 2 ^ 16 := by
    intro i hi
    have := slot16_lt_32768_of_and_hi_zero hd_hi hi
    dsimp [g]; omega
  have hdiff_pack : (hi16Spec K + denomVec) - loadVec = packSlots 16 K g := by
    rw [hceil_eq, hload_pack]
    refine (packSlots_sub fun i hi => ?_).symm
    have := slot16_lt_32768_of_and_hi_zero hl_hi hi
    omega
  rw [hdiff_pack] at hsub
  intro l hl
  have htb := congrArg (fun x => x.testBit (16 * l + 15)) hsub
  rw [Nat.testBit_and, hi16Spec_testBit_15 hl, Bool.and_true] at htb
  have hg_tb : (g l).testBit 15 = true := by
    have hex := packSlots_extract hg_lt hl
    rw [← hex, testBit_15_of_shift_and_65535]
    exact htb
  have h32_le : 2 ^ 15 ≤ g l := two_pow_le_of_testBit_true hg_tb
  have hl_lt := slot16_lt_32768_of_and_hi_zero hl_hi hl
  dsimp [g] at h32_le
  omega

end SWARLaneAlgebra

/-! ### 2. `O(log₂ K)` SWAR Butterfly & `withAvail256` Soundness -/

section ButterflyAndAvail

lemma testBit_two_pow_sub_one (w pos : ℕ) :
    ((1 <<< w) - 1).testBit pos = decide (pos < w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h := Nat.and_two_pow_sub_one_eq_mod (2 ^ pos) w
  by_cases hlt : pos < w
  · have hmod : 2 ^ pos % 2 ^ w = 2 ^ pos :=
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
    rw [hmod] at h
    have htb := congrArg (fun x => x.testBit pos) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and] at htb
    rw [htb, decide_eq_true hlt]
  · have hge : w ≤ pos := by omega
    have hdvd : 2 ^ w ∣ 2 ^ pos := Nat.pow_dvd_pow 2 hge
    rw [Nat.mod_eq_zero_of_dvd hdvd] at h
    have htb := congrArg (fun x => x.testBit pos) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and, Nat.zero_testBit] at htb
    rw [htb, decide_eq_false hlt]

private lemma testBit_shiftLeft_nat (x s pos : ℕ) :
    (x <<< s).testBit pos = (if s ≤ pos then x.testBit (pos - s) else false) := by
  by_cases hs : s ≤ pos
  · rw [if_pos hs]
    have hpos : pos = s + (pos - s) := by omega
    conv_lhs => rw [hpos]
    rw [← Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel x (Nat.two_pow_pos s)]
  · rw [if_neg hs, Nat.shiftLeft_eq]
    have hmod := Nat.testBit_mod_two_pow (x * 2 ^ s) s pos
    have hlt : pos < s := by omega
    rw [Nat.mul_mod_left, Nat.zero_testBit, decide_eq_true hlt, Bool.true_and] at hmod
    exact hmod.symm

lemma repeatMask2Pow_testBit {w p d pos : ℕ} (hwp : w ≤ p) (hp : 0 < p) :
    (repeatMask2Pow ((1 <<< w) - 1) p d).testBit pos =
      (decide (pos < p * 2 ^ d) && decide (pos % p < w)) := by
  induction d generalizing pos with
  | zero =>
      unfold repeatMask2Pow
      rw [Nat.pow_zero, Nat.mul_one, testBit_two_pow_sub_one]
      by_cases hw : pos < w
      · have hlt : pos < p := lt_of_lt_of_le hw hwp
        rw [Nat.mod_eq_of_lt hlt, decide_eq_true hw, decide_eq_true hlt]; rfl
      · rw [decide_eq_false hw]
        by_cases hlt : pos < p
        · rw [Nat.mod_eq_of_lt hlt, decide_eq_false hw, Bool.and_false]
        · rw [decide_eq_false hlt, Bool.false_and]
  | succ d' ih =>
      unfold repeatMask2Pow
      rw [forceNat_eq, Nat.testBit_or, testBit_shiftLeft_nat]
      have hsh_p : p <<< d' = p * 2 ^ d' := Nat.shiftLeft_eq p d'
      rw [hsh_p]
      set S := p * 2 ^ d'
      have h2S : p * 2 ^ (d' + 1) = 2 * S := by rw [pow_succ]; ring
      rw [h2S]
      by_cases hs : S ≤ pos
      · rw [if_pos hs, @ih pos, decide_eq_false (by omega : ¬ pos < S), Bool.false_and,
          Bool.false_or, @ih (pos - S)]
        have hmod_eq : (pos - S) % p = pos % p := by
          have hadd : pos = (pos - S) + p * 2 ^ d' := by omega
          conv_rhs => rw [hadd]
          rw [Nat.add_mul_mod_self_left]
        rw [hmod_eq]
        have hcmp : decide (pos - S < S) = decide (pos < 2 * S) := by
          by_cases h1 : pos < 2 * S
          · rw [decide_eq_true (by omega), decide_eq_true h1]
          · rw [decide_eq_false (by omega), decide_eq_false h1]
        rw [hcmp]
      · rw [if_neg hs, Bool.or_false, @ih pos]
        have h1 : pos < S := by omega
        rw [decide_eq_true h1, decide_eq_true (by omega : pos < 2 * S)]

private def BflyInv (f : ℕ → ℕ → Bool) (D d x : ℕ) : Prop :=
  (∀ pos, x.testBit pos = true →
    pos < (160 <<< d) * 2 ^ (D - d) ∧ pos % (160 <<< d) < (16 <<< d)) ∧
  (∀ q < 2 ^ (D - d), ∀ r < (16 <<< d),
    x.testBit (q * (160 <<< d) + r) = f ((q <<< d) + r / 16) (r % 16))

private lemma bfly_init_sound (acc sh D : ℕ) :
    BflyInv (fun l b => acc.testBit (160 * l + sh + b)) D 0
      ((acc >>> sh) &&& repeatMask2Pow ((1 <<< 16) - 1) 160 D) := by
  unfold BflyInv
  have hsh0_160 : (160 <<< 0) = 160 := rfl
  have hsh0_16 : (16 <<< 0) = 16 := rfl
  rw [hsh0_160, hsh0_16, Nat.sub_zero]
  refine ⟨fun pos htb => ?_, fun q hq r hr => ?_⟩
  · rw [Nat.testBit_and, repeatMask2Pow_testBit (by decide) (by decide),
      Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htb
    exact htb.2
  · rw [Nat.testBit_and, repeatMask2Pow_testBit (by decide) (by decide)]
    have hlt1 : q * 160 + r < 160 * 2 ^ D := by nlinarith
    have hmod : (q * 160 + r) % 160 = r := by
      rw [Nat.mul_comm q 160, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, decide_eq_true hlt1, decide_eq_true hr, Bool.and_true, Bool.and_true,
      Nat.testBit_shiftRight]
    have hq0 : (q <<< 0) = q := rfl
    rw [hq0, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mod_eq_of_lt hr]
    congr 1; ring

private lemma bfly_step_sound {f : ℕ → ℕ → Bool} {D d x : ℕ}
    (hd : d + 1 ≤ D) (hinv : BflyInv f D d x) :
    BflyInv f D (d + 1)
      ((x ||| (x >>> (144 <<< d))) &&&
        repeatMask2Pow ((1 <<< (16 <<< (d + 1))) - 1) (160 <<< (d + 1)) (D - (d + 1))) := by
  set W := 16 <<< d
  set P := 160 <<< d
  have hW_eq : W = 16 * 2 ^ d := by dsimp [W]; rw [Nat.shiftLeft_eq]
  have hP_eq : P = 10 * W := by dsimp [P, W]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
  have hW_pos : 0 < W := by rw [hW_eq]; positivity
  have hW1 : (16 <<< (d + 1)) = 2 * W := by
    dsimp [W]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]; ring
  have hP1 : (160 <<< (d + 1)) = 2 * P := by
    dsimp [P]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]; ring
  have hSH : (144 <<< d) = 9 * W := by
    dsimp [W]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
  have hwp1 : (16 <<< (d + 1)) ≤ (160 <<< (d + 1)) := by rw [hW1, hP1]; omega
  have hp1_pos : 0 < (160 <<< (d + 1)) := by rw [hP1]; omega
  have hpow_sub : 2 ^ (D - d) = 2 * 2 ^ (D - (d + 1)) := by
    have hsub : D - d = (D - (d + 1)) + 1 := by omega
    rw [hsub, pow_succ]; ring
  refine ⟨fun pos htb => ?_, fun q hq r hr => ?_⟩
  · rw [Nat.testBit_and, repeatMask2Pow_testBit hwp1 hp1_pos,
      Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htb
    exact htb.2
  · rw [Nat.testBit_and, repeatMask2Pow_testBit hwp1 hp1_pos]
    have hlt_b : q * (160 <<< (d + 1)) + r < (160 <<< (d + 1)) * 2 ^ (D - (d + 1)) := by
      have hr' : r < 2 * W := by rwa [← hW1]
      rw [hP1]; nlinarith
    have hmod_b : (q * (160 <<< (d + 1)) + r) % (160 <<< (d + 1)) = r := by
      rw [Nat.mul_comm q _, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hr hwp1)]
    rw [hmod_b, decide_eq_true hlt_b, decide_eq_true hr, Bool.and_true, Bool.and_true,
      Nat.testBit_or, Nat.testBit_shiftRight, hSH, hP1]
    rw [hW1] at hr
    by_cases hrW : r < W
    · have h2q : 2 * q < 2 ^ (D - d) := by omega
      have hpos_eq : q * (2 * P) + r = (2 * q) * P + r := by ring
      have hleft : x.testBit (q * (2 * P) + r) = f ((q <<< (d + 1)) + r / 16) (r % 16) := by
        rw [hpos_eq, hinv.2 (2 * q) h2q r hrW]
        have hsh_q : ((2 * q) <<< d) = (q <<< (d + 1)) := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]; ring
        rw [hsh_q]
      have hright : x.testBit (9 * W + (q * (2 * P) + r)) = false := by
        by_contra htr
        rw [Bool.not_eq_false] at htr
        have h1 := (hinv.1 _ htr).2
        have hrem : (9 * W + (q * (2 * P) + r)) % P = 9 * W + r := by
          have hrew : 9 * W + (q * (2 * P) + r) = (9 * W + r) + P * (2 * q) := by ring
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hP_eq]; omega)]
        rw [hrem] at h1
        omega
      rw [hleft, hright, Bool.or_false]
    · have hleft : x.testBit (q * (2 * P) + r) = false := by
        by_contra htr
        rw [Bool.not_eq_false] at htr
        have h1 := (hinv.1 _ htr).2
        have hrem : (q * (2 * P) + r) % P = r := by
          have hrew : q * (2 * P) + r = r + P * (2 * q) := by ring
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hP_eq]; omega)]
        rw [hrem] at h1
        omega
      have h2q1 : 2 * q + 1 < 2 ^ (D - d) := by omega
      have hr_sub : r - W < W := by omega
      have hpos_eq : 9 * W + (q * (2 * P) + r) = (2 * q + 1) * P + (r - W) := by
        have hr_w : r = W + (r - W) := by omega
        conv_lhs => rw [hr_w]
        rw [hP_eq]; ring
      have hright : x.testBit (9 * W + (q * (2 * P) + r)) =
          f ((q <<< (d + 1)) + r / 16) (r % 16) := by
        rw [hpos_eq, hinv.2 (2 * q + 1) h2q1 (r - W) hr_sub]
        have hr_split : r = (r - W) + 16 * 2 ^ d := by rw [← hW_eq]; omega
        have hdiv16 : r / 16 = (r - W) / 16 + 2 ^ d := by
          conv_lhs => rw [hr_split]
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16)]
        have hmod16 : r % 16 = (r - W) % 16 := by
          conv_lhs => rw [hr_split]
          rw [Nat.add_mul_mod_self_left]
        have hq_eq : ((2 * q + 1) <<< d) + (r - W) / 16 = (q <<< (d + 1)) + r / 16 := by
          rw [hdiv16, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ]; ring
        rw [hq_eq, hmod16]
      rw [hleft, hright, Bool.false_or]

private lemma bfly_step_sound' {f : ℕ → ℕ → Bool} {D d x shd w1 p1 r1 : ℕ}
    (hd : d + 1 ≤ D)
    (hsh : 144 <<< d = shd)
    (hw : 16 <<< (d + 1) = w1)
    (hp : 160 <<< (d + 1) = p1)
    (hr : D - (d + 1) = r1)
    (hinv : BflyInv f D d x) :
    BflyInv f D (d + 1) ((x ||| (x >>> shd)) &&& repeatMask2Pow ((1 <<< w1) - 1) p1 r1) := by
  rw [← hsh, ← hw, ← hp, ← hr]; exact bfly_step_sound hd hinv

private lemma bfly_step_sound_last {f : ℕ → ℕ → Bool} {D d x shd w1 : ℕ}
    (hd : d + 1 = D)
    (hsh : 144 <<< d = shd)
    (hw : 16 <<< (d + 1) = w1)
    (hinv : BflyInv f D d x) :
    BflyInv f D D ((x ||| (x >>> shd)) &&& ((1 <<< w1) - 1)) := by
  have h1 := bfly_step_sound (le_of_eq hd) hinv
  have hsub : D - (d + 1) = 0 := by omega
  rw [hsub] at h1
  unfold repeatMask2Pow at h1
  rwa [hsh, hw, hd] at h1

lemma compress160To16_testBit {K maxPairRk sh acc l b : ℕ}
    (hK : K ≤ 4096) (hl : l < K) (hb : b < 16)
    (htb : (compress160To16 (makeBflyMasks K) maxPairRk sh acc).testBit (16 * l + b) = true) :
    sh < maxPairRk ∧ acc.testBit (160 * l + sh + b) = true := by
  unfold compress160To16 at htb
  cases hble : Nat.ble maxPairRk sh with
  | true => rw [hble] at htb; dsimp only at htb; rw [Nat.zero_testBit] at htb; cases htb
  | false =>
      rw [hble] at htb; dsimp only at htb
      have hsh_lt : sh < maxPairRk := natBle_eq_false_iff.mp hble
      refine ⟨hsh_lt, ?_⟩
      have hdiv : (16 * l + b) / 16 = l := by
        rw [Nat.mul_comm 16 l, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hb, Nat.zero_add]
      have hmod : (16 * l + b) % 16 = b := by
        rw [Nat.mul_comm 16 l, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      unfold makeBflyMasks at htb
      cases hk10 : Nat.ble K 1024 with
      | true =>
          rw [hk10] at htb; dsimp only at htb
          have hK10 : K ≤ 1024 := natBle_eq_true_iff.mp hk10
          set x0 := (acc >>> sh) &&& repeatMask2Pow ((1 <<< 16) - 1) 160 10
          rw [forceNat_eq] at htb
          set x1 := (x0 ||| (x0 >>> 144)) &&& repeatMask2Pow ((1 <<< 32) - 1) 320 9
          rw [forceNat_eq] at htb
          set x2 := (x1 ||| (x1 >>> 288)) &&& repeatMask2Pow ((1 <<< 64) - 1) 640 8
          rw [forceNat_eq] at htb
          set x3 := (x2 ||| (x2 >>> 576)) &&& repeatMask2Pow ((1 <<< 128) - 1) 1280 7
          rw [forceNat_eq] at htb
          set x4 := (x3 ||| (x3 >>> 1152)) &&& repeatMask2Pow ((1 <<< 256) - 1) 2560 6
          rw [forceNat_eq] at htb
          set x5 := (x4 ||| (x4 >>> 2304)) &&& repeatMask2Pow ((1 <<< 512) - 1) 5120 5
          rw [forceNat_eq] at htb
          set x6 := (x5 ||| (x5 >>> 4608)) &&& repeatMask2Pow ((1 <<< 1024) - 1) 10240 4
          rw [forceNat_eq] at htb
          set x7 := (x6 ||| (x6 >>> 9216)) &&& repeatMask2Pow ((1 <<< 2048) - 1) 20480 3
          rw [forceNat_eq] at htb
          set x8 := (x7 ||| (x7 >>> 18432)) &&& repeatMask2Pow ((1 <<< 4096) - 1) 40960 2
          rw [forceNat_eq] at htb
          set x9 := (x8 ||| (x8 >>> 36864)) &&& repeatMask2Pow ((1 <<< 8192) - 1) 81920 1
          rw [forceNat_eq] at htb
          have s0 : BflyInv _ 10 0 x0 := bfly_init_sound acc sh 10
          have s1 : BflyInv _ 10 1 x1 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s0
          have s2 : BflyInv _ 10 2 x2 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s1
          have s3 : BflyInv _ 10 3 x3 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s2
          have s4 : BflyInv _ 10 4 x4 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s3
          have s5 : BflyInv _ 10 5 x5 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s4
          have s6 : BflyInv _ 10 6 x6 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s5
          have s7 : BflyInv _ 10 7 x7 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s6
          have s8 : BflyInv _ 10 8 x8 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s7
          have s9 : BflyInv _ 10 9 x9 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s8
          have s10 : BflyInv _ 10 10 ((x9 ||| (x9 >>> 73728)) &&& ((1 <<< 16384) - 1)) :=
            bfly_step_sound_last (by decide) (by decide) (by decide) s9
          have hfin := s10.2 0 (by decide) (16 * l + b) (by change 16 * l + b < 16384; omega)
          rw [Nat.zero_mul, Nat.zero_add, hdiv, hmod] at hfin
          have h0sh : (0 <<< 10) + l = l := by simp
          rw [h0sh] at hfin
          exact hfin.symm.trans htb
      | false =>
          rw [hk10] at htb; dsimp only at htb
          set x0 := (acc >>> sh) &&& repeatMask2Pow ((1 <<< 16) - 1) 160 12
          rw [forceNat_eq] at htb
          set x1 := (x0 ||| (x0 >>> 144)) &&& repeatMask2Pow ((1 <<< 32) - 1) 320 11
          rw [forceNat_eq] at htb
          set x2 := (x1 ||| (x1 >>> 288)) &&& repeatMask2Pow ((1 <<< 64) - 1) 640 10
          rw [forceNat_eq] at htb
          set x3 := (x2 ||| (x2 >>> 576)) &&& repeatMask2Pow ((1 <<< 128) - 1) 1280 9
          rw [forceNat_eq] at htb
          set x4 := (x3 ||| (x3 >>> 1152)) &&& repeatMask2Pow ((1 <<< 256) - 1) 2560 8
          rw [forceNat_eq] at htb
          set x5 := (x4 ||| (x4 >>> 2304)) &&& repeatMask2Pow ((1 <<< 512) - 1) 5120 7
          rw [forceNat_eq] at htb
          set x6 := (x5 ||| (x5 >>> 4608)) &&& repeatMask2Pow ((1 <<< 1024) - 1) 10240 6
          rw [forceNat_eq] at htb
          set x7 := (x6 ||| (x6 >>> 9216)) &&& repeatMask2Pow ((1 <<< 2048) - 1) 20480 5
          rw [forceNat_eq] at htb
          set x8 := (x7 ||| (x7 >>> 18432)) &&& repeatMask2Pow ((1 <<< 4096) - 1) 40960 4
          rw [forceNat_eq] at htb
          set x9 := (x8 ||| (x8 >>> 36864)) &&& repeatMask2Pow ((1 <<< 8192) - 1) 81920 3
          rw [forceNat_eq] at htb
          set x10 := (x9 ||| (x9 >>> 73728)) &&& repeatMask2Pow ((1 <<< 16384) - 1) 163840 2
          rw [forceNat_eq] at htb
          set x11 := (x10 ||| (x10 >>> 147456)) &&& repeatMask2Pow ((1 <<< 32768) - 1) 327680 1
          rw [forceNat_eq] at htb
          have s0 : BflyInv _ 12 0 x0 := bfly_init_sound acc sh 12
          have s1 : BflyInv _ 12 1 x1 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s0
          have s2 : BflyInv _ 12 2 x2 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s1
          have s3 : BflyInv _ 12 3 x3 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s2
          have s4 : BflyInv _ 12 4 x4 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s3
          have s5 : BflyInv _ 12 5 x5 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s4
          have s6 : BflyInv _ 12 6 x6 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s5
          have s7 : BflyInv _ 12 7 x7 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s6
          have s8 : BflyInv _ 12 8 x8 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s7
          have s9 : BflyInv _ 12 9 x9 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s8
          have s10 : BflyInv _ 12 10 x10 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s9
          have s11 : BflyInv _ 12 11 x11 := bfly_step_sound' (by decide) (by decide) (by decide) (by decide) (by decide) s10
          have s12 : BflyInv _ 12 12 ((x11 ||| (x11 >>> 294912)) &&& ((1 <<< 65536) - 1)) :=
            bfly_step_sound_last (by decide) (by decide) (by decide) s11
          have hfin := s12.2 0 (by decide) (16 * l + b) (by change 16 * l + b < 65536; omega)
          rw [Nat.zero_mul, Nat.zero_add, hdiv, hmod] at hfin
          have h0sh : (0 <<< 12) + l = l := by simp
          rw [h0sh] at hfin
          exact hfin.symm.trans htb

private noncomputable def availAt16 (hq : AvailQ) (e : Nat) : Nat :=
  match hq with
  | .node c0 c1 c2 c3 =>
      match apick4 (e >>> 2) c0 c1 c2 c3 with
      | .node d0 d1 d2 d3 =>
          match apick4 e d0 d1 d2 d3 with
          | .leaf v => v
          | _ => 0
      | _ => 0
  | _ => 0

private lemma availAt16_add_mul_16 (hq : AvailQ) (c b : ℕ) (hb : b < 16) :
    availAt16 hq (16 * c + b) = availAt16 hq b := by
  have hm16 : (16 * c + b) % 2 ^ 4 = b := by
    change (16 * c + b) % 16 = b
    rw [Nat.mul_comm 16 c, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have h2_not : ∀ k, k ≠ 1 → (2 : ℕ).testBit k = false := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; decide
    · rw [show k = 2 + (k - 2) by omega, ← Nat.testBit_shiftRight]
      exact Nat.zero_testBit _
  have hlow2 : ((16 * c + b) >>> 2) &&& 2 = (b >>> 2) &&& 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k = 1
    · subst hk
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      have hmod : (16 * c + b).testBit 3 = ((16 * c + b) % 2 ^ 4).testBit 3 := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [hmod, hm16]
    · simp only [Nat.testBit_and, h2_not k hk, Bool.and_false]
  have hlow1 : ((16 * c + b) >>> 2) &&& 1 = (b >>> 2) &&& 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_one_zero, Bool.and_true]
      have hmod : (16 * c + b).testBit 2 = ((16 * c + b) % 2 ^ 4).testBit 2 := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [hmod, hm16]
    · simp only [Nat.testBit_and]
      have h1f : (1 : ℕ).testBit k = false := by
        rw [show k = 1 + (k - 1) by omega, ← Nat.testBit_shiftRight]
        exact Nat.zero_testBit _
      rw [h1f, Bool.and_false, Bool.and_false]
  have he2 : (16 * c + b) &&& 2 = b &&& 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k = 1
    · subst hk
      simp only [Nat.testBit_and]
      have hmod : (16 * c + b).testBit 1 = ((16 * c + b) % 2 ^ 4).testBit 1 := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [hmod, hm16]
    · simp only [Nat.testBit_and, h2_not k hk, Bool.and_false]
  have he1 : (16 * c + b) &&& 1 = b &&& 1 := by
    have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
    rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    change (16 * c + b) % 2 = b % 2
    omega
  unfold availAt16 apick4
  cases hq with
  | zero | leaf _ => rfl
  | node c0 c1 c2 c3 =>
      dsimp only
      rw [hlow2, hlow1, he2, he1]

private lemma availAt16_node16 (onesK pC b : ℕ) (hb : b < 16) :
    availAt16
      (.node
        (.node (.leaf (pC &&& onesK)) (.leaf ((pC >>> 1) &&& onesK))
               (.leaf ((pC >>> 2) &&& onesK)) (.leaf ((pC >>> 3) &&& onesK)))
        (.node (.leaf ((pC >>> 4) &&& onesK)) (.leaf ((pC >>> 5) &&& onesK))
               (.leaf ((pC >>> 6) &&& onesK)) (.leaf ((pC >>> 7) &&& onesK)))
        (.node (.leaf ((pC >>> 8) &&& onesK)) (.leaf ((pC >>> 9) &&& onesK))
               (.leaf ((pC >>> 10) &&& onesK)) (.leaf ((pC >>> 11) &&& onesK)))
        (.node (.leaf ((pC >>> 12) &&& onesK)) (.leaf ((pC >>> 13) &&& onesK))
               (.leaf ((pC >>> 14) &&& onesK)) (.leaf ((pC >>> 15) &&& onesK))))
      b = (pC >>> b) &&& onesK := by
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨
      b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma buildAvail16_testBit {onesK pC c b idx : ℕ} (hb : b < 16)
    (htb : (availAt16 (buildAvail16 onesK pC) (16 * c + b)).testBit idx = true) :
    pC.testBit (idx + b) = true := by
  rw [availAt16_add_mul_16 _ c b hb] at htb
  unfold buildAvail16 at htb
  cases hp0 : Nat.beq pC 0 with
  | true =>
      rw [hp0] at htb; dsimp [availAt16] at htb
      rw [Nat.zero_testBit] at htb; cases htb
  | false =>
      rw [hp0] at htb; dsimp only at htb
      simp only [forceNat_eq] at htb
      rw [availAt16_node16 onesK pC b hb, Nat.testBit_and, Nat.testBit_shiftRight,
        Bool.and_eq_true, Nat.add_comm b idx] at htb
      exact htb.1

private lemma forceAvailQ_eq {β : Type} (aq : AvailQ) (k : AvailQ → β) :
    forceAvailQ aq k = k aq := by
  cases aq <;> rfl

private lemma withBflyMasks_eq {β : Type} (K : ℕ) (k : BflyMasks → β) :
    withBflyMasks K k = k (makeBflyMasks K) := by
  unfold withBflyMasks
  cases makeBflyMasks K
  dsimp only
  simp only [forceNat_eq]

/-- Canonical `AvailQ` constructed by `withAvail256`. -/
noncomputable def mkAvail256 (bm : BflyMasks) (onesK maxPairRk acc : ℕ) : AvailQ :=
  withAvail256 bm onesK maxPairRk acc id

lemma withAvail256_eq {β : Type} (bm : BflyMasks) (onesK maxPairRk acc : ℕ) (k : AvailQ → β) :
    withAvail256 bm onesK maxPairRk acc k = k (mkAvail256 bm onesK maxPairRk acc) := by
  unfold mkAvail256 withAvail256
  simp only [forceAvailQ_eq, id_eq]

lemma availAt256_mkAvail256_sound {K maxPairRk acc e l : ℕ}
    (hK : K ≤ 4096) (he : e < 153) (hl : l < K)
    (htb : (availAt256 (mkAvail256 (makeBflyMasks K) (ones16Spec K) maxPairRk acc) e).testBit
      (16 * l) = true) :
    ((acc >>> (160 * l)) &&& mask153).testBit e = true := by
  have hm : (mask153 : ℕ) = 2 ^ 153 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true he,
    Bool.true_and, Nat.testBit_shiftRight]
  unfold mkAvail256 withAvail256 at htb
  simp only [forceAvailQ_eq, id_eq] at htb
  set c := e / 16
  set b := e % 16
  have hb : b < 16 := Nat.mod_lt e (by decide)
  have hc : c < 10 := by dsimp [c]; omega
  have he_eq : e = 16 * c + b := (Nat.div_add_mod e 16).symm
  have hsh4 : e >>> 4 = c := by rw [Nat.shiftRight_eq_div_pow]
  have hsh6 : e >>> 6 = c >>> 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  unfold availAt256 at htb
  rw [hsh6, hsh4] at htb
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨
      c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by omega
  rcases hc_cases with hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8 | hc9
  · rw [he_eq, hc0] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 0) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc1] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 1) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc2] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 2) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc3] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 3) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc4] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 4) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc5] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 5) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc6] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 6) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc7] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 7) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc8] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 8) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2
  · rw [he_eq, hc9] at htb ⊢; unfold apick4 at htb; dsimp only at htb
    have h1 := buildAvail16_testBit (c := 9) hb htb
    have h2 := (compress160To16_testBit hK hl hb h1).2
    simpa [Nat.add_assoc] using h2

end ButterflyAndAvail

/-! ### 3. 4-ary `QTab` Decoder Soundness (`buildQTab_sound`) -/

section QTabDecoder

lemma choose3Fast_mono {a b : ℕ} (h : a ≤ b) : choose3Fast a ≤ choose3Fast b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      change choose3Fast a ≤ choose3Fast m + choose2Fast m
      omega

lemma choose3Fast_le_816 {N : ℕ} (hN : N ≤ 18) : choose3Fast N ≤ 816 :=
  choose3Fast_mono hN

noncomputable def triE0 (rk : ℕ) : ℕ :=
  match trieGet triEdgesTrie18 rk with
  | some e24 => e24 &&& 255
  | none => 0

noncomputable def triE1 (rk : ℕ) : ℕ :=
  match trieGet triEdgesTrie18 rk with
  | some e24 => (e24 >>> 8) &&& 255
  | none => 0

noncomputable def triE2 (rk : ℕ) : ℕ :=
  match trieGet triEdgesTrie18 rk with
  | some e24 => e24 >>> 16
  | none => 0

def recTotR : TriSimdRec → ℕ
  | .zero | .fixedB _ => 0
  | .fixedR tR | .fixedRB tR _ | .full tR _ _ _ _ _ _ _ => tR

def recTotB : TriSimdRec → ℕ
  | .zero | .fixedR _ => 0
  | .fixedB tB | .fixedRB _ tB | .full _ tB _ _ _ _ _ _ => tB

def recYR : TriSimdRec → ℕ → ℕ
  | .full _ _ yr0 _ yr1 _ yr2 _, slot =>
      if slot = 0 then yr0 else if slot = 1 then yr1 else yr2
  | _, _ => 0

def recYB : TriSimdRec → ℕ → ℕ
  | .full _ _ _ yb0 _ yb1 _ yb2, slot =>
      if slot = 0 then yb0 else if slot = 1 then yb1 else yb2
  | _, _ => 0

def recFRed (rec : TriSimdRec) (l : ℕ) : ℕ :=
  match rec with
  | .zero | .fixedB _ => 0
  | .fixedR wFR | .fixedRB wFR _ => slot16 wFR l
  | .full tR _ yr0 _ yr1 _ yr2 _ =>
      slot16 tR l - (slot16 yr0 l + slot16 yr1 l + slot16 yr2 l)

def recFBlue (rec : TriSimdRec) (l : ℕ) : ℕ :=
  match rec with
  | .zero | .fixedR _ => 0
  | .fixedB wFB | .fixedRB _ wFB => slot16 wFB l
  | .full _ tB _ yb0 _ yb1 _ yb2 =>
      slot16 tB l - (slot16 yb0 l + slot16 yb1 l + slot16 yb2 l)

def RecValid (N K accR accB actE rk : ℕ) (rec : TriSimdRec) : Prop :=
  (rec ≠ .zero →
    rk < choose3Fast N ∧
    actE.testBit (triE0 rk) = true ∧
    actE.testBit (triE1 rk) = true ∧
    actE.testBit (triE2 rk) = true) ∧
  recTotR rec &&& hi16Spec K = 0 ∧
  recTotB rec &&& hi16Spec K = 0 ∧
  (∀ slot, recYR rec slot &&& hi16Spec K = 0 ∧ recYB rec slot &&& hi16Spec K = 0) ∧
  (∀ l < K,
    slot16 (recTotR rec) l =
      recFRed rec l + slot16 (recYR rec 0) l + slot16 (recYR rec 1) l + slot16 (recYR rec 2) l ∧
    slot16 (recTotB rec) l =
      recFBlue rec l + slot16 (recYB rec 0) l + slot16 (recYB rec 1) l + slot16 (recYB rec 2) l) ∧
  (∀ l < K,
    let rM := (accR >>> (160 * l)) &&& mask153
    let bM := (accB >>> (160 * l)) &&& mask153
    (0 < recFRed rec l →
      rM.testBit (triE0 rk) = true ∧ rM.testBit (triE1 rk) = true ∧ rM.testBit (triE2 rk) = true) ∧
    (0 < recFBlue rec l →
      bM.testBit (triE0 rk) = true ∧ bM.testBit (triE1 rk) = true ∧ bM.testBit (triE2 rk) = true) ∧
    (0 < slot16 (recYR rec 0) l → rM.testBit (triE1 rk) = true ∧ rM.testBit (triE2 rk) = true) ∧
    (0 < slot16 (recYB rec 0) l → bM.testBit (triE1 rk) = true ∧ bM.testBit (triE2 rk) = true) ∧
    (0 < slot16 (recYR rec 1) l → rM.testBit (triE0 rk) = true ∧ rM.testBit (triE2 rk) = true) ∧
    (0 < slot16 (recYB rec 1) l → bM.testBit (triE0 rk) = true ∧ bM.testBit (triE2 rk) = true) ∧
    (0 < slot16 (recYR rec 2) l → rM.testBit (triE0 rk) = true ∧ rM.testBit (triE1 rk) = true) ∧
    (0 < slot16 (recYB rec 2) l → bM.testBit (triE0 rk) = true ∧ bM.testBit (triE1 rk) = true))

lemma RecValid.zero (N K accR accB actE rk : ℕ) :
    RecValid N K accR accB actE rk .zero := by
  refine ⟨fun h => (h rfl).elim, by simp [recTotR], by simp [recTotB],
    fun _ => ⟨by simp [recYR], by simp [recYB]⟩, fun _ _ => by simp [recTotR, recTotB, recFRed,
      recFBlue, recYR, recYB, slot16_zero], fun _ _ => ?_⟩
  simp [recFRed, recFBlue, recYR, recYB, slot16_zero]

lemma RecValid.mono_actE {N K accR accB actE actE' rk : ℕ} {rec : TriSimdRec}
    (h : RecValid N K accR accB actE rk rec)
    (hm : ∀ b, actE.testBit b = true → actE'.testBit b = true) :
    RecValid N K accR accB actE' rk rec :=
  ⟨fun hne =>
    let ⟨h1, h2, h3, h4⟩ := h.1 hne
    ⟨h1, hm _ h2, hm _ h3, hm _ h4⟩,
   h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

noncomputable def qtabAtDepth : ℕ → QTab → ℕ → TriSimdRec
  | 0, .leaf v, _ => v
  | 0, _, _ => .zero
  | d + 1, .node c0 c1 c2 c3, idx =>
      qtabAtDepth d (qpick4 (idx >>> (2 * d)) c0 c1 c2 c3) idx
  | _ + 1, _, _ => .zero

lemma qtabAt1024_eq_depth5 (qt : QTab) (rk : ℕ) :
    qtabAt1024 qt rk = qtabAtDepth 5 qt rk := by
  cases qt with
  | zero | leaf _ => rfl
  | node a0 a1 a2 a3 =>
      unfold qtabAt1024 qtabAtDepth; dsimp only
      cases qpick4 (rk >>> 8) a0 a1 a2 a3 with
      | zero | leaf _ => rfl
      | node b0 b1 b2 b3 =>
          unfold qtabAtDepth; dsimp only
          cases qpick4 (rk >>> 6) b0 b1 b2 b3 with
          | zero | leaf _ => rfl
          | node c0 c1 c2 c3 =>
              unfold qtabAtDepth; dsimp only
              cases qpick4 (rk >>> 4) c0 c1 c2 c3 with
              | zero | leaf _ => rfl
              | node d0 d1 d2 d3 =>
                  unfold qtabAtDepth; dsimp only
                  cases qpick4 (rk >>> 2) d0 d1 d2 d3 with
                  | zero | leaf _ => rfl
                  | node e0 e1 e2 e3 =>
                      unfold qtabAtDepth; dsimp only
                      have hsh0 : rk >>> (2 * 0) = rk := rfl
                      rw [hsh0]
                      cases qpick4 rk e0 e1 e2 e3 <;> rfl

lemma qtabAtDepth_zero_qtab (d idx : ℕ) : qtabAtDepth d .zero idx = .zero := by
  cases d <;> rfl

lemma qtabAtDepth_mkQNode (d : ℕ) (c0 c1 c2 c3 : QTab) (idx : ℕ) :
    qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3) idx =
      qtabAtDepth d (qpick4 (idx >>> (2 * d)) c0 c1 c2 c3) idx := by
  unfold mkQNode
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> try rfl
  -- All four `.zero`
  dsimp only [qtabAtDepth]
  unfold qpick4
  cases Nat.beq ((idx >>> (2 * d)) &&& 2) 0 <;>
    cases Nat.beq ((idx >>> (2 * d)) &&& 1) 0 <;>
    exact (qtabAtDepth_zero_qtab d idx).symm

private lemma qpick4_of_quot {d m q r : ℕ} (hq : q < 4) (hr : r < 4 ^ d)
    (c0 c1 c2 c3 : QTab) :
    qpick4 ((m * 4 ^ (d + 1) + q * 4 ^ d + r) >>> (2 * d)) c0 c1 c2 c3 =
      if q = 0 then c0 else if q = 1 then c1 else if q = 2 then c2 else c3 := by
  have hpow : 4 ^ d = 2 ^ (2 * d) := by
    rw [pow_mul]; norm_num
  have hpow1 : 4 ^ (d + 1) = 4 * 2 ^ (2 * d) := by
    rw [pow_succ, hpow]; ring
  have hsh : (m * 4 ^ (d + 1) + q * 4 ^ d + r) >>> (2 * d) = 4 * m + q := by
    rw [Nat.shiftRight_eq_div_pow, hpow1, hpow]
    have hrew : m * (4 * 2 ^ (2 * d)) + q * 2 ^ (2 * d) + r =
        r + 2 ^ (2 * d) * (4 * m + q) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (hpow ▸ hr), Nat.zero_add]
  rw [hsh]
  have hm2 : (4 * m + q) &&& 2 = q &&& 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k = 1
    · subst hk
      simp only [Nat.testBit_and]
      have hm4 : (4 * m + q).testBit 1 = ((4 * m + q) % 2 ^ 2).testBit 1 := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [hm4]
      have hmod : (4 * m + q) % 2 ^ 2 = q := by
        change (4 * m + q) % 4 = q; omega
      rw [hmod]
    · simp only [Nat.testBit_and]
      have h2f : (2 : ℕ).testBit k = false := by
        by_cases hk0 : k = 0
        · subst hk0; decide
        · rw [show k = 2 + (k - 2) by omega, ← Nat.testBit_shiftRight]
          exact Nat.zero_testBit _
      rw [h2f, Bool.and_false, Bool.and_false]
  have hm1 : (4 * m + q) &&& 1 = q &&& 1 := by
    have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
    rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    change (4 * m + q) % 2 = q % 2; omega
  unfold qpick4
  rw [hm2, hm1]
  have hqc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hqc with rfl | rfl | rfl | rfl <;> rfl

private lemma triEdges_lt_153 {N rk : ℕ} (hN : N ≤ 18) (hrk : rk < choose3Fast N) :
    triE0 rk < 153 ∧ triE1 rk < 153 ∧ triE2 rk < 153 := by
  have h816 : choose3Fast N ≤ 816 := choose3Fast_le_816 hN
  obtain ⟨tPack, e24, _, _, _, ht1, he1, hab, hbc, hc18, _, he0, he1_eq, he2, _⟩ :=
    triSimd18_entry_spec (lt_of_lt_of_le hrk h816)
  unfold triE0 triE1 triE2
  rw [he1]
  dsimp only
  rw [he0, he1_eq, he2]
  exact ⟨pairRankOrd_lt hab (lt_trans hbc hc18), pairRankOrd_lt (lt_trans hab hbc) hc18,
    pairRankOrd_lt hbc hc18⟩

private lemma stepSlotQ_sound {N K maxPairRk accR accB rk nRem fTot actE : ℕ}
    {ws : List ℕ} {blks : List (List ℕ)}
    {qt : QTab} {nEnd fTot' actE' : ℕ} {ws' : List ℕ} {blks' : List (List ℕ)}
    (hN : N ≤ 18) (hK : K ≤ 4096)
    (hfTot_hi : fTot &&& hi16Spec K = 0)
    (hok : stepSlotQ (choose3Fast N) (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
      (mkAvail256 (makeBflyMasks K) (ones16Spec K) maxPairRk accR)
      (mkAvail256 (makeBflyMasks K) (ones16Spec K) maxPairRk accB)
      rk nRem fTot actE ws blks = some (qt, nEnd, fTot', actE', ws', blks')) :
    fTot' &&& hi16Spec K = 0 ∧
    (∀ l < K, slot16 fTot' l =
      slot16 fTot l + recFRed (qtabAtDepth 0 qt rk) l + recFBlue (qtabAtDepth 0 qt rk) l) ∧
    (∀ b, actE.testBit b = true → actE'.testBit b = true) ∧
    RecValid N K accR accB actE' rk (qtabAtDepth 0 qt rk) := by
  unfold stepSlotQ at hok
  cases nRem with
  | zero =>
      injection hok with h1; injection h1 with hq h2; injection h2 with _ h3
      injection h3 with hf h4; injection h4 with ha _
      subst hq; subst hf; subst ha
      exact ⟨hfTot_hi, fun _ _ => by simp [qtabAtDepth, recFRed, recFBlue], fun _ h => h,
        RecValid.zero _ _ _ _ _ _⟩
  | succ nRem' =>
      cases hpop : popWord ws blks with
      | none => rw [hpop] at hok; cases hok
      | some p0 =>
          rcases p0 with ⟨hdr, ws0, blks0⟩
          rw [hpop] at hok; dsimp only at hok
          simp only [forceNat_eq] at hok
          cases hrk_eq : Nat.beq rk (hdr &&& 1023) with
          | false =>
              rw [hrk_eq] at hok
              injection hok with h1; injection h1 with hq h2; injection h2 with _ h3
              injection h3 with hf h4; injection h4 with ha _
              subst hq; subst hf; subst ha
              exact ⟨hfTot_hi, fun _ _ => by simp [qtabAtDepth, recFRed, recFBlue], fun _ h => h,
                RecValid.zero _ _ _ _ _ _⟩
          | true =>
              rw [hrk_eq] at hok; dsimp only at hok
              have hnext_eq : hdr &&& 1023 = rk := (Nat.eq_of_beq_eq_true hrk_eq).symm
              rw [hnext_eq] at hok
              cases hrk_lt_b : natBlt rk (choose3Fast N) with
              | false => rw [hrk_lt_b] at hok; cases hok
              | true =>
                  rw [hrk_lt_b] at hok; dsimp only at hok
                  have hrk_lt : rk < choose3Fast N := natBlt_eq_true_iff.mp hrk_lt_b
                  have h816 : rk < 816 := lt_of_lt_of_le hrk_lt (choose3Fast_le_816 hN)
                  obtain ⟨tPack, e24, _, _, _, _, he24, _⟩ := triSimd18_entry_spec h816
                  rw [he24] at hok; dsimp only at hok
                  have he0_def : e24 &&& 255 = triE0 rk := by unfold triE0; rw [he24]
                  have he1_def : (e24 >>> 8) &&& 255 = triE1 rk := by unfold triE1; rw [he24]
                  have he2_def : e24 >>> 16 = triE2 rk := by unfold triE2; rw [he24]
                  rw [he0_def, he1_def, he2_def] at hok
                  obtain ⟨he0_153, he1_153, he2_153⟩ := triEdges_lt_153 hN hrk_lt
                  set actE1 := actE ||| (1 <<< triE0 rk) ||| (1 <<< triE1 rk) ||| (1 <<< triE2 rk)
                  have hact_mono : ∀ b, actE.testBit b = true → actE1.testBit b = true := by
                    intro b hb; dsimp [actE1]; simp [Nat.testBit_or, hb]
                  have hact_3 : actE1.testBit (triE0 rk) = true ∧
                      actE1.testBit (triE1 rk) = true ∧ actE1.testBit (triE2 rk) = true := by
                    dsimp [actE1]
                    simp [Nat.testBit_or, testBit_one_shiftLeft]
                  set avR := mkAvail256 (makeBflyMasks K) (ones16Spec K) maxPairRk accR
                  set avB := mkAvail256 (makeBflyMasks K) (ones16Spec K) maxPairRk accB
                  set pm := hdr >>> 10
                  cases hpm1 : Nat.beq pm 1 with
                  | true =>
                      rw [hpm1] at hok; dsimp only at hok
                      cases hp1 : popFastVec ws0 blks0 with
                      | none => rw [hp1] at hok; cases hok
                      | some q1 =>
                          rcases q1 with ⟨wFR, ws1, blks1⟩
                          rw [hp1] at hok; dsimp only at hok
                          cases hc1 : (Nat.beq ((wFR ||| (fTot + wFR)) &&& hi16Spec K) 0 &&
                              Nat.beq (nzSupport (ones16Spec K) (ones16Spec K * 32767) wFR &&&
                                availAt256 avR (triE0 rk) &&& availAt256 avR (triE1 rk) &&&
                                availAt256 avR (triE2 rk))
                                (nzSupport (ones16Spec K) (ones16Spec K * 32767) wFR)) with
                          | false => rw [hc1] at hok; cases hok
                          | true =>
                              rw [hc1] at hok; dsimp only at hok
                              injection hok with h1; injection h1 with hq h2
                              injection h2 with _ h3; injection h3 with hf h4
                              injection h4 with ha _
                              subst hq; subst hf; subst ha
                              rw [Bool.and_eq_true] at hc1
                              obtain ⟨hwFR_hi, hfTot'_hi⟩ :=
                                or_and_eq_zero (Nat.eq_of_beq_eq_true hc1.1)
                              have hnz3 : checkNz3 (ones16Spec K) (ones16Spec K * 32767) wFR
                                  (availAt256 avR (triE0 rk)) (availAt256 avR (triE1 rk))
                                  (availAt256 avR (triE2 rk)) = true := by
                                unfold checkNz3
                                cases Nat.beq wFR 0 <;> [simpa [forceNat_eq] using hc1.2; rfl]
                              refine ⟨hfTot'_hi, fun l hl => ?_, hact_mono, ?_⟩
                              · dsimp [qtabAtDepth, recFRed, recFBlue]
                                exact slot16_add_of_and_hi_zero hfTot_hi hwFR_hi hl
                              · refine ⟨fun _ => ⟨hrk_lt, hact_3⟩, hwFR_hi,
                                  by simp [qtabAtDepth, recTotB],
                                  fun _ => ⟨by simp [qtabAtDepth, recYR],
                                    by simp [qtabAtDepth, recYB]⟩,
                                  fun l _ => by simp [qtabAtDepth, recTotR, recTotB, recFRed,
                                    recFBlue, recYR, recYB, slot16_zero],
                                  fun l hl => ?_⟩
                                dsimp [qtabAtDepth, recFRed, recFBlue, recYR, recYB]
                                simp only [slot16_zero, lt_self_iff_false, IsEmpty.forall_iff,
                                  and_true]
                                intro hpos
                                obtain ⟨ha0, ha1, ha2⟩ := checkNz3_sound hwFR_hi hl hpos hnz3
                                exact ⟨availAt256_mkAvail256_sound hK he0_153 hl ha0,
                                  availAt256_mkAvail256_sound hK he1_153 hl ha1,
                                  availAt256_mkAvail256_sound hK he2_153 hl ha2⟩
                  | false =>
                      rw [hpm1] at hok; dsimp only at hok
                      cases hpm2 : Nat.beq pm 2 with
                      | true =>
                          rw [hpm2] at hok; dsimp only at hok
                          cases hp1 : popFastVec ws0 blks0 with
                          | none => rw [hp1] at hok; cases hok
                          | some q1 =>
                              rcases q1 with ⟨wFB, ws1, blks1⟩
                              rw [hp1] at hok; dsimp only at hok
                              cases hc1 : (Nat.beq ((wFB ||| (fTot + wFB)) &&& hi16Spec K) 0 &&
                                  Nat.beq (nzSupport (ones16Spec K) (ones16Spec K * 32767) wFB &&&
                                    availAt256 avB (triE0 rk) &&& availAt256 avB (triE1 rk) &&&
                                    availAt256 avB (triE2 rk))
                                    (nzSupport (ones16Spec K) (ones16Spec K * 32767) wFB)) with
                              | false => rw [hc1] at hok; cases hok
                              | true =>
                                  rw [hc1] at hok; dsimp only at hok
                                  injection hok with h1; injection h1 with hq h2
                                  injection h2 with _ h3; injection h3 with hf h4
                                  injection h4 with ha _
                                  subst hq; subst hf; subst ha
                                  rw [Bool.and_eq_true] at hc1
                                  obtain ⟨hwFB_hi, hfTot'_hi⟩ :=
                                    or_and_eq_zero (Nat.eq_of_beq_eq_true hc1.1)
                                  have hnz3 : checkNz3 (ones16Spec K) (ones16Spec K * 32767) wFB
                                      (availAt256 avB (triE0 rk)) (availAt256 avB (triE1 rk))
                                      (availAt256 avB (triE2 rk)) = true := by
                                    unfold checkNz3
                                    cases Nat.beq wFB 0 <;> [simpa [forceNat_eq] using hc1.2; rfl]
                                  refine ⟨hfTot'_hi, fun l hl => ?_, hact_mono, ?_⟩
                                  · dsimp [qtabAtDepth, recFRed, recFBlue]
                                    exact slot16_add_of_and_hi_zero hfTot_hi hwFB_hi hl
                                  · refine ⟨fun _ => ⟨hrk_lt, hact_3⟩,
                                      by simp [qtabAtDepth, recTotR], hwFB_hi,
                                      fun _ => ⟨by simp [qtabAtDepth, recYR],
                                        by simp [qtabAtDepth, recYB]⟩,
                                      fun l _ => by simp [qtabAtDepth, recTotR, recTotB, recFRed,
                                        recFBlue, recYR, recYB, slot16_zero],
                                      fun l hl => ?_⟩
                                    dsimp [qtabAtDepth, recFRed, recFBlue, recYR, recYB]
                                    simp only [slot16_zero, lt_self_iff_false, IsEmpty.forall_iff,
                                      true_and, and_true]
                                    intro hpos
                                    obtain ⟨ha0, ha1, ha2⟩ := checkNz3_sound hwFB_hi hl hpos hnz3
                                    exact ⟨availAt256_mkAvail256_sound hK he0_153 hl ha0,
                                      availAt256_mkAvail256_sound hK he1_153 hl ha1,
                                      availAt256_mkAvail256_sound hK he2_153 hl ha2⟩
                      | false =>
                          rw [hpm2] at hok; dsimp only at hok
                          cases hpm3 : Nat.beq pm 3 with
                          | true =>
                              rw [hpm3] at hok; dsimp only at hok
                              cases hp1 : popFastVec ws0 blks0 with
                              | none => rw [hp1] at hok; cases hok
                              | some q1 =>
                                  rcases q1 with ⟨wFR, ws1, blks1⟩
                                  rw [hp1] at hok; dsimp only at hok
                                  cases hp2 : popFastVec ws1 blks1 with
                                  | none => rw [hp2] at hok; cases hok
                                  | some q2 =>
                                      rcases q2 with ⟨wFB, ws2, blks2⟩
                                      rw [hp2] at hok; dsimp only at hok
                                      cases hc1 :
                                          (Nat.beq ((wFR ||| wFB ||| (fTot + wFR) |||
                                            (fTot + wFR + wFB)) &&& hi16Spec K) 0 &&
                                           Nat.beq (nzSupport (ones16Spec K)
                                             (ones16Spec K * 32767) wFR &&&
                                             availAt256 avR (triE0 rk) &&&
                                             availAt256 avR (triE1 rk) &&&
                                             availAt256 avR (triE2 rk))
                                             (nzSupport (ones16Spec K)
                                               (ones16Spec K * 32767) wFR) &&
                                           Nat.beq (nzSupport (ones16Spec K)
                                             (ones16Spec K * 32767) wFB &&&
                                             availAt256 avB (triE0 rk) &&&
                                             availAt256 avB (triE1 rk) &&&
                                             availAt256 avB (triE2 rk))
                                             (nzSupport (ones16Spec K)
                                               (ones16Spec K * 32767) wFB)) with
                                      | false => rw [hc1] at hok; cases hok
                                      | true =>
                                          rw [hc1] at hok; dsimp only at hok
                                          injection hok with h1; injection h1 with hq h2
                                          injection h2 with _ h3; injection h3 with hf h4
                                          injection h4 with ha _
                                          subst hq; subst hf; subst ha
                                          simp only [Bool.and_eq_true] at hc1
                                          obtain ⟨hpre, hfTot'_hi⟩ :=
                                            or_and_eq_zero (Nat.eq_of_beq_eq_true hc1.1.1)
                                          obtain ⟨hpre2, hfTot1_hi⟩ := or_and_eq_zero hpre
                                          obtain ⟨hwFR_hi, hwFB_hi⟩ := or_and_eq_zero hpre2
                                          have hnzR : checkNz3 (ones16Spec K)
                                              (ones16Spec K * 32767) wFR
                                              (availAt256 avR (triE0 rk))
                                              (availAt256 avR (triE1 rk))
                                              (availAt256 avR (triE2 rk)) = true := by
                                            unfold checkNz3
                                            cases Nat.beq wFR 0 <;>
                                              [simpa [forceNat_eq] using hc1.1.2; rfl]
                                          have hnzB : checkNz3 (ones16Spec K)
                                              (ones16Spec K * 32767) wFB
                                              (availAt256 avB (triE0 rk))
                                              (availAt256 avB (triE1 rk))
                                              (availAt256 avB (triE2 rk)) = true := by
                                            unfold checkNz3
                                            cases Nat.beq wFB 0 <;>
                                              [simpa [forceNat_eq] using hc1.2; rfl]
                                          refine ⟨hfTot'_hi, fun l hl => ?_, hact_mono, ?_⟩
                                          · dsimp [qtabAtDepth, recFRed, recFBlue]
                                            rw [slot16_add_of_and_hi_zero hfTot1_hi hwFB_hi hl,
                                              slot16_add_of_and_hi_zero hfTot_hi hwFR_hi hl]
                                          · refine ⟨fun _ => ⟨hrk_lt, hact_3⟩, hwFR_hi, hwFB_hi,
                                              fun _ => ⟨by simp [qtabAtDepth, recYR],
                                                by simp [qtabAtDepth, recYB]⟩,
                                              fun l _ => by simp [qtabAtDepth, recTotR, recTotB,
                                                recFRed, recFBlue, recYR, recYB, slot16_zero],
                                              fun l hl => ?_⟩
                                            dsimp [qtabAtDepth, recFRed, recFBlue, recYR, recYB]
                                            simp only [slot16_zero, lt_self_iff_false,
                                              IsEmpty.forall_iff, and_true]
                                            refine ⟨fun hpos => ?_, fun hpos => ?_⟩
                                            · obtain ⟨a0, a1, a2⟩ :=
                                                checkNz3_sound hwFR_hi hl hpos hnzR
                                              exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                availAt256_mkAvail256_sound hK he1_153 hl a1,
                                                availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                                            · obtain ⟨a0, a1, a2⟩ :=
                                                checkNz3_sound hwFB_hi hl hpos hnzB
                                              exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                availAt256_mkAvail256_sound hK he1_153 hl a1,
                                                availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                          | false =>
                              rw [hpm3] at hok; dsimp only at hok
                              cases hpm_bd : (natBlt 0 pm && natBlt pm 256) with
                              | false => rw [hpm_bd] at hok; cases hok
                              | true =>
                                  rw [hpm_bd] at hok; dsimp only at hok
                                  unfold evalWildSlot at hok
                                  cases p0 : popOptFastVec pm 0 ws0 blks0 with
                                  | none => rw [p0] at hok; cases hok
                                  | some r0 =>
                                  rcases r0 with ⟨wFR, ws1, b1⟩; rw [p0] at hok; dsimp only at hok
                                  cases p1 : popOptFastVec pm 1 ws1 b1 with
                                  | none => rw [p1] at hok; cases hok
                                  | some r1 =>
                                  rcases r1 with ⟨wFB, ws2, b2⟩; rw [p1] at hok; dsimp only at hok
                                  cases p2 : popOptFastVec pm 2 ws2 b2 with
                                  | none => rw [p2] at hok; cases hok
                                  | some r2 =>
                                  rcases r2 with ⟨yR0, ws3, b3⟩; rw [p2] at hok; dsimp only at hok
                                  cases p3 : popOptFastVec pm 3 ws3 b3 with
                                  | none => rw [p3] at hok; cases hok
                                  | some r3 =>
                                  rcases r3 with ⟨yB0, ws4, b4⟩; rw [p3] at hok; dsimp only at hok
                                  cases p4 : popOptFastVec pm 4 ws4 b4 with
                                  | none => rw [p4] at hok; cases hok
                                  | some r4 =>
                                  rcases r4 with ⟨yR1, ws5, b5⟩; rw [p4] at hok; dsimp only at hok
                                  cases p5 : popOptFastVec pm 5 ws5 b5 with
                                  | none => rw [p5] at hok; cases hok
                                  | some r5 =>
                                  rcases r5 with ⟨yB1, ws6, b6⟩; rw [p5] at hok; dsimp only at hok
                                  cases p6 : popOptFastVec pm 6 ws6 b6 with
                                  | none => rw [p6] at hok; cases hok
                                  | some r6 =>
                                  rcases r6 with ⟨yR2, ws7, b7⟩; rw [p6] at hok; dsimp only at hok
                                  cases p7 : popOptFastVec pm 7 ws7 b7 with
                                  | none => rw [p7] at hok; cases hok
                                  | some r7 =>
                                  rcases r7 with ⟨yB2, ws8, b8⟩; rw [p7] at hok; dsimp only at hok
                                  simp only [forceNat_eq] at hok
                                  set tR1 := wFR + yR0
                                  set tR2 := tR1 + yR1
                                  set totR := tR2 + yR2
                                  set tB1 := wFB + yB0
                                  set tB2 := tB1 + yB1
                                  set totB := tB2 + yB2
                                  set fTot1 := fTot + wFR
                                  set fTot2 := fTot1 + wFB
                                  cases hhi_b : Nat.beq ((wFR ||| wFB ||| yR0 ||| yB0 ||| yR1 |||
                                      yB1 ||| yR2 ||| yB2 ||| tR1 ||| tR2 ||| totR ||| tB1 |||
                                      tB2 ||| totB ||| fTot1 ||| fTot2) &&& hi16Spec K) 0 with
                                  | false => rw [hhi_b] at hok; cases hok
                                  | true =>
                                      rw [hhi_b] at hok; dsimp only at hok
                                      cases hnz_b :
                                          (checkNz3 (ones16Spec K) (ones16Spec K * 32767) wFR
                                            (availAt256 avR (triE0 rk))
                                            (availAt256 avR (triE1 rk))
                                            (availAt256 avR (triE2 rk)) &&
                                           checkNz3 (ones16Spec K) (ones16Spec K * 32767) wFB
                                            (availAt256 avB (triE0 rk))
                                            (availAt256 avB (triE1 rk))
                                            (availAt256 avB (triE2 rk)) &&
                                           checkNz2 (ones16Spec K) (ones16Spec K * 32767) yR0
                                            (availAt256 avR (triE1 rk))
                                            (availAt256 avR (triE2 rk)) &&
                                           checkNz2 (ones16Spec K) (ones16Spec K * 32767) yB0
                                            (availAt256 avB (triE1 rk))
                                            (availAt256 avB (triE2 rk)) &&
                                           checkNz2 (ones16Spec K) (ones16Spec K * 32767) yR1
                                            (availAt256 avR (triE0 rk))
                                            (availAt256 avR (triE2 rk)) &&
                                           checkNz2 (ones16Spec K) (ones16Spec K * 32767) yB1
                                            (availAt256 avB (triE0 rk))
                                            (availAt256 avB (triE2 rk)) &&
                                           checkNz2 (ones16Spec K) (ones16Spec K * 32767) yR2
                                            (availAt256 avR (triE0 rk))
                                            (availAt256 avR (triE1 rk)) &&
                                           checkNz2 (ones16Spec K) (ones16Spec K * 32767) yB2
                                            (availAt256 avB (triE0 rk))
                                            (availAt256 avB (triE1 rk))) with
                                      | false => rw [hnz_b] at hok; cases hok
                                      | true =>
                                          rw [hnz_b] at hok; dsimp only at hok
                                          injection hok with h1; injection h1 with hq h2
                                          injection h2 with _ h3; injection h3 with hf h4
                                          injection h4 with ha _
                                          subst hq; subst hf; subst ha
                                          obtain ⟨u14, hfTot2_hi⟩ :=
                                            or_and_eq_zero (Nat.eq_of_beq_eq_true hhi_b)
                                          obtain ⟨u13, hfTot1_hi⟩ := or_and_eq_zero u14
                                          obtain ⟨u12, htotB_hi⟩ := or_and_eq_zero u13
                                          obtain ⟨u11, htB2_hi⟩ := or_and_eq_zero u12
                                          obtain ⟨u10, htB1_hi⟩ := or_and_eq_zero u11
                                          obtain ⟨u9, htotR_hi⟩ := or_and_eq_zero u10
                                          obtain ⟨u8, htR2_hi⟩ := or_and_eq_zero u9
                                          obtain ⟨u7, htR1_hi⟩ := or_and_eq_zero u8
                                          obtain ⟨u6, hyB2_hi⟩ := or_and_eq_zero u7
                                          obtain ⟨u5, hyR2_hi⟩ := or_and_eq_zero u6
                                          obtain ⟨u4, hyB1_hi⟩ := or_and_eq_zero u5
                                          obtain ⟨u3, hyR1_hi⟩ := or_and_eq_zero u4
                                          obtain ⟨u2, hyB0_hi⟩ := or_and_eq_zero u3
                                          obtain ⟨u1, hyR0_hi⟩ := or_and_eq_zero u2
                                          obtain ⟨hwFR_hi, hwFB_hi⟩ := or_and_eq_zero u1
                                          simp only [Bool.and_eq_true] at hnz_b
                                          rcases hnz_b with
                                            ⟨⟨⟨⟨⟨⟨⟨cFR, cFB⟩, cR0⟩, cB0⟩, cR1⟩, cB1⟩, cR2⟩, cB2⟩
                                          have htotR_sl : ∀ l < K, slot16 totR l =
                                              slot16 wFR l + slot16 yR0 l + slot16 yR1 l +
                                                slot16 yR2 l := by
                                            intro l hl
                                            dsimp [totR, tR2, tR1]
                                            rw [slot16_add_of_and_hi_zero htR2_hi hyR2_hi hl,
                                              slot16_add_of_and_hi_zero htR1_hi hyR1_hi hl,
                                              slot16_add_of_and_hi_zero hwFR_hi hyR0_hi hl]
                                          have htotB_sl : ∀ l < K, slot16 totB l =
                                              slot16 wFB l + slot16 yB0 l + slot16 yB1 l +
                                                slot16 yB2 l := by
                                            intro l hl
                                            dsimp [totB, tB2, tB1]
                                            rw [slot16_add_of_and_hi_zero htB2_hi hyB2_hi hl,
                                              slot16_add_of_and_hi_zero htB1_hi hyB1_hi hl,
                                              slot16_add_of_and_hi_zero hwFB_hi hyB0_hi hl]
                                          have hfR_eq : ∀ l < K,
                                              recFRed (.full totR totB yR0 yB0 yR1 yB1 yR2 yB2) l =
                                              slot16 wFR l := by
                                            intro l hl
                                            dsimp [recFRed]
                                            have := htotR_sl l hl; omega
                                          have hfB_eq : ∀ l < K,
                                              recFBlue (.full totR totB yR0 yB0 yR1 yB1 yR2 yB2) l =
                                              slot16 wFB l := by
                                            intro l hl
                                            dsimp [recFBlue]
                                            have := htotB_sl l hl; omega
                                          refine ⟨hfTot2_hi, fun l hl => ?_, hact_mono, ?_⟩
                                          · dsimp [qtabAtDepth, fTot2, fTot1]
                                            rw [hfR_eq l hl, hfB_eq l hl,
                                              slot16_add_of_and_hi_zero hfTot1_hi hwFB_hi hl,
                                              slot16_add_of_and_hi_zero hfTot_hi hwFR_hi hl]
                                          · refine ⟨fun _ => ⟨hrk_lt, hact_3⟩, htotR_hi, htotB_hi,
                                              fun s => ?_, fun l hl => ?_, fun l hl => ?_⟩
                                            · dsimp [qtabAtDepth, recYR, recYB]
                                              split_ifs <;> simp [hyR0_hi, hyB0_hi, hyR1_hi,
                                                hyB1_hi, hyR2_hi, hyB2_hi]
                                            · dsimp [qtabAtDepth, recTotR, recTotB, recYR, recYB]
                                              rw [hfR_eq l hl, hfB_eq l hl, htotR_sl l hl,
                                                htotB_sl l hl]
                                              exact ⟨rfl, rfl⟩
                                            · dsimp [qtabAtDepth]
                                              rw [hfR_eq l hl, hfB_eq l hl]
                                              dsimp [recYR, recYB]
                                              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_,
                                                fun h => ?_, fun h => ?_, fun h => ?_,
                                                fun h => ?_, fun h => ?_⟩
                                              · obtain ⟨a0, a1, a2⟩ :=
                                                  checkNz3_sound hwFR_hi hl h cFR
                                                exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                  availAt256_mkAvail256_sound hK he1_153 hl a1,
                                                  availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                                              · obtain ⟨a0, a1, a2⟩ :=
                                                  checkNz3_sound hwFB_hi hl h cFB
                                                exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                  availAt256_mkAvail256_sound hK he1_153 hl a1,
                                                  availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                                              · obtain ⟨a1, a2⟩ :=
                                                  checkNz2_sound hyR0_hi hl h cR0
                                                exact ⟨availAt256_mkAvail256_sound hK he1_153 hl a1,
                                                  availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                                              · obtain ⟨a1, a2⟩ :=
                                                  checkNz2_sound hyB0_hi hl h cB0
                                                exact ⟨availAt256_mkAvail256_sound hK he1_153 hl a1,
                                                  availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                                              · obtain ⟨a0, a2⟩ :=
                                                  checkNz2_sound hyR1_hi hl h cR1
                                                exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                  availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                                              · obtain ⟨a0, a2⟩ :=
                                                  checkNz2_sound hyB1_hi hl h cB1
                                                exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                  availAt256_mkAvail256_sound hK he2_153 hl a2⟩
                                              · obtain ⟨a0, a1⟩ :=
                                                  checkNz2_sound hyR2_hi hl h cR2
                                                exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                  availAt256_mkAvail256_sound hK he1_153 hl a1⟩
                                              · obtain ⟨a0, a1⟩ :=
                                                  checkNz2_sound hyB2_hi hl h cB2
                                                exact ⟨availAt256_mkAvail256_sound hK he0_153 hl a0,
                                                  availAt256_mkAvail256_sound hK he1_153 hl a1⟩

private lemma buildQTab_zero (maxTriRk onesK hiK low15K : ℕ) (avR avB : AvailQ)
    (baseRk span nRem fTot actE : ℕ) (ws : List ℕ) (blks : List (List ℕ)) :
    buildQTab maxTriRk onesK hiK low15K avR avB 0 baseRk span nRem fTot actE ws blks =
      stepSlotQ maxTriRk onesK hiK low15K avR avB baseRk nRem fTot actE ws blks := rfl

private lemma buildQTab_succ (maxTriRk onesK hiK low15K : ℕ) (avR avB : AvailQ)
    (d baseRk span nRem fTot actE : ℕ) (ws : List ℕ) (blks : List (List ℕ)) :
    buildQTab maxTriRk onesK hiK low15K avR avB (d + 1) baseRk span nRem fTot actE ws blks =
      (match nRem with
       | 0 => some (.zero, 0, fTot, actE, ws, blks)
       | _ =>
           match popWord ws blks with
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
                   match buildQTab maxTriRk onesK hiK low15K avR avB d baseRk sub nRem fTot actE wsP blks0 with
                   | none => none
                   | some (c0, n1, f1, e1, w1, bl1) =>
                   match buildQTab maxTriRk onesK hiK low15K avR avB d b1 sub n1 f1 e1 w1 bl1 with
                   | none => none
                   | some (c1, n2, f2, e2, w2, bl2) =>
                   match buildQTab maxTriRk onesK hiK low15K avR avB d b2 sub n2 f2 e2 w2 bl2 with
                   | none => none
                   | some (c2, n3, f3, e3, w3, bl3) =>
                   match buildQTab maxTriRk onesK hiK low15K avR avB d b3 sub n3 f3 e3 w3 bl3 with
                   | none => none
                   | some (c3, n4, f4, e4, w4, bl4) =>
                   some (mkQNode c0 c1 c2 c3, n4, f4, e4, w4, bl4)) := rfl

private lemma sum_range_four_mul (g : ℕ → ℕ) (S : ℕ) :
    ∑ i ∈ Finset.range (4 * S), g i =
      (∑ r ∈ Finset.range S, g r) +
      (∑ r ∈ Finset.range S, g (S + r)) +
      (∑ r ∈ Finset.range S, g (2 * S + r)) +
      (∑ r ∈ Finset.range S, g (3 * S + r)) := by
  have h1 : 4 * S = S + S + S + S := by ring
  rw [h1, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h2 : ∑ r ∈ Finset.range S, g (S + S + r) = ∑ r ∈ Finset.range S, g (2 * S + r) :=
    Finset.sum_congr rfl fun r _ => congrArg g (by ring)
  have h3 : ∑ r ∈ Finset.range S, g (S + S + S + r) = ∑ r ∈ Finset.range S, g (3 * S + r) :=
    Finset.sum_congr rfl fun r _ => congrArg g (by ring)
  rw [h2, h3]

lemma buildQTab_sound {N K maxPairRk accR accB depth m span nRem fTot actE : ℕ}
    {ws : List ℕ} {blks : List (List ℕ)}
    {qt : QTab} {nEnd fTot' actE' : ℕ} {ws' : List ℕ} {blks' : List (List ℕ)}
    (hN : N ≤ 18) (hK : K ≤ 4096)
    (hspan : span = 4 ^ depth)
    (hfTot_hi : fTot &&& hi16Spec K = 0)
    (hok : buildQTab (choose3Fast N) (ones16Spec K) (hi16Spec K) (ones16Spec K * 32767)
      (mkAvail256 (makeBflyMasks K) (ones16Spec K) maxPairRk accR)
      (mkAvail256 (makeBflyMasks K) (ones16Spec K) maxPairRk accB)
      depth (m * 4 ^ depth) span nRem fTot actE ws blks =
        some (qt, nEnd, fTot', actE', ws', blks')) :
    fTot' &&& hi16Spec K = 0 ∧
    (∀ l < K, slot16 fTot' l = slot16 fTot l +
      ∑ i ∈ Finset.range (4 ^ depth),
        (recFRed (qtabAtDepth depth qt (m * 4 ^ depth + i)) l +
         recFBlue (qtabAtDepth depth qt (m * 4 ^ depth + i)) l)) ∧
    (∀ b, actE.testBit b = true → actE'.testBit b = true) ∧
    (∀ i < 4 ^ depth,
      RecValid N K accR accB actE' (m * 4 ^ depth + i)
        (qtabAtDepth depth qt (m * 4 ^ depth + i))) := by
  induction depth generalizing m span nRem fTot actE ws blks qt nEnd fTot' actE' ws' blks' with
  | zero =>
      rw [buildQTab_zero] at hok
      rw [Nat.pow_zero, Nat.mul_one] at hok ⊢
      obtain ⟨h1, h2, h3, h4⟩ := stepSlotQ_sound hN hK hfTot_hi hok
      refine ⟨h1, fun l hl => ?_, h3, fun i hi => ?_⟩
      · rw [Finset.sum_range_one, Nat.add_zero, ← Nat.add_assoc]; exact h2 l hl
      · have hi0 : i = 0 := by omega
        subst hi0; rw [Nat.add_zero]; exact h4
  | succ d ih =>
      rw [buildQTab_succ] at hok
      cases nRem with
      | zero =>
          injection hok with h1; injection h1 with hq h2; injection h2 with _ h3
          injection h3 with hf h4; injection h4 with ha _
          subst hq; subst hf; subst ha
          refine ⟨hfTot_hi, fun l _ => ?_, fun _ h => h, fun i _ => ?_⟩
          · simp [qtabAtDepth_zero_qtab, recFRed, recFBlue]
          · rw [qtabAtDepth_zero_qtab]; exact RecValid.zero _ _ _ _ _ _
      | succ nRem' =>
          cases hpop : popWord ws blks with
          | none => rw [hpop] at hok; cases hok
          | some p0 =>
              rcases p0 with ⟨hdr, ws0, blks0⟩
              rw [hpop] at hok; dsimp only at hok
              cases hskip : Nat.ble (m * 4 ^ (d + 1) + span) (hdr &&& 1023) with
              | true =>
                  rw [hskip] at hok
                  injection hok with h1; injection h1 with hq h2; injection h2 with _ h3
                  injection h3 with hf h4; injection h4 with ha _
                  subst hq; subst hf; subst ha
                  refine ⟨hfTot_hi, fun l _ => ?_, fun _ h => h, fun i _ => ?_⟩
                  · simp [qtabAtDepth_zero_qtab, recFRed, recFBlue]
                  · rw [qtabAtDepth_zero_qtab]; exact RecValid.zero _ _ _ _ _ _
              | false =>
                  rw [hskip] at hok; dsimp only at hok
                  simp only [forceNat_eq] at hok
                  have hsub : span >>> 2 = 4 ^ d := by
                    rw [hspan, pow_succ, Nat.shiftRight_eq_div_pow]
                    change (4 ^ d * 4) / 4 = 4 ^ d
                    omega
                  rw [hsub] at hok
                  have hb0 : m * 4 ^ (d + 1) = (4 * m) * 4 ^ d := by rw [pow_succ]; ring
                  have hb1 : m * 4 ^ (d + 1) + 4 ^ d = (4 * m + 1) * 4 ^ d := by rw [pow_succ]; ring
                  have hb2 : m * 4 ^ (d + 1) + 4 ^ d + 4 ^ d = (4 * m + 2) * 4 ^ d := by
                    rw [pow_succ]; ring
                  have hb3 : m * 4 ^ (d + 1) + 4 ^ d + 4 ^ d + 4 ^ d = (4 * m + 3) * 4 ^ d := by
                    rw [pow_succ]; ring
                  rw [hb3, hb2, hb1, hb0] at hok
                  cases r0 : buildQTab (choose3Fast N) (ones16Spec K) (hi16Spec K)
                      (ones16Spec K * 32767) _ _ d ((4 * m) * 4 ^ d) (4 ^ d) (nRem' + 1)
                      fTot actE (hdr :: ws0) blks0 with
                  | none => rw [r0] at hok; cases hok
                  | some s0 =>
                  rcases s0 with ⟨c0, n1, f1, e1, w1, bl1⟩; rw [r0] at hok; dsimp only at hok
                  cases r1 : buildQTab (choose3Fast N) (ones16Spec K) (hi16Spec K)
                      (ones16Spec K * 32767) _ _ d ((4 * m + 1) * 4 ^ d) (4 ^ d) n1
                      f1 e1 w1 bl1 with
                  | none => rw [r1] at hok; cases hok
                  | some s1 =>
                  rcases s1 with ⟨c1, n2, f2, e2, w2, bl2⟩; rw [r1] at hok; dsimp only at hok
                  cases r2 : buildQTab (choose3Fast N) (ones16Spec K) (hi16Spec K)
                      (ones16Spec K * 32767) _ _ d ((4 * m + 2) * 4 ^ d) (4 ^ d) n2
                      f2 e2 w2 bl2 with
                  | none => rw [r2] at hok; cases hok
                  | some s2 =>
                  rcases s2 with ⟨c2, n3, f3, e3, w3, bl3⟩; rw [r2] at hok; dsimp only at hok
                  cases r3 : buildQTab (choose3Fast N) (ones16Spec K) (hi16Spec K)
                      (ones16Spec K * 32767) _ _ d ((4 * m + 3) * 4 ^ d) (4 ^ d) n3
                      f3 e3 w3 bl3 with
                  | none => rw [r3] at hok; cases hok
                  | some s3 =>
                  rcases s3 with ⟨c3, n4, f4, e4, w4, bl4⟩; rw [r3] at hok; dsimp only at hok
                  injection hok with h1; injection h1 with hq h2; injection h2 with _ h3
                  injection h3 with hf h4; injection h4 with ha _
                  subst hq; subst hf; subst ha
                  obtain ⟨hf1_hi, hf1_sl, he01, hv0⟩ := ih rfl hfTot_hi r0
                  obtain ⟨hf2_hi, hf2_sl, he12, hv1⟩ := ih rfl hf1_hi r1
                  obtain ⟨hf3_hi, hf3_sl, he23, hv2⟩ := ih rfl hf2_hi r2
                  obtain ⟨hf4_hi, hf4_sl, he34, hv3⟩ := ih rfl hf3_hi r3
                  have hchild_at : ∀ q < 4, ∀ r < 4 ^ d,
                      qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3)
                        (m * 4 ^ (d + 1) + (q * 4 ^ d + r)) =
                      qtabAtDepth d (if q = 0 then c0 else if q = 1 then c1
                        else if q = 2 then c2 else c3)
                        ((4 * m + q) * 4 ^ d + r) := by
                    intro q hq r hr
                    rw [← Nat.add_assoc, qtabAtDepth_mkQNode, qpick4_of_quot hq hr]
                    have hidx : m * 4 ^ (d + 1) + q * 4 ^ d + r = (4 * m + q) * 4 ^ d + r := by
                      rw [pow_succ]; ring
                    rw [hidx]
                  refine ⟨hf4_hi, fun l hl => ?_, fun b hb => he34 b (he23 b (he12 b (he01 b hb))),
                    fun i hi => ?_⟩
                  · rw [hf4_sl l hl, hf3_sl l hl, hf2_sl l hl, hf1_sl l hl]
                    have hrng : Finset.range (4 ^ (d + 1)) = Finset.range (4 * 4 ^ d) :=
                      congrArg Finset.range (by rw [pow_succ]; ring)
                    rw [hrng, sum_range_four_mul]
                    have s_c0 : ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3) (m * 4 ^ (d + 1) + r)) l +
                         recFBlue (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3) (m * 4 ^ (d + 1) + r)) l) =
                        ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth d c0 ((4 * m) * 4 ^ d + r)) l +
                         recFBlue (qtabAtDepth d c0 ((4 * m) * 4 ^ d + r)) l) := by
                      refine Finset.sum_congr rfl fun r hr => ?_
                      have hc := hchild_at 0 (by decide) r (Finset.mem_range.mp hr)
                      simpa using congrArg (fun rec => recFRed rec l + recFBlue rec l) hc
                    have s_c1 : ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3)
                          (m * 4 ^ (d + 1) + (4 ^ d + r))) l +
                         recFBlue (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3)
                          (m * 4 ^ (d + 1) + (4 ^ d + r))) l) =
                        ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth d c1 ((4 * m + 1) * 4 ^ d + r)) l +
                         recFBlue (qtabAtDepth d c1 ((4 * m + 1) * 4 ^ d + r)) l) := by
                      refine Finset.sum_congr rfl fun r hr => ?_
                      have hc := hchild_at 1 (by decide) r (Finset.mem_range.mp hr)
                      simpa using congrArg (fun rec => recFRed rec l + recFBlue rec l) hc
                    have s_c2 : ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3)
                          (m * 4 ^ (d + 1) + (2 * 4 ^ d + r))) l +
                         recFBlue (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3)
                          (m * 4 ^ (d + 1) + (2 * 4 ^ d + r))) l) =
                        ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth d c2 ((4 * m + 2) * 4 ^ d + r)) l +
                         recFBlue (qtabAtDepth d c2 ((4 * m + 2) * 4 ^ d + r)) l) := by
                      refine Finset.sum_congr rfl fun r hr => ?_
                      have hc := hchild_at 2 (by decide) r (Finset.mem_range.mp hr)
                      simpa using congrArg (fun rec => recFRed rec l + recFBlue rec l) hc
                    have s_c3 : ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3)
                          (m * 4 ^ (d + 1) + (3 * 4 ^ d + r))) l +
                         recFBlue (qtabAtDepth (d + 1) (mkQNode c0 c1 c2 c3)
                          (m * 4 ^ (d + 1) + (3 * 4 ^ d + r))) l) =
                        ∑ r ∈ Finset.range (4 ^ d),
                        (recFRed (qtabAtDepth d c3 ((4 * m + 3) * 4 ^ d + r)) l +
                         recFBlue (qtabAtDepth d c3 ((4 * m + 3) * 4 ^ d + r)) l) := by
                      refine Finset.sum_congr rfl fun r hr => ?_
                      have hc := hchild_at 3 (by decide) r (Finset.mem_range.mp hr)
                      simpa using congrArg (fun rec => recFRed rec l + recFBlue rec l) hc
                    rw [s_c0, s_c1, s_c2, s_c3]; ring
                  · have hpos_d : 0 < 4 ^ d := Nat.pos_of_ne_zero (by positivity)
                    let q := i / 4 ^ d
                    let r := i % 4 ^ d
                    have hr : r < 4 ^ d := Nat.mod_lt i hpos_d
                    have hq : q < 4 := by
                      have h4pow : 4 ^ (d + 1) = 4 ^ d * 4 := pow_succ 4 d
                      rw [h4pow] at hi
                      exact Nat.div_lt_of_lt_mul hi
                    have hi_eq : i = q * 4 ^ d + r := by
                      dsimp [q, r]
                      rw [Nat.mul_comm, Nat.div_add_mod]
                    rw [hi_eq, hchild_at q hq r hr]
                    have hidx_eq : m * 4 ^ (d + 1) + (q * 4 ^ d + r) = (4 * m + q) * 4 ^ d + r := by
                      rw [pow_succ]; ring
                    rw [hidx_eq]
                    have hqc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
                      revert hq; generalize q = q'; intro hq'; omega
                    rcases hqc with hq0 | hq1 | hq2 | hq3
                    · rw [hq0]; simp only [↓reduceIte, Nat.add_zero]
                      exact (hv0 r hr).mono_actE fun b hb => he34 b (he23 b (he12 b hb))
                    · rw [hq1]; simp only [Nat.one_ne_zero, ↓reduceIte]
                      exact (hv1 r hr).mono_actE fun b hb => he34 b (he23 b hb)
                    · rw [hq2]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                      exact (hv2 r hr).mono_actE fun b hb => he34 b hb
                    · rw [hq3]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                      exact hv3 r hr

end QTabDecoder

/-! ### 4. Incidence Sum Bijection (`sum_edgeInc_eq_sum_tri`) & `loopEdgesQ_sound` -/

section IncidenceAndEdges

private lemma triEdges_distinct {rk : ℕ} (hrk : rk < 816) :
    triE0 rk ≠ triE1 rk ∧ triE0 rk ≠ triE2 rk ∧ triE1 rk ≠ triE2 rk := by
  obtain ⟨tPack, e24, _, _, _, _, he24, hab, hbc, _, _, he0, he1, he2, _⟩ :=
    triSimd18_entry_spec hrk
  unfold triE0 triE1 triE2
  rw [he24]; dsimp only; rw [he0, he1, he2]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (pairRankOrd_inj hab (lt_trans hab hbc) h).2; omega
  · have := (pairRankOrd_inj hab hbc h).1; omega
  · have := (pairRankOrd_inj (lt_trans hab hbc) hbc h).1; omega

private lemma triEdges_lt_choose2Fast {N rk : ℕ} (hN : N ≤ 18) (hrk : rk < choose3Fast N) :
    triE0 rk < choose2Fast N ∧ triE1 rk < choose2Fast N ∧ triE2 rk < choose2Fast N := by
  obtain ⟨tPack, ht1, _, hab, hbc, hcN, _⟩ := triTrie18_entry_spec hN hrk
  have h816 : rk < 816 := lt_of_lt_of_le hrk (choose3Fast_le_816 hN)
  obtain ⟨tPack2, e24, _, _, _, ht2, he24, _, _, _, _, he0, he1, he2, _⟩ :=
    triSimd18_entry_spec h816
  rw [ht1] at ht2; injection ht2 with htp; subst htp
  unfold triE0 triE1 triE2; rw [he24]; dsimp only; rw [he0, he1, he2]
  exact ⟨pairRankOrd_lt hab (lt_trans hbc hcN), pairRankOrd_lt (lt_trans hab hbc) hcN,
    pairRankOrd_lt hbc hcN⟩

private lemma checkOneEdgeIncSlot18_unpack {e incPack j : ℕ}
    (h : checkOneEdgeIncSlot18 e incPack j = true) :
    ∃ pPack tPack e24,
      trieGet pairTrie18 e = some pPack ∧
      trieGet triTrie18 (edgeIncRk incPack j) = some tPack ∧
      trieGet triEdgesTrie18 (edgeIncRk incPack j) = some e24 ∧
      edgeIncRk incPack j < 816 ∧
      (∀ j', j = j' + 1 → edgeIncRk incPack j' < edgeIncRk incPack j) ∧
      tri18C tPack = (if Nat.ble (pair18V pPack) (j + 2) then j + 2 else pair18V pPack) ∧
      ((edgeIncSlot incPack j = 0 ∧ e = e24 &&& 255) ∨
       (edgeIncSlot incPack j = 1 ∧ e = (e24 >>> 8) &&& 255) ∨
       (edgeIncSlot incPack j = 2 ∧ e = e24 >>> 16)) := by
  unfold checkOneEdgeIncSlot18 at h
  dsimp only at h
  cases hp : trieGet pairTrie18 e with
  | none => rw [hp] at h; cases h
  | some pPack =>
  cases ht : trieGet triTrie18 (edgeIncRk incPack j) with
  | none => rw [hp, ht] at h; cases h
  | some tPack =>
  cases he : trieGet triEdgesTrie18 (edgeIncRk incPack j) with
  | none => rw [hp, ht, he] at h; cases h
  | some e24 =>
      rw [hp, ht, he] at h; dsimp only at h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      refine ⟨pPack, tPack, e24, rfl, rfl, rfl, natBlt_eq_true_iff.mp h.1.1.1,
        fun j' hj => ?_, Nat.eq_of_beq_eq_true h.1.2, ?_⟩
      · have hprev := h.1.1.2
        subst hj
        exact natBlt_eq_true_iff.mp hprev
      · rcases h.2 with (⟨s0, e0⟩ | ⟨s1, e1⟩) | ⟨s2, e2⟩
        · exact Or.inl ⟨Nat.eq_of_beq_eq_true s0, Nat.eq_of_beq_eq_true e0⟩
        · exact Or.inr (Or.inl ⟨Nat.eq_of_beq_eq_true s1, Nat.eq_of_beq_eq_true e1⟩)
        · exact Or.inr (Or.inr ⟨Nat.eq_of_beq_eq_true s2, Nat.eq_of_beq_eq_true e2⟩)

private lemma edgeIncRk_strictMono {e incPack : ℕ}
    (hsl : ∀ j < 16, checkOneEdgeIncSlot18 e incPack j = true) :
    ∀ {j1 j2 : ℕ}, j1 < j2 → j2 < 16 → edgeIncRk incPack j1 < edgeIncRk incPack j2 := by
  intro j1 j2 hlt hj2
  induction j2 with
  | zero => omega
  | succ j' ih =>
      obtain ⟨_, _, _, _, _, _, _, hprev, _, _⟩ :=
        checkOneEdgeIncSlot18_unpack (hsl (j' + 1) hj2)
      have hstep : edgeIncRk incPack j' < edgeIncRk incPack (j' + 1) :=
        hprev j' rfl
      by_cases heq : j1 = j'
      · subst heq; exact hstep
      · exact lt_trans (ih (by omega) (by omega)) hstep

lemma sum_edgeInc_eq_sum_tri {N e incPack : ℕ}
    (hN : N ≤ 18) (he : e < choose2Fast N)
    (hinc : trieGet edgeIncTrie18 e = some incPack)
    (F : ℕ → ℕ → ℕ) :
    ∑ j ∈ Finset.range (N - 2), F (edgeIncRk incPack j) (edgeIncSlot incPack j) =
      ∑ rk ∈ Finset.range (choose3Fast N),
        ((if e = triE0 rk then F rk 0 else 0) +
         (if e = triE1 rk then F rk 1 else 0) +
         (if e = triE2 rk then F rk 2 else 0)) := by
  have he153 : e < 153 := lt_of_lt_of_le he (choose2Fast_mono hN)
  obtain ⟨inc2, hinc2, hsl⟩ := edgeInc18_exists he153
  rw [hinc] at hinc2; injection hinc2 with hi; subst hi
  obtain ⟨pPack, hp_get, _, _, hvN, _, _, _⟩ := pairTrie18_entry_spec hN he
  have hN2 : 2 ≤ N := by omega
  let S := (Finset.range (choose3Fast N)).filter
    (fun rk => e = triE0 rk ∨ e = triE1 rk ∨ e = triE2 rk)
  have hrhs_filter :
      ∑ rk ∈ Finset.range (choose3Fast N),
        ((if e = triE0 rk then F rk 0 else 0) +
         (if e = triE1 rk then F rk 1 else 0) +
         (if e = triE2 rk then F rk 2 else 0)) =
      ∑ rk ∈ S,
        ((if e = triE0 rk then F rk 0 else 0) +
         (if e = triE1 rk then F rk 1 else 0) +
         (if e = triE2 rk then F rk 2 else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (choose3Fast N))
      (fun rk => e = triE0 rk ∨ e = triE1 rk ∨ e = triE2 rk)]
    suffices h0 : ∑ x ∈ (Finset.range (choose3Fast N)).filter
        (fun rk => ¬(e = triE0 rk ∨ e = triE1 rk ∨ e = triE2 rk)),
        ((if e = triE0 x then F x 0 else 0) + (if e = triE1 x then F x 1 else 0) +
         (if e = triE2 x then F x 2 else 0)) = 0 by
      rw [h0, Nat.add_zero]
    refine Finset.sum_eq_zero fun rk hrk => ?_
    have hnot := (Finset.mem_filter.mp hrk).2
    push_neg at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2]
  rw [hrhs_filter]
  refine Finset.sum_bij (fun j _ => edgeIncRk incPack j) ?_ ?_ ?_ ?_
  · -- Maps `j < N - 2` into `S`
    intro j hj
    have hj_lt : j < N - 2 := Finset.mem_range.mp hj
    have hj16 : j < 16 := by omega
    obtain ⟨pPack2, tPack, e24, hp2, ht, he_t, hrk816, _, hc_eq, hsl_or⟩ :=
      checkOneEdgeIncSlot18_unpack (hsl j hj16)
    rw [hp_get] at hp2; injection hp2 with hpp; subst hpp
    have hc_lt : tri18C tPack < N := by
      rw [hc_eq]; split_ifs <;> omega
    obtain ⟨tPack', _, _, _, _, ht', _, _, _, _, hrk_c1, _⟩ := triSimd18_entry_spec hrk816
    rw [ht] at ht'; injection ht' with htp; subst htp
    have hrk_N : edgeIncRk incPack j < choose3Fast N :=
      lt_of_lt_of_le hrk_c1 (choose3Fast_mono hc_lt)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk_N, ?_⟩
    unfold triE0 triE1 triE2; rw [he_t]; dsimp only
    rcases hsl_or with ⟨_, h0⟩ | ⟨_, h1'⟩ | ⟨_, h2⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1')
    · exact Or.inr (Or.inr h2)
  · -- Injectivity on `range (N - 2)`
    intro j1 hj1 j2 hj2 heq
    have h1 : j1 < 16 := by have := Finset.mem_range.mp hj1; omega
    have h2 : j2 < 16 := by have := Finset.mem_range.mp hj2; omega
    rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (edgeIncRk_strictMono hsl hlt h2))
    · rfl
    · exact absurd heq (ne_of_gt (edgeIncRk_strictMono hsl hgt h1))
  · -- Surjectivity onto `S`
    intro rk hrk
    obtain ⟨hrk_mem, he_or⟩ := Finset.mem_filter.mp hrk
    have hrk_N : rk < choose3Fast N := Finset.mem_range.mp hrk_mem
    obtain ⟨tPack, ht_N, _, hab, hbc, hcN, _⟩ := triTrie18_entry_spec hN hrk_N
    have hrk816 : rk < 816 := lt_of_lt_of_le hrk_N (choose3Fast_le_816 hN)
    obtain ⟨tPack2, e24, inc0, inc1, inc2, ht2, he24, _, _, _, _, he0, he1, he2,
      hi0, hr0, _, hi1, hr1, _, hi2, hr2, _⟩ := triSimd18_entry_spec hrk816
    rw [ht_N] at ht2; injection ht2 with htp; subst htp
    unfold triE0 triE1 triE2 at he_or
    rw [he24] at he_or; dsimp only at he_or
    rw [he0, he1, he2] at he_or
    rcases he_or with rfl | rfl | rfl
    · rw [hinc] at hi0; injection hi0 with h0; subst h0
      exact ⟨tri18C tPack - 2, Finset.mem_range.mpr (by omega), hr0⟩
    · rw [hinc] at hi1; injection hi1 with h1; subst h1
      exact ⟨tri18B tPack - 1, Finset.mem_range.mpr (by omega), hr1⟩
    · rw [hinc] at hi2; injection hi2 with h2; subst h2
      exact ⟨tri18A tPack, Finset.mem_range.mpr (by omega), hr2⟩
  · -- Value equality
    intro j hj
    have hj16 : j < 16 := by have := Finset.mem_range.mp hj; omega
    obtain ⟨_, _, e24, _, _, he_t, hrk816, _, _, hsl_or⟩ :=
      checkOneEdgeIncSlot18_unpack (hsl j hj16)
    obtain ⟨hne01, hne02, hne12⟩ := triEdges_distinct hrk816
    have he0_eq : e24 &&& 255 = triE0 (edgeIncRk incPack j) := by unfold triE0; rw [he_t]
    have he1_eq : (e24 >>> 8) &&& 255 = triE1 (edgeIncRk incPack j) := by
      unfold triE1; rw [he_t]
    have he2_eq : e24 >>> 16 = triE2 (edgeIncRk incPack j) := by unfold triE2; rw [he_t]
    rw [he0_eq, he1_eq, he2_eq] at hsl_or
    rcases hsl_or with ⟨hs0, he0'⟩ | ⟨hs1, he1'⟩ | ⟨hs2, he2'⟩
    · rw [hs0, he0']; simp [hne01, hne02]
    · rw [hs1, he1']; simp [Ne.symm hne01, hne12]
    · rw [hs2, he2']; simp [Ne.symm hne02, Ne.symm hne12]

private lemma sumEdgeIncGo_zero (triTab : QTab) (incPack lR lB wR wB ovf : ℕ) :
    sumEdgeIncGo triTab 0 incPack lR lB wR wB ovf = (lR, lB, wR, wB, ovf) := rfl

private lemma sumEdgeIncGo_succ (triTab : QTab) (rem incPack lR lB wR wB ovf : ℕ) :
    sumEdgeIncGo triTab (rem + 1) incPack lR lB wR wB ovf =
      (forceNat (incPack &&& 1023) fun rk =>
       forceNat (incPack >>> 12) fun incPack' =>
       match qtabAt1024 triTab rk with
       | .zero => sumEdgeIncGo triTab rem incPack' lR lB wR wB ovf
       | .fixedR tR =>
           forceNat (lR + tR) fun lR' =>
           forceNat (ovf ||| lR') fun ovf' =>
           sumEdgeIncGo triTab rem incPack' lR' lB wR wB ovf'
       | .fixedB tB =>
           forceNat (lB + tB) fun lB' =>
           forceNat (ovf ||| lB') fun ovf' =>
           sumEdgeIncGo triTab rem incPack' lR lB' wR wB ovf'
       | .fixedRB tR tB =>
           forceNat (lR + tR) fun lR' =>
           forceNat (lB + tB) fun lB' =>
           forceNat (ovf ||| lR' ||| lB') fun ovf' =>
           sumEdgeIncGo triTab rem incPack' lR' lB' wR wB ovf'
       | .full tR tB yr0 yb0 yr1 yb1 yr2 yb2 =>
           forceNat ((incPack >>> 10) &&& 3) fun slot =>
           let yr := @Bool.casesOn (fun _ => Nat) (Nat.beq slot 0)
             (@Bool.casesOn (fun _ => Nat) (Nat.beq slot 1) yr2 yr1) yr0
           let yb := @Bool.casesOn (fun _ => Nat) (Nat.beq slot 0)
             (@Bool.casesOn (fun _ => Nat) (Nat.beq slot 1) yb2 yb1) yb0
           forceNat (lR + tR) fun lR' =>
           forceNat (lB + tB) fun lB' =>
           forceNat (wR + yr) fun wR' =>
           forceNat (wB + yb) fun wB' =>
           forceNat (ovf ||| lR' ||| lB' ||| wR' ||| wB') fun ovf' =>
           sumEdgeIncGo triTab rem incPack' lR' lB' wR' wB' ovf') := rfl

private lemma sumEdgeIncGo_ovf_mono (triTab : QTab) (rem incPack lR lB wR wB ovf : ℕ) :
    ∀ b, ovf.testBit b = true →
      (sumEdgeIncGo triTab rem incPack lR lB wR wB ovf).2.2.2.2.testBit b = true := by
  induction rem generalizing incPack lR lB wR wB ovf with
  | zero => intro _ h; exact h
  | succ r ih =>
      intro b hb
      rw [sumEdgeIncGo_succ]; simp only [forceNat_eq]
      cases qtabAt1024 triTab (incPack &&& 1023) <;> dsimp only <;>
        apply ih <;> simp [Nat.testBit_or, hb]

private lemma sumEdgeIncGo_sound {K : ℕ} {triTab : QTab}
    (htab : ∀ rk < 1024,
      recTotR (qtabAt1024 triTab rk) &&& hi16Spec K = 0 ∧
      recTotB (qtabAt1024 triTab rk) &&& hi16Spec K = 0 ∧
      ∀ s, recYR (qtabAt1024 triTab rk) s &&& hi16Spec K = 0 ∧
           recYB (qtabAt1024 triTab rk) s &&& hi16Spec K = 0)
    (rem j0 incPack lR lB wR wB ovf : ℕ)
    (hlR : lR &&& hi16Spec K = 0) (hlB : lB &&& hi16Spec K = 0)
    (hwR : wR &&& hi16Spec K = 0) (hwB : wB &&& hi16Spec K = 0)
    (hovfF : (sumEdgeIncGo triTab rem (incPack >>> (12 * j0)) lR lB wR wB ovf).2.2.2.2 &&&
      hi16Spec K = 0) :
    let res := sumEdgeIncGo triTab rem (incPack >>> (12 * j0)) lR lB wR wB ovf
    ∀ l < K,
      slot16 res.1 l = slot16 lR l +
        ∑ i ∈ Finset.range rem,
          slot16 (recTotR (qtabAt1024 triTab (edgeIncRk incPack (j0 + i)))) l ∧
      slot16 res.2.1 l = slot16 lB l +
        ∑ i ∈ Finset.range rem,
          slot16 (recTotB (qtabAt1024 triTab (edgeIncRk incPack (j0 + i)))) l ∧
      slot16 res.2.2.1 l = slot16 wR l +
        ∑ i ∈ Finset.range rem,
          slot16 (recYR (qtabAt1024 triTab (edgeIncRk incPack (j0 + i)))
            (edgeIncSlot incPack (j0 + i))) l ∧
      slot16 res.2.2.2.1 l = slot16 wB l +
        ∑ i ∈ Finset.range rem,
          slot16 (recYB (qtabAt1024 triTab (edgeIncRk incPack (j0 + i)))
            (edgeIncSlot incPack (j0 + i))) l := by
  induction rem generalizing j0 lR lB wR wB ovf with
  | zero =>
      intro res l _
      dsimp [res]
      rw [sumEdgeIncGo_zero]
      simp
  | succ r ih =>
      intro res l hl
      have hovf_sub : ∀ m,
          (∀ b, m.testBit b = true →
            (sumEdgeIncGo triTab (r + 1) (incPack >>> (12 * j0)) lR lB wR wB ovf).2.2.2.2.testBit b
              = true) →
          m &&& hi16Spec K = 0 := by
        intro m hm
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        cases hmk : m.testBit k with
        | false => rfl
        | true =>
            have hfk := hm k hmk
            have h0 := congrArg (fun x => x.testBit k) hovfF
            rw [Nat.testBit_and, hfk, Bool.true_and, Nat.zero_testBit] at h0
            exact h0
      have hrk_def : (incPack >>> (12 * j0)) &&& 1023 = edgeIncRk incPack j0 := rfl
      have hsl_def : ((incPack >>> (12 * j0)) >>> 10) &&& 3 = edgeIncSlot incPack j0 := by
        unfold edgeIncSlot; rw [Nat.shiftRight_add]
      have hsh_next : (incPack >>> (12 * j0)) >>> 12 = incPack >>> (12 * (j0 + 1)) := by
        rw [← Nat.shiftRight_add, ← Nat.mul_succ]
      have hrk_lt : edgeIncRk incPack j0 < 1024 := by
        unfold edgeIncRk
        have h1023 : (1023 : ℕ) = 2 ^ 10 - 1 := rfl
        rw [h1023, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      obtain ⟨htR_hi, htB_hi, hy_hi⟩ := htab (edgeIncRk incPack j0) hrk_lt
      dsimp [res] at hovfF ⊢
      rw [sumEdgeIncGo_succ] at hovfF ⊢
      simp only [forceNat_eq, hrk_def, hsl_def, hsh_next] at hovfF ⊢
      have hsum_sh : ∀ (g : ℕ → ℕ),
          ∑ i ∈ Finset.range (r + 1), g (j0 + i) =
            g j0 + ∑ i ∈ Finset.range r, g (j0 + 1 + i) := by
        intro g
        rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
        refine congrArg (g j0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
        rw [show j0 + (i + 1) = j0 + 1 + i by ring]
      rw [hsum_sh (fun k => slot16 (recTotR (qtabAt1024 triTab (edgeIncRk incPack k))) l),
          hsum_sh (fun k => slot16 (recTotB (qtabAt1024 triTab (edgeIncRk incPack k))) l),
          hsum_sh (fun k => slot16 (recYR (qtabAt1024 triTab (edgeIncRk incPack k))
            (edgeIncSlot incPack k)) l),
          hsum_sh (fun k => slot16 (recYB (qtabAt1024 triTab (edgeIncRk incPack k))
            (edgeIncSlot incPack k)) l)]
      cases hq : qtabAt1024 triTab (edgeIncRk incPack j0) with
      | zero =>
          rw [hq] at hovfF htR_hi htB_hi hy_hi; dsimp only at hovfF ⊢
          obtain ⟨i1, i2, i3, i4⟩ := ih (j0 + 1) lR lB wR wB ovf hlR hlB hwR hwB hovfF l hl
          simp only [recTotR, recTotB, recYR, recYB, slot16_zero, Nat.zero_add]
          exact ⟨i1, i2, i3, i4⟩
      | fixedR tR =>
          rw [hq] at hovfF htR_hi; dsimp only [recTotR] at hovfF htR_hi ⊢
          have hlR'_hi : (lR + tR) &&& hi16Spec K = 0 := by
            apply hovf_sub
            intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsh_next, hq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by simp [Nat.testBit_or, hb])
          obtain ⟨i1, i2, i3, i4⟩ :=
            ih (j0 + 1) (lR + tR) lB wR wB (ovf ||| (lR + tR)) hlR'_hi hlB hwR hwB hovfF l hl
          rw [slot16_add_of_and_hi_zero hlR htR_hi hl] at i1
          dsimp only [recTotR, recTotB, recYR, recYB]
          simp only [slot16_zero, Nat.zero_add]
          exact ⟨i1.trans (Nat.add_assoc _ _ _), i2, i3, i4⟩
      | fixedB tB =>
          rw [hq] at hovfF htB_hi; dsimp only [recTotB] at hovfF htB_hi ⊢
          have hlB'_hi : (lB + tB) &&& hi16Spec K = 0 := by
            apply hovf_sub
            intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsh_next, hq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by simp [Nat.testBit_or, hb])
          obtain ⟨i1, i2, i3, i4⟩ :=
            ih (j0 + 1) lR (lB + tB) wR wB (ovf ||| (lB + tB)) hlR hlB'_hi hwR hwB hovfF l hl
          rw [slot16_add_of_and_hi_zero hlB htB_hi hl] at i2
          dsimp only [recTotR, recTotB, recYR, recYB]
          simp only [slot16_zero, Nat.zero_add]
          exact ⟨i1, i2.trans (Nat.add_assoc _ _ _), i3, i4⟩
      | fixedRB tR tB =>
          rw [hq] at hovfF htR_hi htB_hi; dsimp only [recTotR, recTotB] at hovfF htR_hi htB_hi ⊢
          have hlR'_hi : (lR + tR) &&& hi16Spec K = 0 := by
            apply hovf_sub
            intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsh_next, hq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by simp [Nat.testBit_or, hb])
          have hlB'_hi : (lB + tB) &&& hi16Spec K = 0 := by
            apply hovf_sub
            intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsh_next, hq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by simp [Nat.testBit_or, hb])
          obtain ⟨i1, i2, i3, i4⟩ :=
            ih (j0 + 1) (lR + tR) (lB + tB) wR wB (ovf ||| (lR + tR) ||| (lB + tB))
              hlR'_hi hlB'_hi hwR hwB hovfF l hl
          rw [slot16_add_of_and_hi_zero hlR htR_hi hl] at i1
          rw [slot16_add_of_and_hi_zero hlB htB_hi hl] at i2
          dsimp only [recTotR, recTotB, recYR, recYB]
          simp only [slot16_zero, Nat.zero_add]
          exact ⟨i1.trans (Nat.add_assoc _ _ _), i2.trans (Nat.add_assoc _ _ _), i3, i4⟩
      | full tR tB yr0 yb0 yr1 yb1 yr2 yb2 =>
          have hyr_eq : (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 0)
              (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 1) yr2 yr1) yr0) =
              recYR (.full tR tB yr0 yb0 yr1 yb1 yr2 yb2) (edgeIncSlot incPack j0) := by
            generalize edgeIncSlot incPack j0 = sl
            dsimp [recYR]
            by_cases h0 : sl = 0
            · rw [h0]; rfl
            · have hb0 : Nat.beq sl 0 = false := natBeq_eq_false_iff.mpr h0
              rw [if_neg h0, hb0]; dsimp only
              by_cases h1 : sl = 1
              · rw [h1]; rfl
              · have hb1 : Nat.beq sl 1 = false := natBeq_eq_false_iff.mpr h1
                rw [if_neg h1, hb1]
          have hyb_eq : (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 0)
              (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 1) yb2 yb1) yb0) =
              recYB (.full tR tB yr0 yb0 yr1 yb1 yr2 yb2) (edgeIncSlot incPack j0) := by
            generalize edgeIncSlot incPack j0 = sl
            dsimp [recYB]
            by_cases h0 : sl = 0
            · rw [h0]; rfl
            · have hb0 : Nat.beq sl 0 = false := natBeq_eq_false_iff.mpr h0
              rw [if_neg h0, hb0]; dsimp only
              by_cases h1 : sl = 1
              · rw [h1]; rfl
              · have hb1 : Nat.beq sl 1 = false := natBeq_eq_false_iff.mpr h1
                rw [if_neg h1, hb1]
          rw [hq] at hovfF htR_hi htB_hi hy_hi
          dsimp only [recTotR, recTotB] at htR_hi htB_hi
          change (sumEdgeIncGo triTab r (incPack >>> (12 * (j0 + 1))) (lR + tR) (lB + tB)
            (wR + (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 0)
              (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 1) yr2 yr1) yr0))
            (wB + (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 0)
              (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 1) yb2 yb1) yb0))
            (ovf ||| (lR + tR) ||| (lB + tB) |||
              (wR + (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 0)
                (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 1) yr2 yr1) yr0)) |||
              (wB + (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 0)
                (@Bool.casesOn (fun _ => Nat) (Nat.beq (edgeIncSlot incPack j0) 1) yb2 yb1) yb0)))).2.2.2.2
            &&& hi16Spec K = 0 at hovfF
          rw [hyr_eq, hyb_eq] at hovfF
          set sl := edgeIncSlot incPack j0
          set yr := recYR (.full tR tB yr0 yb0 yr1 yb1 yr2 yb2) sl
          set yb := recYB (.full tR tB yr0 yb0 yr1 yb1 yr2 yb2) sl
          have hlR'_hi : (lR + tR) &&& hi16Spec K = 0 := by
            apply hovf_sub; intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsl_def, hsh_next, hq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by simp [Nat.testBit_or, hb])
          have hlB'_hi : (lB + tB) &&& hi16Spec K = 0 := by
            apply hovf_sub; intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsl_def, hsh_next, hq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by simp [Nat.testBit_or, hb])
          have hwR'_hi : (wR + yr) &&& hi16Spec K = 0 := by
            apply hovf_sub; intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsl_def, hsh_next, hq]
            have h1 : (wR + (@Bool.rec (fun _ => Nat)
                (@Bool.rec (fun _ => Nat) yr2 yr1 (Nat.beq sl 1)) yr0 (Nat.beq sl 0))) =
                wR + yr := by
              change wR + (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 0)
                (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 1) yr2 yr1) yr0) = wR + yr
              rw [hyr_eq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by rw [h1]; simp [Nat.testBit_or, hb])
          have hwB'_hi : (wB + yb) &&& hi16Spec K = 0 := by
            apply hovf_sub; intro b hb
            rw [sumEdgeIncGo_succ]; simp only [forceNat_eq, hrk_def, hsl_def, hsh_next, hq]
            have h1 : (wB + (@Bool.rec (fun _ => Nat)
                (@Bool.rec (fun _ => Nat) yb2 yb1 (Nat.beq sl 1)) yb0 (Nat.beq sl 0))) =
                wB + yb := by
              change wB + (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 0)
                (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 1) yb2 yb1) yb0) = wB + yb
              rw [hyb_eq]
            exact sumEdgeIncGo_ovf_mono _ _ _ _ _ _ _ _ b (by rw [h1]; simp [Nat.testBit_or, hb])
          obtain ⟨i1, i2, i3, i4⟩ :=
            ih (j0 + 1) (lR + tR) (lB + tB) (wR + yr) (wB + yb)
              (ovf ||| (lR + tR) ||| (lB + tB) ||| (wR + yr) ||| (wB + yb))
              hlR'_hi hlB'_hi hwR'_hi hwB'_hi hovfF l hl
          dsimp only [recTotR, recTotB] at ⊢
          have h1R : (@Bool.rec (fun _ => Nat)
              (@Bool.rec (fun _ => Nat) yr2 yr1 (Nat.beq sl 1)) yr0 (Nat.beq sl 0)) = yr := by
            change (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 0)
              (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 1) yr2 yr1) yr0) = yr
            exact hyr_eq
          have h1B : (@Bool.rec (fun _ => Nat)
              (@Bool.rec (fun _ => Nat) yb2 yb1 (Nat.beq sl 1)) yb0 (Nat.beq sl 0)) = yb := by
            change (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 0)
              (@Bool.casesOn (fun _ => Nat) (Nat.beq sl 1) yb2 yb1) yb0) = yb
            exact hyb_eq
          rw [h1R, h1B]
          rw [slot16_add_of_and_hi_zero hlR htR_hi hl] at i1
          rw [slot16_add_of_and_hi_zero hlB htB_hi hl] at i2
          rw [slot16_add_of_and_hi_zero hwR (hy_hi sl).1 hl] at i3
          rw [slot16_add_of_and_hi_zero hwB (hy_hi sl).2 hl] at i4
          exact ⟨i1.trans (Nat.add_assoc _ _ _), i2.trans (Nat.add_assoc _ _ _),
            i3.trans (Nat.add_assoc _ _ _), i4.trans (Nat.add_assoc _ _ _)⟩

private noncomputable def edgeWildR (N : ℕ) (triTab : QTab) (e l : ℕ) : ℕ :=
  ∑ rk ∈ Finset.range (choose3Fast N),
    ((if e = triE0 rk then slot16 (recYR (qtabAt1024 triTab rk) 0) l else 0) +
     (if e = triE1 rk then slot16 (recYR (qtabAt1024 triTab rk) 1) l else 0) +
     (if e = triE2 rk then slot16 (recYR (qtabAt1024 triTab rk) 2) l else 0))

private noncomputable def edgeWildB (N : ℕ) (triTab : QTab) (e l : ℕ) : ℕ :=
  ∑ rk ∈ Finset.range (choose3Fast N),
    ((if e = triE0 rk then slot16 (recYB (qtabAt1024 triTab rk) 0) l else 0) +
     (if e = triE1 rk then slot16 (recYB (qtabAt1024 triTab rk) 1) l else 0) +
     (if e = triE2 rk then slot16 (recYB (qtabAt1024 triTab rk) 2) l else 0))

private noncomputable def edgeLoadCapR (N : ℕ) (triTab : QTab) (e l : ℕ) : ℕ :=
  ∑ rk ∈ Finset.range (choose3Fast N),
    slot16 (recTotR (qtabAt1024 triTab rk)) l *
      ((if e = triE0 rk then 1 else 0) +
       (if e = triE1 rk then 1 else 0) +
       (if e = triE2 rk then 1 else 0))

private noncomputable def edgeLoadCapB (N : ℕ) (triTab : QTab) (e l : ℕ) : ℕ :=
  ∑ rk ∈ Finset.range (choose3Fast N),
    slot16 (recTotB (qtabAt1024 triTab rk)) l *
      ((if e = triE0 rk then 1 else 0) +
       (if e = triE1 rk then 1 else 0) +
       (if e = triE2 rk then 1 else 0))

private lemma loopEdgesQ_zero (nm2 hiK ceilVec : ℕ) (triTab : QTab) (e actMask totVec : ℕ) :
    loopEdgesQ nm2 hiK ceilVec triTab 0 e actMask totVec = some totVec := rfl

private lemma loopEdgesQ_succ (nm2 hiK ceilVec : ℕ) (triTab : QTab)
    (rem e actMask totVec : ℕ) :
    loopEdgesQ nm2 hiK ceilVec triTab (rem + 1) e actMask totVec =
      (forceNat (e + 1) fun e' =>
       forceNat (actMask >>> 1) fun actMask' =>
       match Nat.beq (actMask &&& 1) 0 with
       | true => loopEdgesQ nm2 hiK ceilVec triTab rem e' actMask' totVec
       | false =>
           match trieGet edgeIncTrie18 e with
           | none => none
           | some incPack =>
               @Prod.casesOn Nat (Nat × Nat × Nat × Nat) (fun _ => Option Nat)
                 (sumEdgeIncQ triTab nm2 incPack) fun lR p1 =>
               @Prod.casesOn Nat (Nat × Nat × Nat) (fun _ => Option Nat) p1 fun lB p2 =>
               @Prod.casesOn Nat (Nat × Nat) (fun _ => Option Nat) p2 fun wR p3 =>
               @Prod.casesOn Nat Nat (fun _ => Option Nat) p3 fun wB ovf =>
               forceNat (totVec + wR) fun totVec' =>
               match Nat.beq wR wB &&
                     Nat.beq ((lR ||| lB ||| wR ||| ovf ||| totVec') &&& hiK) 0 &&
                     Nat.beq ((ceilVec - lR) &&& hiK) hiK &&
                     Nat.beq ((ceilVec - lB) &&& hiK) hiK with
               | false => none
               | true => loopEdgesQ nm2 hiK ceilVec triTab rem e' actMask' totVec') := rfl

private lemma loopEdgesQ_sound {N K accR accB actE denomVec : ℕ} {triTab : QTab}
    (hN : N ≤ 18) (hK : 0 < K)
    (hd_lt : denomVec < 2 ^ (16 * K)) (hd_hi : denomVec &&& hi16Spec K = 0)
    (hvalid : ∀ rk < 1024, RecValid N K accR accB actE rk (qtabAt1024 triTab rk))
    (rem e0 totIn totOut : ℕ)
    (he_end : e0 + rem ≤ choose2Fast N)
    (htot_hi : totIn &&& hi16Spec K = 0)
    (hok : loopEdgesQ (N - 2) (hi16Spec K) (hi16Spec K + denomVec) triTab
      rem e0 (actE >>> e0) totIn = some totOut) :
    totOut &&& hi16Spec K = 0 ∧
    (∀ l < K, slot16 totOut l = slot16 totIn l +
      ∑ i ∈ Finset.range rem, edgeWildR N triTab (e0 + i) l) ∧
    (∀ i < rem, ∀ l < K,
      edgeWildR N triTab (e0 + i) l = edgeWildB N triTab (e0 + i) l ∧
      edgeLoadCapR N triTab (e0 + i) l ≤ slot16 denomVec l ∧
      edgeLoadCapB N triTab (e0 + i) l ≤ slot16 denomVec l) := by
  have htab_hi : ∀ rk < 1024,
      recTotR (qtabAt1024 triTab rk) &&& hi16Spec K = 0 ∧
      recTotB (qtabAt1024 triTab rk) &&& hi16Spec K = 0 ∧
      ∀ s, recYR (qtabAt1024 triTab rk) s &&& hi16Spec K = 0 ∧
           recYB (qtabAt1024 triTab rk) s &&& hi16Spec K = 0 :=
    fun rk hrk =>
      let hv := hvalid rk hrk
      ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
  induction rem generalizing e0 totIn with
  | zero =>
      rw [loopEdgesQ_zero] at hok
      injection hok with h; subst h
      exact ⟨htot_hi, fun _ _ => by simp, fun _ hi => by omega⟩
  | succ r ih =>
      rw [loopEdgesQ_succ] at hok
      simp only [forceNat_eq] at hok
      have hsh1 : (actE >>> e0) >>> 1 = actE >>> (e0 + 1) := by
        rw [← Nat.shiftRight_add]
      rw [hsh1] at hok
      have he0_lt : e0 < choose2Fast N := by omega
      have hsum_split : ∀ g : ℕ → ℕ,
          ∑ i ∈ Finset.range (r + 1), g (e0 + i) =
            g e0 + ∑ i ∈ Finset.range r, g (e0 + 1 + i) := by
        intro g
        rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
        congr 1; refine Finset.sum_congr rfl fun i _ => by congr 1; ring
      cases hact0 : Nat.beq ((actE >>> e0) &&& 1) 0 with
      | true =>
          rw [hact0] at hok; dsimp only at hok
          have hbit_f : actE.testBit e0 = false :=
            (beq_shift_and_one_zero_iff actE e0).mp hact0
          have hall_zero : ∀ rk < choose3Fast N,
              (e0 = triE0 rk ∨ e0 = triE1 rk ∨ e0 = triE2 rk) →
              qtabAt1024 triTab rk = .zero := by
            intro rk hrk hor
            by_contra hne
            have hrk1024 : rk < 1024 :=
              lt_of_lt_of_le hrk ((choose3Fast_le_816 hN).trans (by decide))
            obtain ⟨_, ha0, ha1, ha2⟩ := (hvalid rk hrk1024).1 hne
            rcases hor with rfl | rfl | rfl
            · rw [hbit_f] at ha0; cases ha0
            · rw [hbit_f] at ha1; cases ha1
            · rw [hbit_f] at ha2; cases ha2
          have hwR0 : ∀ l, edgeWildR N triTab e0 l = 0 := by
            intro l; unfold edgeWildR
            refine Finset.sum_eq_zero fun rk hrk => ?_
            by_cases hor : e0 = triE0 rk ∨ e0 = triE1 rk ∨ e0 = triE2 rk
            · rw [hall_zero rk (Finset.mem_range.mp hrk) hor]; simp [recYR, slot16_zero]
            · push_neg at hor; simp [hor.1, hor.2.1, hor.2.2]
          have hwB0 : ∀ l, edgeWildB N triTab e0 l = 0 := by
            intro l; unfold edgeWildB
            refine Finset.sum_eq_zero fun rk hrk => ?_
            by_cases hor : e0 = triE0 rk ∨ e0 = triE1 rk ∨ e0 = triE2 rk
            · rw [hall_zero rk (Finset.mem_range.mp hrk) hor]; simp [recYB, slot16_zero]
            · push_neg at hor; simp [hor.1, hor.2.1, hor.2.2]
          have hcR0 : ∀ l, edgeLoadCapR N triTab e0 l = 0 := by
            intro l; unfold edgeLoadCapR
            refine Finset.sum_eq_zero fun rk hrk => ?_
            by_cases hor : e0 = triE0 rk ∨ e0 = triE1 rk ∨ e0 = triE2 rk
            · rw [hall_zero rk (Finset.mem_range.mp hrk) hor]; simp [recTotR, slot16_zero]
            · push_neg at hor; simp [hor.1, hor.2.1, hor.2.2]
          have hcB0 : ∀ l, edgeLoadCapB N triTab e0 l = 0 := by
            intro l; unfold edgeLoadCapB
            refine Finset.sum_eq_zero fun rk hrk => ?_
            by_cases hor : e0 = triE0 rk ∨ e0 = triE1 rk ∨ e0 = triE2 rk
            · rw [hall_zero rk (Finset.mem_range.mp hrk) hor]; simp [recTotB, slot16_zero]
            · push_neg at hor; simp [hor.1, hor.2.1, hor.2.2]
          obtain ⟨h1, h2, h3⟩ := ih (e0 + 1) totIn (by omega) htot_hi hok
          refine ⟨h1, fun l hl => ?_, fun i hi l hl => ?_⟩
          · rw [hsum_split (fun e => edgeWildR N triTab e l), hwR0 l, Nat.zero_add]
            exact h2 l hl
          · cases i with
            | zero =>
                rw [Nat.add_zero, hwR0 l, hwB0 l, hcR0 l, hcB0 l]
                exact ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
            | succ i' =>
                have hsh_i : e0 + (i' + 1) = (e0 + 1) + i' := by ring
                rw [hsh_i]
                exact h3 i' (by omega) l hl
      | false =>
          rw [hact0] at hok; dsimp only at hok
          cases hinc : trieGet edgeIncTrie18 e0 with
          | none => rw [hinc] at hok; cases hok
          | some incPack =>
              rw [hinc] at hok; dsimp only at hok
              rcases hsum_eq : sumEdgeIncQ triTab (N - 2) incPack with ⟨lR, lB, wR, wB, ovf⟩
              rw [hsum_eq] at hok; dsimp only at hok
              cases hchk :
                  (Nat.beq wR wB &&
                   Nat.beq ((lR ||| lB ||| wR ||| ovf ||| (totIn + wR)) &&& hi16Spec K) 0 &&
                   Nat.beq (((hi16Spec K + denomVec) - lR) &&& hi16Spec K) (hi16Spec K) &&
                   Nat.beq (((hi16Spec K + denomVec) - lB) &&& hi16Spec K) (hi16Spec K)) with
              | false => rw [hchk] at hok; cases hok
              | true =>
                  rw [hchk] at hok; dsimp only at hok
                  simp only [Bool.and_eq_true] at hchk
                  have hwR_eq_wB : wR = wB := Nat.eq_of_beq_eq_true hchk.1.1.1
                  obtain ⟨u3, htot'_hi⟩ := or_and_eq_zero (Nat.eq_of_beq_eq_true hchk.1.1.2)
                  obtain ⟨u2, hovf_hi⟩ := or_and_eq_zero u3
                  obtain ⟨u1, hwR_hi⟩ := or_and_eq_zero u2
                  obtain ⟨hlR_hi, hlB_hi⟩ := or_and_eq_zero u1
                  have hgo_eq : sumEdgeIncGo triTab (N - 2) (incPack >>> (12 * 0)) 0 0 0 0 0 =
                      (lR, lB, wR, wB, ovf) := by
                    simpa [sumEdgeIncQ] using hsum_eq
                  have hovf_go :
                      (sumEdgeIncGo triTab (N - 2) (incPack >>> (12 * 0)) 0 0 0 0 0).2.2.2.2 &&&
                        hi16Spec K = 0 := by
                    rw [hgo_eq]; exact hovf_hi
                  have hgo := sumEdgeIncGo_sound htab_hi (N - 2) 0 incPack 0 0 0 0 0
                    (by simp) (by simp) (by simp) (by simp) hovf_go
                  have hlR_le := ceil_sub_sound hK hd_lt hd_hi hlR_hi
                    (Nat.eq_of_beq_eq_true hchk.1.2)
                  have hlB_le := ceil_sub_sound hK hd_lt hd_hi hlB_hi
                    (Nat.eq_of_beq_eq_true hchk.2)
                  have hwR_sl : ∀ l < K, slot16 wR l = edgeWildR N triTab e0 l := by
                    intro l hl
                    obtain ⟨_, _, h3, _⟩ := hgo l hl
                    rw [hgo_eq] at h3; dsimp only at h3
                    rw [slot16_zero, Nat.zero_add] at h3
                    simp only [Nat.zero_add] at h3
                    rw [h3]
                    exact sum_edgeInc_eq_sum_tri hN he0_lt hinc
                      (fun rk sl => slot16 (recYR (qtabAt1024 triTab rk) sl) l)
                  have hwB_sl : ∀ l < K, slot16 wB l = edgeWildB N triTab e0 l := by
                    intro l hl
                    obtain ⟨_, _, _, h4⟩ := hgo l hl
                    rw [hgo_eq] at h4; dsimp only at h4
                    rw [slot16_zero, Nat.zero_add] at h4
                    simp only [Nat.zero_add] at h4
                    rw [h4]
                    exact sum_edgeInc_eq_sum_tri hN he0_lt hinc
                      (fun rk sl => slot16 (recYB (qtabAt1024 triTab rk) sl) l)
                  have hlR_sl : ∀ l < K, slot16 lR l = edgeLoadCapR N triTab e0 l := by
                    intro l hl
                    obtain ⟨h1, _, _, _⟩ := hgo l hl
                    rw [hgo_eq] at h1; dsimp only at h1
                    rw [slot16_zero, Nat.zero_add] at h1
                    simp only [Nat.zero_add] at h1
                    rw [h1, sum_edgeInc_eq_sum_tri hN he0_lt hinc
                      (fun rk _ => slot16 (recTotR (qtabAt1024 triTab rk)) l)]
                    unfold edgeLoadCapR
                    refine Finset.sum_congr rfl fun rk _ => ?_
                    by_cases h0 : e0 = triE0 rk <;> by_cases h1' : e0 = triE1 rk <;>
                      by_cases h2 : e0 = triE2 rk <;> simp [h0, h1', h2, Nat.mul_add]
                  have hlB_sl : ∀ l < K, slot16 lB l = edgeLoadCapB N triTab e0 l := by
                    intro l hl
                    obtain ⟨_, h2_go, _, _⟩ := hgo l hl
                    rw [hgo_eq] at h2_go; dsimp only at h2_go
                    rw [slot16_zero, Nat.zero_add] at h2_go
                    simp only [Nat.zero_add] at h2_go
                    rw [h2_go, sum_edgeInc_eq_sum_tri hN he0_lt hinc
                      (fun rk _ => slot16 (recTotB (qtabAt1024 triTab rk)) l)]
                    unfold edgeLoadCapB
                    refine Finset.sum_congr rfl fun rk _ => ?_
                    by_cases h0 : e0 = triE0 rk <;> by_cases h1' : e0 = triE1 rk <;>
                      by_cases h2 : e0 = triE2 rk <;> simp [h0, h1', h2, Nat.mul_add]
                  obtain ⟨ih1, ih2, ih3⟩ := ih (e0 + 1) (totIn + wR) (by omega) htot'_hi hok
                  refine ⟨ih1, fun l hl => ?_, fun i hi l hl => ?_⟩
                  · rw [ih2 l hl, slot16_add_of_and_hi_zero htot_hi hwR_hi hl, hwR_sl l hl,
                      hsum_split (fun e => edgeWildR N triTab e l)]
                    ring
                  · cases i with
                    | zero =>
                        rw [Nat.add_zero, ← hwR_sl l hl, ← hwB_sl l hl, hwR_eq_wB,
                          ← hlR_sl l hl, ← hlB_sl l hl]
                        exact ⟨rfl, hlR_le l hl, hlB_le l hl⟩
                    | succ i' =>
                        have hsh_i : e0 + (i' + 1) = (e0 + 1) + i' := by ring
                        rw [hsh_i]
                        exact ih3 i' (by omega) l hl

end IncidenceAndEdges

/-! ### 5. Per-Lane Graph LP Instantiation & `verifySingleBatchSimd_sound` -/

section BatchSoundness

private noncomputable def isEdgeRed {N : ℕ} (G : SimpleGraph (Fin N)) (e : ℕ) : Bool :=
  @decide (∃ u v : Fin N, u.1 < v.1 ∧ pairRankOrd u.1 v.1 = e ∧ G.Adj u v) (Classical.dec _)

private lemma isEdgeRed_of_adj {N : ℕ} {G : SimpleGraph (Fin N)} {a b : ℕ}
    (hab : a < b) (hbN : b < N) (hadj : G.Adj ⟨a, lt_trans hab hbN⟩ ⟨b, hbN⟩) :
    isEdgeRed G (pairRankOrd a b) = true := by
  unfold isEdgeRed
  rw [@decide_eq_true_eq _ (Classical.dec _)]
  exact ⟨⟨a, lt_trans hab hbN⟩, ⟨b, hbN⟩, hab, rfl, hadj⟩

private lemma adj_of_isEdgeRed {N : ℕ} {G : SimpleGraph (Fin N)} {a b : ℕ}
    (hab : a < b) (hbN : b < N) (hred : isEdgeRed G (pairRankOrd a b) = true) :
    G.Adj ⟨a, lt_trans hab hbN⟩ ⟨b, hbN⟩ := by
  unfold isEdgeRed at hred
  rw [@decide_eq_true_eq _ (Classical.dec _)] at hred
  rcases hred with ⟨u, v, huv, hrk, hadj⟩
  obtain ⟨ha, hb⟩ := pairRankOrd_inj huv hab hrk
  have hu : u = ⟨a, lt_trans hab hbN⟩ := Fin.ext ha
  have hv : v = ⟨b, hbN⟩ := Fin.ext hb
  rwa [← hu, ← hv]

private lemma compl_adj_of_isEdgeBlue {N : ℕ} {G : SimpleGraph (Fin N)} {a b : ℕ}
    (hab : a < b) (hbN : b < N) (hblue : isEdgeRed G (pairRankOrd a b) = false) :
    Gᶜ.Adj ⟨a, lt_trans hab hbN⟩ ⟨b, hbN⟩ := by
  rw [compl_adj]
  refine ⟨Fin.ne_of_val_ne (by dsimp; omega), fun hadj => ?_⟩
  have hred := isEdgeRed_of_adj hab hbN hadj
  rw [hred] at hblue; cases hblue

private noncomputable def triSetOfRk (N rk : ℕ) : Finset (Fin N) :=
  match trieGet triTrie18 rk with
  | some tPack =>
      let a := tri18A tPack
      let b := tri18B tPack
      let c := tri18C tPack
      if h : a < b ∧ b < c ∧ c < N then
        ordTriSet a b c h.1 h.2.1 h.2.2
      else ∅
  | none => ∅

private lemma loadSlot_sum_range {N M : ℕ} (W : ℕ → Finset (Fin N) → ℕ) (i : ℕ) :
    loadSlot (fun T => ∑ k ∈ Finset.range M, W k T) i =
      ∑ k ∈ Finset.range M, loadSlot (W k) i := by
  induction M with
  | zero => simp [loadSlot_zero]
  | succ m ih =>
      have hfn : (fun T => ∑ k ∈ Finset.range (m + 1), W k T) =
          (fun T => (∑ k ∈ Finset.range m, W k T) + W m T) := by
        funext T; exact Finset.sum_range_succ (fun k => W k T) m
      rw [hfn, loadSlot_add, ih, Finset.sum_range_succ]

/-- **Main SIMD Batch Refutation Theorem (`verifySingleBatchSimd_sound`)**:
If `verifySingleBatchSimd` returns `true` for `(K, accR, accB)`, then for every lane `l < K` and
every `N`-vertex graph `G` respecting `((accR >>> (160 * l)) &&& mask153,
(accB >>> (160 * l)) &&& mask153)`, `fpack G > n * (n + 1) / 4`. -/
theorem verifySingleBatchSimdSpec_sound {n N K accR accB : ℕ} {simdBlocks : List (List ℕ)}
    (hN : N ≤ 18)
    (hok : verifySingleBatchSimdSpec (n * (n + 1)) N (choose2Fast N) (choose3Fast N) K accR accB
      simdBlocks = true) :
    ∀ l < K, ∀ G : SimpleGraph (Fin N),
      RespectsMasks ((accR >>> (160 * l)) &&& mask153) ((accB >>> (160 * l)) &&& mask153) G →
      ¬ (fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4) := by
  unfold verifySingleBatchSimdSpec at hok
  cases hK0 : Nat.beq K 0 with
  | true =>
      have : K = 0 := Nat.eq_of_beq_eq_true hK0
      subst this; intro _ hl; omega
  | false =>
      rw [hK0] at hok; dsimp only at hok
      have hK_pos : 0 < K := Nat.pos_of_ne_zero (natBeq_eq_false_iff.mp hK0)
      cases hK_le_b : Nat.ble K 4096 with
      | false => rw [hK_le_b] at hok; cases hok
      | true =>
          rw [hK_le_b] at hok; dsimp only at hok
          have hK_le : K ≤ 4096 := natBle_eq_true_iff.mp hK_le_b
          cases hp1 : popWord [] simdBlocks with
          | none => rw [hp1] at hok; cases hok
          | some r1 =>
          rcases r1 with ⟨nAct, ws1, blks1⟩; rw [hp1] at hok; dsimp only at hok
          cases hp2 : popWord ws1 blks1 with
          | none => rw [hp2] at hok; cases hok
          | some r2 =>
          rcases r2 with ⟨denomVec, ws0, blks0⟩; rw [hp2] at hok; dsimp only at hok
          simp only [forceNat_eq, ones16Loop_eq, ones16Spec_shiftLeft_15, withBflyMasks_eq,
            withAvail256_eq] at hok
          cases hd_hi_b : Nat.beq (denomVec &&& hi16Spec K) 0 with
          | false => rw [hd_hi_b] at hok; cases hok
          | true =>
              rw [hd_hi_b] at hok; dsimp only at hok
              have hd_hi : denomVec &&& hi16Spec K = 0 := Nat.eq_of_beq_eq_true hd_hi_b
              cases hqtab : buildQTab (choose3Fast N) (ones16Spec K) (hi16Spec K)
                  (ones16Spec K * 32767)
                  (mkAvail256 (makeBflyMasks K) (ones16Spec K) (choose2Fast N) accR)
                  (mkAvail256 (makeBflyMasks K) (ones16Spec K) (choose2Fast N) accB)
                  5 0 1024 nAct 0 0 ws0 blks0 with
              | none => rw [hqtab] at hok; cases hok
              | some rq =>
                  rcases rq with ⟨triTab, nEnd, fTot, actE, wsAfter, blksAfter⟩
                  rw [hqtab] at hok; dsimp only at hok
                  cases hend_b : (Nat.beq nEnd 0 && curIsEmpty wsAfter blksAfter) with
                  | false => rw [hend_b] at hok; cases hok
                  | true =>
                      rw [hend_b] at hok; dsimp only at hok
                      cases hloop : loopEdgesQ (N - 2) (hi16Spec K) (hi16Spec K + denomVec)
                          triTab (choose2Fast N) 0 actE fTot with
                      | none => rw [hloop] at hok; cases hok
                      | some totVec =>
                          rw [hloop] at hok; dsimp only at hok
                          obtain ⟨hd_lt, hobj⟩ := checkObjectivesSimd_sound hok
                          have hqtab' : buildQTab (choose3Fast N) (ones16Spec K) (hi16Spec K)
                              (ones16Spec K * 32767)
                              (mkAvail256 (makeBflyMasks K) (ones16Spec K) (choose2Fast N) accR)
                              (mkAvail256 (makeBflyMasks K) (ones16Spec K) (choose2Fast N) accB)
                              5 (0 * 4 ^ 5) 1024 nAct 0 0 ws0 blks0 =
                              some (triTab, nEnd, fTot, actE, wsAfter, blksAfter) := by
                            simpa only [Nat.zero_mul] using hqtab
                          obtain ⟨hfTot_hi, hfTot_sl, _, hrec_valid_d5⟩ :=
                            buildQTab_sound hN hK_le rfl (by simp) hqtab'
                          have hvalid : ∀ rk < 1024,
                              RecValid N K accR accB actE rk (qtabAt1024 triTab rk) := by
                            intro rk hrk
                            rw [qtabAt1024_eq_depth5]
                            simpa using hrec_valid_d5 rk (show rk < 4 ^ 5 from hrk)
                          have hfTot_tri : ∀ l < K, slot16 fTot l =
                              ∑ rk ∈ Finset.range (choose3Fast N),
                                (recFRed (qtabAt1024 triTab rk) l +
                                 recFBlue (qtabAt1024 triTab rk) l) := by
                            intro l hl
                            have h1 := hfTot_sl l hl
                            rw [slot16_zero, Nat.zero_add] at h1
                            simp only [Nat.zero_mul, Nat.zero_add,
                              ← qtabAt1024_eq_depth5] at h1
                            rw [h1]
                            have hc3_1024 : choose3Fast N ≤ 1024 :=
                              (choose3Fast_le_816 hN).trans (by decide)
                            have hsplit : (4 : ℕ) ^ 5 = choose3Fast N + (1024 - choose3Fast N) := by
                              change 1024 = _; omega
                            rw [hsplit, Finset.sum_range_add]
                            suffices hz : ∑ x ∈ Finset.range (1024 - choose3Fast N),
                                (recFRed (qtabAt1024 triTab (choose3Fast N + x)) l +
                                 recFBlue (qtabAt1024 triTab (choose3Fast N + x)) l) = 0 by
                              rw [hz, Nat.add_zero]
                            refine Finset.sum_eq_zero fun x hx => ?_
                            have hlt1024 : choose3Fast N + x < 1024 := by
                              have := Finset.mem_range.mp hx; omega
                            have hz_rec : qtabAt1024 triTab (choose3Fast N + x) = .zero := by
                              by_contra hne
                              have hltc := ((hvalid _ hlt1024).1 hne).1
                              omega
                            rw [hz_rec]; rfl
                          have hact_sh0 : actE = actE >>> 0 := rfl
                          rw [hact_sh0] at hloop
                          obtain ⟨_, htot_sl, hedges⟩ :=
                            loopEdgesQ_sound hN hK_pos hd_lt hd_hi hvalid
                              (choose2Fast N) 0 fTot totVec (by omega) hfTot_hi hloop
                          intro l hl G hG
                          obtain ⟨hd_pos, _, hgt⟩ := hobj l hl
                          set rM := (accR >>> (160 * l)) &&& mask153
                          set bM := (accB >>> (160 * l)) &&& mask153
                          let wRk : ℕ → ℕ := fun rk =>
                            let tr := qtabAt1024 triTab rk
                            recFRed tr l +
                              (if isEdgeRed G (triE0 rk) then slot16 (recYR tr 0) l else 0) +
                              (if isEdgeRed G (triE1 rk) then slot16 (recYR tr 1) l else 0) +
                              (if isEdgeRed G (triE2 rk) then slot16 (recYR tr 2) l else 0)
                          let wBk : ℕ → ℕ := fun rk =>
                            let tr := qtabAt1024 triTab rk
                            recFBlue tr l +
                              (if !isEdgeRed G (triE0 rk) then slot16 (recYB tr 0) l else 0) +
                              (if !isEdgeRed G (triE1 rk) then slot16 (recYB tr 1) l else 0) +
                              (if !isEdgeRed G (triE2 rk) then slot16 (recYB tr 2) l else 0)
                          let WR : Finset (Fin N) → ℕ := fun T =>
                            ∑ rk ∈ Finset.range (choose3Fast N),
                              if T = triSetOfRk N rk then wRk rk else 0
                          let WB : Finset (Fin N) → ℕ := fun T =>
                            ∑ rk ∈ Finset.range (choose3Fast N),
                              if T = triSetOfRk N rk then wBk rk else 0
                          -- 1. Red & Blue 3-cliques
                          have hclR : ∀ T, WR T ≠ 0 → G.IsNClique 3 T := by
                            intro T hne
                            obtain ⟨rk, hrk_mem, hterm⟩ :=
                              Finset.exists_ne_zero_of_sum_ne_zero hne
                            have hrk : rk < choose3Fast N := Finset.mem_range.mp hrk_mem
                            by_cases hT : T = triSetOfRk N rk
                            · rw [if_pos hT] at hterm
                              subst hT
                              obtain ⟨tPack, ht_get, _, hab, hbc, hcN, _⟩ :=
                                triTrie18_entry_spec hN hrk
                              have h816 : rk < 816 :=
                                lt_of_lt_of_le hrk (choose3Fast_le_816 hN)
                              obtain ⟨tPack2, e24, _, _, _, ht2, he24, _, _, _, _, he0, he1, he2, _⟩ :=
                                triSimd18_entry_spec h816
                              rw [ht_get] at ht2; injection ht2 with htp; subst htp
                              have he0_eq : triE0 rk = pairRankOrd (tri18A tPack) (tri18B tPack) := by
                                unfold triE0; rw [he24]; exact he0
                              have he1_eq : triE1 rk = pairRankOrd (tri18A tPack) (tri18C tPack) := by
                                unfold triE1; rw [he24]; exact he1
                              have he2_eq : triE2 rk = pairRankOrd (tri18B tPack) (tri18C tPack) := by
                                unfold triE2; rw [he24]; exact he2
                              have htri_eq : triSetOfRk N rk =
                                  ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack)
                                    hab hbc hcN := by
                                unfold triSetOfRk; rw [ht_get]; dsimp only
                                rw [dif_pos ⟨hab, hbc, hcN⟩]
                              rw [htri_eq]
                              have hrk1024 : rk < 1024 := by omega
                              have hv := (hvalid rk hrk1024).2.2.2.2.2 l hl
                              set u : Fin N := ⟨tri18A tPack, lt_trans hab (lt_trans hbc hcN)⟩
                              set v : Fin N := ⟨tri18B tPack, lt_trans hbc hcN⟩
                              set z : Fin N := ⟨tri18C tPack, hcN⟩
                              have hadj_of_rM : ∀ {x y : Fin N} (hxy : x.1 < y.1),
                                  rM.testBit (pairRankOrd x.1 y.1) = true → G.Adj x y :=
                                fun hxy htb => hG.1 _ _ hxy htb
                              have h3adj : G.Adj u v ∧ G.Adj u z ∧ G.Adj v z := by
                                dsimp [wRk] at hterm
                                by_cases hf0 : 0 < recFRed (qtabAt1024 triTab rk) l
                                · obtain ⟨m0, m1, m2⟩ := hv.1 hf0
                                  rw [he0_eq] at m0; rw [he1_eq] at m1; rw [he2_eq] at m2
                                  exact ⟨hadj_of_rM hab m0, hadj_of_rM (lt_trans hab hbc) m1,
                                    hadj_of_rM hbc m2⟩
                                · by_cases hy0 : 0 < (if isEdgeRed G (triE0 rk) then
                                      slot16 (recYR (qtabAt1024 triTab rk) 0) l else 0)
                                  · cases hr0 : isEdgeRed G (triE0 rk)
                                    · rw [hr0] at hy0; simp at hy0
                                    · rw [hr0] at hy0; simp at hy0
                                      obtain ⟨m1, m2⟩ := hv.2.2.1 hy0
                                      rw [he0_eq] at hr0; rw [he1_eq] at m1; rw [he2_eq] at m2
                                      exact ⟨adj_of_isEdgeRed hab (lt_trans hbc hcN) hr0,
                                        hadj_of_rM (lt_trans hab hbc) m1, hadj_of_rM hbc m2⟩
                                  · by_cases hy1 : 0 < (if isEdgeRed G (triE1 rk) then
                                        slot16 (recYR (qtabAt1024 triTab rk) 1) l else 0)
                                    · cases hr1 : isEdgeRed G (triE1 rk)
                                      · rw [hr1] at hy1; simp at hy1
                                      · rw [hr1] at hy1; simp at hy1
                                        obtain ⟨m0, m2⟩ := hv.2.2.2.2.1 hy1
                                        rw [he1_eq] at hr1; rw [he0_eq] at m0; rw [he2_eq] at m2
                                        exact ⟨hadj_of_rM hab m0,
                                          adj_of_isEdgeRed (lt_trans hab hbc) hcN hr1,
                                          hadj_of_rM hbc m2⟩
                                    · have hy2 : 0 < (if isEdgeRed G (triE2 rk) then
                                          slot16 (recYR (qtabAt1024 triTab rk) 2) l else 0) := by
                                        omega
                                      cases hr2 : isEdgeRed G (triE2 rk)
                                      · rw [hr2] at hy2; simp at hy2
                                      · rw [hr2] at hy2; simp at hy2
                                        obtain ⟨m0, m1⟩ := hv.2.2.2.2.2.2.1 hy2
                                        rw [he2_eq] at hr2; rw [he0_eq] at m0; rw [he1_eq] at m1
                                        exact ⟨hadj_of_rM hab m0,
                                          hadj_of_rM (lt_trans hab hbc) m1,
                                          adj_of_isEdgeRed hbc hcN hr2⟩
                              rw [isNClique_iff]
                              have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
                              have huz : u ≠ z := Fin.ne_of_val_ne (by dsimp [u, z]; omega)
                              have hvz : v ≠ z := Fin.ne_of_val_ne (by dsimp [v, z]; omega)
                              refine ⟨?_, card_legTriSet huv huz hvz⟩
                              intro x hx y hy hxy
                              simp only [ordTriSet, legTriSet, Finset.mem_coe, Finset.mem_insert,
                                Finset.mem_singleton] at hx hy
                              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                              · exact (hxy rfl).elim
                              · exact h3adj.1
                              · exact h3adj.2.1
                              · exact h3adj.1.symm
                              · exact (hxy rfl).elim
                              · exact h3adj.2.2
                              · exact h3adj.2.1.symm
                              · exact h3adj.2.2.symm
                              · exact (hxy rfl).elim
                            · rw [if_neg hT] at hterm; exact (hterm rfl).elim
                          have hclB : ∀ T, WB T ≠ 0 → Gᶜ.IsNClique 3 T := by
                            intro T hne
                            obtain ⟨rk, hrk_mem, hterm⟩ :=
                              Finset.exists_ne_zero_of_sum_ne_zero hne
                            have hrk : rk < choose3Fast N := Finset.mem_range.mp hrk_mem
                            by_cases hT : T = triSetOfRk N rk
                            · rw [if_pos hT] at hterm
                              subst hT
                              obtain ⟨tPack, ht_get, _, hab, hbc, hcN, _⟩ :=
                                triTrie18_entry_spec hN hrk
                              have h816 : rk < 816 :=
                                lt_of_lt_of_le hrk (choose3Fast_le_816 hN)
                              obtain ⟨tPack2, e24, _, _, _, ht2, he24, _, _, _, _, he0, he1, he2, _⟩ :=
                                triSimd18_entry_spec h816
                              rw [ht_get] at ht2; injection ht2 with htp; subst htp
                              have he0_eq : triE0 rk = pairRankOrd (tri18A tPack) (tri18B tPack) := by
                                unfold triE0; rw [he24]; exact he0
                              have he1_eq : triE1 rk = pairRankOrd (tri18A tPack) (tri18C tPack) := by
                                unfold triE1; rw [he24]; exact he1
                              have he2_eq : triE2 rk = pairRankOrd (tri18B tPack) (tri18C tPack) := by
                                unfold triE2; rw [he24]; exact he2
                              have htri_eq : triSetOfRk N rk =
                                  ordTriSet (tri18A tPack) (tri18B tPack) (tri18C tPack)
                                    hab hbc hcN := by
                                unfold triSetOfRk; rw [ht_get]; dsimp only
                                rw [dif_pos ⟨hab, hbc, hcN⟩]
                              rw [htri_eq]
                              have hrk1024 : rk < 1024 := by omega
                              have hv := (hvalid rk hrk1024).2.2.2.2.2 l hl
                              set u : Fin N := ⟨tri18A tPack, lt_trans hab (lt_trans hbc hcN)⟩
                              set v : Fin N := ⟨tri18B tPack, lt_trans hbc hcN⟩
                              set z : Fin N := ⟨tri18C tPack, hcN⟩
                              have hG_c : RespectsMasks bM rM Gᶜ := respectsMasks_compl_iff.mpr hG
                              have hadj_of_bM : ∀ {x y : Fin N} (hxy : x.1 < y.1),
                                  bM.testBit (pairRankOrd x.1 y.1) = true → Gᶜ.Adj x y :=
                                fun hxy htb => hG_c.1 _ _ hxy htb
                              have h3adj : Gᶜ.Adj u v ∧ Gᶜ.Adj u z ∧ Gᶜ.Adj v z := by
                                dsimp [wBk] at hterm
                                by_cases hf0 : 0 < recFBlue (qtabAt1024 triTab rk) l
                                · obtain ⟨m0, m1, m2⟩ := hv.2.1 hf0
                                  rw [he0_eq] at m0; rw [he1_eq] at m1; rw [he2_eq] at m2
                                  exact ⟨hadj_of_bM hab m0, hadj_of_bM (lt_trans hab hbc) m1,
                                    hadj_of_bM hbc m2⟩
                                · by_cases hy0 : 0 < (if !isEdgeRed G (triE0 rk) then
                                      slot16 (recYB (qtabAt1024 triTab rk) 0) l else 0)
                                  · cases hr0 : isEdgeRed G (triE0 rk)
                                    · rw [hr0] at hy0; simp at hy0
                                      obtain ⟨m1, m2⟩ := hv.2.2.2.1 hy0
                                      rw [he0_eq] at hr0; rw [he1_eq] at m1; rw [he2_eq] at m2
                                      exact ⟨compl_adj_of_isEdgeBlue hab (lt_trans hbc hcN) hr0,
                                        hadj_of_bM (lt_trans hab hbc) m1, hadj_of_bM hbc m2⟩
                                    · rw [hr0] at hy0; simp at hy0
                                  · by_cases hy1 : 0 < (if !isEdgeRed G (triE1 rk) then
                                        slot16 (recYB (qtabAt1024 triTab rk) 1) l else 0)
                                    · cases hr1 : isEdgeRed G (triE1 rk)
                                      · rw [hr1] at hy1; simp at hy1
                                        obtain ⟨m0, m2⟩ := hv.2.2.2.2.2.1 hy1
                                        rw [he1_eq] at hr1; rw [he0_eq] at m0; rw [he2_eq] at m2
                                        exact ⟨hadj_of_bM hab m0,
                                          compl_adj_of_isEdgeBlue (lt_trans hab hbc) hcN hr1,
                                          hadj_of_bM hbc m2⟩
                                      · rw [hr1] at hy1; simp at hy1
                                    · have hy2 : 0 < (if !isEdgeRed G (triE2 rk) then
                                          slot16 (recYB (qtabAt1024 triTab rk) 2) l else 0) := by
                                        omega
                                      cases hr2 : isEdgeRed G (triE2 rk)
                                      · rw [hr2] at hy2; simp at hy2
                                        obtain ⟨m0, m1⟩ := hv.2.2.2.2.2.2.2 hy2
                                        rw [he2_eq] at hr2; rw [he0_eq] at m0; rw [he1_eq] at m1
                                        exact ⟨hadj_of_bM hab m0,
                                          hadj_of_bM (lt_trans hab hbc) m1,
                                          compl_adj_of_isEdgeBlue hbc hcN hr2⟩
                                      · rw [hr2] at hy2; simp at hy2
                              rw [isNClique_iff]
                              have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
                              have huz : u ≠ z := Fin.ne_of_val_ne (by dsimp [u, z]; omega)
                              have hvz : v ≠ z := Fin.ne_of_val_ne (by dsimp [v, z]; omega)
                              refine ⟨?_, card_legTriSet huv huz hvz⟩
                              intro x hx y hy hxy
                              simp only [ordTriSet, legTriSet, Finset.mem_coe, Finset.mem_insert,
                                Finset.mem_singleton] at hx hy
                              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                              · exact (hxy rfl).elim
                              · exact h3adj.1
                              · exact h3adj.2.1
                              · exact h3adj.1.symm
                              · exact (hxy rfl).elim
                              · exact h3adj.2.2
                              · exact h3adj.2.1.symm
                              · exact h3adj.2.2.symm
                              · exact (hxy rfl).elim
                            · rw [if_neg hT] at hterm; exact (hterm rfl).elim
                          -- 2. Total weight identity
                          have hsum_WR : (∑ T, WR T) = ∑ rk ∈ Finset.range (choose3Fast N), wRk rk := by
                            dsimp [WR]
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun rk _ => ?_
                            simp
                          have hsum_WB : (∑ T, WB T) = ∑ rk ∈ Finset.range (choose3Fast N), wBk rk := by
                            dsimp [WB]
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun rk _ => ?_
                            simp
                          have htot_eq : slot16 totVec l = (∑ T, WR T) + (∑ T, WB T) := by
                            rw [htot_sl l hl, hfTot_tri l hl, hsum_WR, hsum_WB,
                              ← Finset.sum_add_distrib]
                            simp only [Nat.zero_add]
                            have hwild_sum :
                                ∑ e ∈ Finset.range (choose2Fast N), edgeWildR N triTab e l =
                                ∑ rk ∈ Finset.range (choose3Fast N),
                                  (((if isEdgeRed G (triE0 rk) then
                                      slot16 (recYR (qtabAt1024 triTab rk) 0) l else 0) +
                                    (if !isEdgeRed G (triE0 rk) then
                                      slot16 (recYB (qtabAt1024 triTab rk) 0) l else 0)) +
                                   ((if isEdgeRed G (triE1 rk) then
                                      slot16 (recYR (qtabAt1024 triTab rk) 1) l else 0) +
                                    (if !isEdgeRed G (triE1 rk) then
                                      slot16 (recYB (qtabAt1024 triTab rk) 1) l else 0)) +
                                   ((if isEdgeRed G (triE2 rk) then
                                      slot16 (recYR (qtabAt1024 triTab rk) 2) l else 0) +
                                    (if !isEdgeRed G (triE2 rk) then
                                      slot16 (recYB (qtabAt1024 triTab rk) 2) l else 0))) := by
                              have hsplit_e :
                                  ∑ e ∈ Finset.range (choose2Fast N), edgeWildR N triTab e l =
                                  ∑ e ∈ Finset.range (choose2Fast N),
                                    if isEdgeRed G e then edgeWildR N triTab e l
                                    else edgeWildB N triTab e l := by
                                refine Finset.sum_congr rfl fun e he => ?_
                                have hwb := (hedges e (Finset.mem_range.mp he) l hl).1
                                rw [Nat.zero_add] at hwb
                                cases isEdgeRed G e <;> simp [hwb]
                              rw [hsplit_e]
                              have hexp_e : ∀ e,
                                  (if isEdgeRed G e then edgeWildR N triTab e l
                                   else edgeWildB N triTab e l) =
                                  ∑ rk ∈ Finset.range (choose3Fast N),
                                    ((if e = triE0 rk then
                                        (if isEdgeRed G e then
                                          slot16 (recYR (qtabAt1024 triTab rk) 0) l
                                         else slot16 (recYB (qtabAt1024 triTab rk) 0) l)
                                      else 0) +
                                     (if e = triE1 rk then
                                        (if isEdgeRed G e then
                                          slot16 (recYR (qtabAt1024 triTab rk) 1) l
                                         else slot16 (recYB (qtabAt1024 triTab rk) 1) l)
                                      else 0) +
                                     (if e = triE2 rk then
                                        (if isEdgeRed G e then
                                          slot16 (recYR (qtabAt1024 triTab rk) 2) l
                                         else slot16 (recYB (qtabAt1024 triTab rk) 2) l)
                                      else 0)) := by
                                intro e
                                cases isEdgeRed G e <;> simp [edgeWildR, edgeWildB]
                              simp_rw [hexp_e]
                              rw [Finset.sum_comm]
                              refine Finset.sum_congr rfl fun rk hrk => ?_
                              obtain ⟨he0_c, he1_c, he2_c⟩ :=
                                triEdges_lt_choose2Fast hN (Finset.mem_range.mp hrk)
                              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
                              have hs0 : ∑ x ∈ Finset.range (choose2Fast N),
                                  (if x = triE0 rk then
                                    (if isEdgeRed G x then
                                      slot16 (recYR (qtabAt1024 triTab rk) 0) l
                                     else slot16 (recYB (qtabAt1024 triTab rk) 0) l)
                                   else 0) =
                                  (if isEdgeRed G (triE0 rk) then
                                    slot16 (recYR (qtabAt1024 triTab rk) 0) l else 0) +
                                  (if !isEdgeRed G (triE0 rk) then
                                    slot16 (recYB (qtabAt1024 triTab rk) 0) l else 0) := by
                                rw [Finset.sum_ite_eq' (Finset.range (choose2Fast N)) (triE0 rk),
                                  if_pos (Finset.mem_range.mpr he0_c)]
                                cases isEdgeRed G (triE0 rk) <;> simp
                              have hs1 : ∑ x ∈ Finset.range (choose2Fast N),
                                  (if x = triE1 rk then
                                    (if isEdgeRed G x then
                                      slot16 (recYR (qtabAt1024 triTab rk) 1) l
                                     else slot16 (recYB (qtabAt1024 triTab rk) 1) l)
                                   else 0) =
                                  (if isEdgeRed G (triE1 rk) then
                                    slot16 (recYR (qtabAt1024 triTab rk) 1) l else 0) +
                                  (if !isEdgeRed G (triE1 rk) then
                                    slot16 (recYB (qtabAt1024 triTab rk) 1) l else 0) := by
                                rw [Finset.sum_ite_eq' (Finset.range (choose2Fast N)) (triE1 rk),
                                  if_pos (Finset.mem_range.mpr he1_c)]
                                cases isEdgeRed G (triE1 rk) <;> simp
                              have hs2 : ∑ x ∈ Finset.range (choose2Fast N),
                                  (if x = triE2 rk then
                                    (if isEdgeRed G x then
                                      slot16 (recYR (qtabAt1024 triTab rk) 2) l
                                     else slot16 (recYB (qtabAt1024 triTab rk) 2) l)
                                   else 0) =
                                  (if isEdgeRed G (triE2 rk) then
                                    slot16 (recYR (qtabAt1024 triTab rk) 2) l else 0) +
                                  (if !isEdgeRed G (triE2 rk) then
                                    slot16 (recYB (qtabAt1024 triTab rk) 2) l else 0) := by
                                rw [Finset.sum_ite_eq' (Finset.range (choose2Fast N)) (triE2 rk),
                                  if_pos (Finset.mem_range.mpr he2_c)]
                                cases isEdgeRed G (triE2 rk) <;> simp
                              rw [hs0, hs1, hs2]
                            rw [hwild_sum, ← Finset.sum_add_distrib]
                            refine Finset.sum_congr rfl fun rk _ => ?_
                            dsimp [wRk, wBk]
                            ring
                          -- 3. Edge load upper bounds
                          have hload_single : ∀ (rk : ℕ), rk < choose3Fast N → ∀ (w e : ℕ),
                              loadSlot (fun T => if T = triSetOfRk N rk then w else 0) e =
                                w * ((if e = triE0 rk then 1 else 0) +
                                     (if e = triE1 rk then 1 else 0) +
                                     (if e = triE2 rk then 1 else 0)) := by
                            intro rk hrk w e
                            obtain ⟨tPack, ht_get, _, hab, hbc, hcN, _⟩ :=
                              triTrie18_entry_spec hN hrk
                            have h816 : rk < 816 :=
                              lt_of_lt_of_le hrk (choose3Fast_le_816 hN)
                            obtain ⟨tPack2, e24, _, _, _, ht2, he24, _, _, _, _, he0, he1, he2, _⟩ :=
                              triSimd18_entry_spec h816
                            rw [ht_get] at ht2; injection ht2 with htp; subst htp
                            have htri_eq : triSetOfRk N rk =
                                legTriSet ⟨tri18A tPack, lt_trans hab (lt_trans hbc hcN)⟩
                                  ⟨tri18B tPack, lt_trans hbc hcN⟩ ⟨tri18C tPack, hcN⟩ := by
                              unfold triSetOfRk; rw [ht_get]; dsimp only
                              rw [dif_pos ⟨hab, hbc, hcN⟩]; rfl
                            rw [htri_eq, loadSlot_single_legTriSet
                              (Fin.ne_of_val_ne (by dsimp; omega))
                              (Fin.ne_of_val_ne (by dsimp; omega))
                              (Fin.ne_of_val_ne (by dsimp; omega))]
                            dsimp only
                            rw [pairRank_eq_ord hab, pairRank_eq_ord (lt_trans hab hbc),
                              pairRank_eq_ord hbc]
                            have he0_eq : triE0 rk = pairRankOrd (tri18A tPack) (tri18B tPack) := by
                              unfold triE0; rw [he24]; exact he0
                            have he1_eq : triE1 rk = pairRankOrd (tri18A tPack) (tri18C tPack) := by
                              unfold triE1; rw [he24]; exact he1
                            have he2_eq : triE2 rk = pairRankOrd (tri18B tPack) (tri18C tPack) := by
                              unfold triE2; rw [he24]; exact he2
                            rw [he0_eq, he1_eq, he2_eq]
                          have hloadR : ∀ e < choose2Fast N, loadSlot WR e ≤ slot16 denomVec l := by
                            intro e he
                            dsimp [WR]
                            rw [loadSlot_sum_range]
                            have hle_cap :
                                ∑ rk ∈ Finset.range (choose3Fast N),
                                  loadSlot (fun T => if T = triSetOfRk N rk then wRk rk else 0) e ≤
                                edgeLoadCapR N triTab e l := by
                              unfold edgeLoadCapR
                              refine Finset.sum_le_sum fun rk hrk => ?_
                              have hrk_lt := Finset.mem_range.mp hrk
                              rw [hload_single rk hrk_lt]
                              refine Nat.mul_le_mul_right _ ?_
                              have hrk1024 : rk < 1024 :=
                                lt_of_lt_of_le hrk_lt ((choose3Fast_le_816 hN).trans (by decide))
                              rw [((hvalid rk hrk1024).2.2.2.2.1 l hl).1]
                              dsimp [wRk]
                              cases isEdgeRed G (triE0 rk) <;>
                                cases isEdgeRed G (triE1 rk) <;>
                                cases isEdgeRed G (triE2 rk) <;> dsimp <;> omega
                            have hcap_le := (hedges e he l hl).2.1
                            rw [Nat.zero_add] at hcap_le
                            exact hle_cap.trans hcap_le
                          have hloadB : ∀ e < choose2Fast N, loadSlot WB e ≤ slot16 denomVec l := by
                            intro e he
                            dsimp [WB]
                            rw [loadSlot_sum_range]
                            have hle_cap :
                                ∑ rk ∈ Finset.range (choose3Fast N),
                                  loadSlot (fun T => if T = triSetOfRk N rk then wBk rk else 0) e ≤
                                edgeLoadCapB N triTab e l := by
                              unfold edgeLoadCapB
                              refine Finset.sum_le_sum fun rk hrk => ?_
                              have hrk_lt := Finset.mem_range.mp hrk
                              rw [hload_single rk hrk_lt]
                              refine Nat.mul_le_mul_right _ ?_
                              have hrk1024 : rk < 1024 :=
                                lt_of_lt_of_le hrk_lt ((choose3Fast_le_816 hN).trans (by decide))
                              rw [((hvalid rk hrk1024).2.2.2.2.1 l hl).2]
                              dsimp [wBk]
                              cases isEdgeRed G (triE0 rk) <;>
                                cases isEdgeRed G (triE1 rk) <;>
                                cases isEdgeRed G (triE2 rk) <;> dsimp <;> omega
                            have hcap_le := (hedges e he l hl).2.2
                            rw [Nat.zero_add] at hcap_le
                            exact hle_cap.trans hcap_le
                          exact not_le_of_gt
                            (fpack_gt_of_integer_packing hd_pos WR WB hclR hclB htot_eq
                              hloadR hloadB hgt)

end BatchSoundness

end Erdos76
