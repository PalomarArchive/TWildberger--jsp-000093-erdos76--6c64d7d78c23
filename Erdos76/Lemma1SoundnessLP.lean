module

public import Erdos76.NFour3c_Main
public import Erdos76.Lemma1RangeProps

/-!
# Soundness of `Lemma1Checker` Part I: Packed Graphs & Integer LP Certificates

Proves (`0` `sorry`s, `0` `native_decide`, standard axioms only):
1. Bitwise & fixed-width base-$2^B$ slot algebra (`packSlots`, `checkPackedEdgeLoads_sound`).
2. Co-lexicographic pair and triangle rank bijections (`choose2Fast_eq_choose`,
   `choose3Fast_eq_choose`, `pairRankOrd_inj`, `sym2Rank`, `triTrie13` rank injectivity).
3. Canonical packed-graph semantics (`packedToSimpleGraph n gPack` and `checkPackedGraphWF_sound`:
   `numMissingEdges`, `codeg`, and `gMaxDeg`).
4. Soundness of `verifyOneLPCertWord` and `LPRangeVerified` (`lpRangeVerified_sound`), constructing
   an explicit rational fractional triangle packing `w : Finset (Fin n) → ℝ≥0` satisfying
   `IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w`.
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker
open scoped NNReal BigOperators

namespace Erdos76

section BitwiseAndPackSlots

lemma natBle_eq_true_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by
  rw [← Nat.ble_eq]

lemma natBle_eq_false_iff {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [true_iff]
    have hnot : ¬ (a ≤ b) := by rw [← Nat.ble_eq]; simp [h]
    omega
  · simp only [Bool.true_eq_false, false_iff]
    have hle : a ≤ b := by rw [← Nat.ble_eq]; exact h
    omega

lemma natBeq_eq_true_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  iff_of_eq Nat.beq_eq

lemma natBeq_eq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]
    intro heq
    subst heq
    rw [Nat.beq_refl] at h
    cases h
  · simp only [Bool.true_eq_false, false_iff, not_not]
    exact Nat.eq_of_beq_eq_true h

lemma natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : Nat.ble a b
  · have hgt : b < a := natBle_eq_false_iff.mp h
    dsimp; omega
  · have hle : a ≤ b := natBle_eq_true_iff.mp h
    dsimp; omega

lemma shift_and_one_lt_two (x i : ℕ) : (x >>> i) &&& 1 < 2 := by
  have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  omega

lemma beq_shift_and_one_one_iff (x i : ℕ) :
    Nat.beq ((x >>> i) &&& 1) 1 = true ↔ x.testBit i = true := by
  have hlt := shift_and_one_lt_two x i
  have htb : ((x >>> i) &&& 1).testBit 0 = x.testBit i := by
    rw [Nat.testBit_and, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight, Nat.add_zero]
  rcases (show (x >>> i) &&& 1 = 0 ∨ (x >>> i) &&& 1 = 1 by omega) with h0 | h1
  · rw [h0] at htb ⊢
    simp [← htb]
  · rw [h1] at htb ⊢
    simp [← htb]

lemma beq_shift_and_one_zero_iff (x i : ℕ) :
    Nat.beq ((x >>> i) &&& 1) 0 = true ↔ x.testBit i = false := by
  have hlt := shift_and_one_lt_two x i
  have htb : ((x >>> i) &&& 1).testBit 0 = x.testBit i := by
    rw [Nat.testBit_and, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight, Nat.add_zero]
  rcases (show (x >>> i) &&& 1 = 0 ∨ (x >>> i) &&& 1 = 1 by omega) with h0 | h1
  · rw [h0] at htb ⊢
    simp [← htb]
  · rw [h1] at htb ⊢
    simp [← htb]

lemma testBit_one_shiftLeft (j i : ℕ) : (1 <<< j).testBit i = decide (j = i) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

/-- Fixed-width base-$2^B$ packed slot integer $\sum_{i < M} f(i) \cdot 2^{B i}$. -/
def packSlots (B M : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, f i * 2 ^ (B * i)

@[simp]
lemma packSlots_zero (B : ℕ) (f : ℕ → ℕ) : packSlots B 0 f = 0 := by
  simp [packSlots]

@[simp]
lemma packSlots_zero_fn (B M : ℕ) : packSlots B M (fun _ ↦ 0) = 0 := by
  simp [packSlots]

lemma packSlots_congr {B M : ℕ} {f g : ℕ → ℕ} (h : ∀ i < M, f i = g i) :
    packSlots B M f = packSlots B M g := by
  unfold packSlots
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma packSlots_succ (B M : ℕ) (f : ℕ → ℕ) :
    packSlots B (M + 1) f = f 0 + 2 ^ B * packSlots B M (fun i ↦ f (i + 1)) := by
  unfold packSlots
  rw [Finset.sum_range_succ', Nat.mul_zero, pow_zero, Nat.mul_one, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : B * (i + 1) = B + B * i := by ring
  rw [hexp, pow_add]
  ring

lemma packSlots_add (B M : ℕ) (f g : ℕ → ℕ) :
    packSlots B M (fun i ↦ f i + g i) = packSlots B M f + packSlots B M g := by
  unfold packSlots
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma packSlots_const_mul (B M c : ℕ) (f : ℕ → ℕ) :
    c * packSlots B M f = packSlots B M (fun i ↦ c * f i) := by
  unfold packSlots
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma packSlots_single {B M j : ℕ} (hj : j < M) :
    packSlots B M (fun i ↦ if i = j then 1 else 0) = 1 <<< (B * j) := by
  unfold packSlots
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmem : j ∈ Finset.range M := Finset.mem_range.mpr hj
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [hne]
  · intro hnot
    exact (hnot hmem).elim

lemma packSlots_lt {B M : ℕ} {f : ℕ → ℕ} (hf : ∀ i < M, f i < 2 ^ B) :
    packSlots B M f < 2 ^ (B * M) := by
  induction M generalizing f with
  | zero =>
    simp
  | succ m ih =>
    rw [packSlots_succ]
    have hf0 : f 0 < 2 ^ B := hf 0 (Nat.zero_lt_succ m)
    have htail : packSlots B m (fun i ↦ f (i + 1)) < 2 ^ (B * m) :=
      ih (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi))
    have hexp : 2 ^ (B * (m + 1)) = 2 ^ B * 2 ^ (B * m) := by
      rw [← pow_add]; congr 1; ring
    rw [hexp]
    nlinarith

lemma packSlots_mod_first {B m : ℕ} {f : ℕ → ℕ} (hf0 : f 0 < 2 ^ B) :
    packSlots B (m + 1) f % 2 ^ B = f 0 := by
  rw [packSlots_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]

lemma packSlots_shift_first {B m : ℕ} {f : ℕ → ℕ} (hf0 : f 0 < 2 ^ B) :
    (packSlots B (m + 1) f) >>> B = packSlots B m (fun i ↦ f (i + 1)) := by
  rw [Nat.shiftRight_eq_div_pow, packSlots_succ,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hf0, Nat.zero_add]

lemma packSlots_extract {B M : ℕ} {f : ℕ → ℕ} (hf : ∀ i < M, f i < 2 ^ B)
    {i : ℕ} (hi : i < M) :
    ((packSlots B M f) >>> (B * i)) &&& (2 ^ B - 1) = f i := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  induction M generalizing f i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      exact packSlots_mod_first (hf 0 (Nat.zero_lt_succ m))
    | succ j =>
      have hexp : B * (j + 1) = B + B * j := by ring
      rw [hexp, Nat.shiftRight_add, packSlots_shift_first (hf 0 (Nat.zero_lt_succ m))]
      exact ih (fun k hk ↦ hf (k + 1) (Nat.succ_lt_succ hk)) (Nat.lt_of_succ_lt_succ hi)

theorem checkPackedEdgeLoads_sound {M denom : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < M, f i < 65536)
    (hok : checkPackedEdgeLoads M denom (packSlots 16 M f) = true) :
    ∀ i < M, f i ≤ denom := by
  have h16 : (65536 : ℕ) = 2 ^ 16 := rfl
  have h15 : (65535 : ℕ) = 2 ^ 16 - 1 := rfl
  induction M generalizing f with
  | zero =>
    intro i hi; omega
  | succ m ih =>
    unfold checkPackedEdgeLoads at hok
    have hf0 : f 0 < 2 ^ 16 := by rw [← h16]; exact hf 0 (Nat.zero_lt_succ m)
    have hlow : (packSlots 16 (m + 1) f) &&& 65535 = f 0 := by
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      exact packSlots_mod_first hf0
    rw [hlow] at hok
    cases hble : Nat.ble (f 0) denom with
    | false => rw [hble] at hok; cases hok
    | true =>
      rw [hble] at hok
      dsimp only at hok
      rw [forceNat_eq, packSlots_shift_first hf0] at hok
      have htail := ih (fun k hk ↦ hf (k + 1) (Nat.succ_lt_succ hk)) hok
      intro i hi
      cases i with
      | zero => exact natBle_eq_true_iff.mp hble
      | succ j => exact htail j (Nat.lt_of_succ_lt_succ hi)

def ones16Spec13 : ℕ → ℕ
  | 0 => 0
  | m + 1 => ones16Spec13 m + (1 <<< (16 * m))

def hi16Spec13 : ℕ → ℕ
  | 0 => 0
  | m + 1 => hi16Spec13 m + (1 <<< (16 * m + 15))

noncomputable def checkOneSwar13Entry (m : ℕ) : Bool :=
  match ones16Trie13.get? m, hi16Trie13.get? m with
  | some o, some h => Nat.beq o (ones16Spec13 m) && Nat.beq h (hi16Spec13 m)
  | _, _ => false

noncomputable def checkSwar13Tries : ℕ → Bool
  | 0 => checkOneSwar13Entry 0
  | m + 1 => checkOneSwar13Entry (m + 1) && checkSwar13Tries m

kernel_bool_true swar13Tries_spec_true : checkSwar13Tries 78

lemma swar13Tries_entry_spec {m : ℕ} (hm : m ≤ 78) :
    ones16Trie13.get? m = some (ones16Spec13 m) ∧
    hi16Trie13.get? m = some (hi16Spec13 m) := by
  have haux : ∀ b, checkSwar13Tries b = true → m ≤ b → checkOneSwar13Entry m = true := by
    intro b hok hle
    induction b with
    | zero =>
        have : m = 0 := by omega
        subst this; exact hok
    | succ b' ih =>
        unfold checkSwar13Tries at hok
        rw [Bool.and_eq_true] at hok
        by_cases heq : m = b' + 1
        · subst heq; exact hok.1
        · exact ih hok.2 (by omega)
  have h1 := haux 78 swar13Tries_spec_true hm
  unfold checkOneSwar13Entry at h1
  cases ho : ones16Trie13.get? m with
  | none => rw [ho] at h1; cases h1
  | some o =>
    cases hh : hi16Trie13.get? m with
    | none => rw [ho, hh] at h1; cases h1
    | some h =>
      rw [ho, hh] at h1
      dsimp only at h1
      rw [Bool.and_eq_true] at h1
      exact ⟨congrArg some (Nat.eq_of_beq_eq_true h1.1),
        congrArg some (Nat.eq_of_beq_eq_true h1.2)⟩

private lemma packSlots_sub13 {B M : ℕ} {f g : ℕ → ℕ} (hfg : ∀ i < M, g i ≤ f i) :
    packSlots B M (fun i ↦ f i - g i) = packSlots B M f - packSlots B M g := by
  have hadd : packSlots B M (fun i ↦ f i - g i) + packSlots B M g = packSlots B M f := by
    rw [← packSlots_add]
    exact packSlots_congr fun i hi ↦ Nat.sub_add_cancel (hfg i hi)
  omega

private lemma ones16Spec13_eq_packSlots (M : ℕ) :
    ones16Spec13 M = packSlots 16 M (fun _ ↦ 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
      rw [ones16Spec13, ih]
      unfold packSlots
      rw [Finset.sum_range_succ, Nat.shiftLeft_eq]

private lemma hi16Spec13_eq_packSlots (M : ℕ) :
    hi16Spec13 M = packSlots 16 M (fun _ ↦ 32768) := by
  induction M with
  | zero => rfl
  | succ m ih =>
      rw [hi16Spec13, ih]
      unfold packSlots
      rw [Finset.sum_range_succ, Nat.shiftLeft_eq, Nat.one_mul, pow_add]
      have h15 : (2 : ℕ) ^ 15 = 32768 := by decide
      rw [h15, mul_comm (2 ^ (16 * m)) 32768]

private lemma two_pow_le_of_testBit_true13 {x k : ℕ} (h : x.testBit k = true) : 2 ^ k ≤ x := by
  by_contra hlt
  have hdiv : x >>> k = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  have h0 : x.testBit (k + 0) = false := by
    rw [← Nat.testBit_shiftRight, hdiv]
    rfl
  rw [Nat.add_zero, h] at h0
  cases h0

private lemma testBit_15_of_shift_and_65535_13 (x i : ℕ) :
    (((x >>> (16 * i)) &&& (2 ^ 16 - 1)).testBit 15) = x.testBit (16 * i + 15) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  have h15 : decide (15 < 16) = true := by decide
  rw [h15, Bool.true_and, Nat.testBit_shiftRight]

theorem checkLoads13SWAR_sound {M denom : ℕ} {f : ℕ → ℕ}
    (hM : M ≤ 78)
    (hf : ∀ i < M, f i < 32768)
    (hok : checkLoads13SWAR M denom (packSlots 16 M f) = true) :
    ∀ i < M, f i ≤ denom := by
  unfold checkLoads13SWAR at hok
  obtain ⟨ho, hh⟩ := swar13Tries_entry_spec hM
  rw [ho, hh] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨_, _⟩, hdom⟩
  cases hble : Nat.ble 32768 denom with
  | true =>
      have h32 : 32768 ≤ denom := natBle_eq_true_iff.mp hble
      intro i hi
      have hfi := hf i hi
      omega
  | false =>
      rw [hble, Bool.false_or] at hdom
      have hden_lt : denom < 32768 := natBle_eq_false_iff.mp hble
      have hsub_and :
          (((hi16Spec13 M + denom * ones16Spec13 M) - packSlots 16 M f) &&& hi16Spec13 M) =
            hi16Spec13 M :=
        Nat.eq_of_beq_eq_true hdom
      let g : ℕ → ℕ := fun i ↦ 32768 + denom - f i
      have hg_lt : ∀ k < M, g k < 2 ^ 16 := by
        intro k _
        dsimp [g]
        omega
      have hsum_eq :
          (hi16Spec13 M + denom * ones16Spec13 M) - packSlots 16 M f = packSlots 16 M g := by
        rw [hi16Spec13_eq_packSlots, ones16Spec13_eq_packSlots, packSlots_const_mul]
        have h1 : packSlots 16 M (fun _ ↦ 32768) + packSlots 16 M (fun _ ↦ denom * 1) =
            packSlots 16 M (fun _ ↦ 32768 + denom) := by
          rw [← packSlots_add]
          simp
        rw [h1]
        have hle : ∀ k < M, f k ≤ 32768 + denom := fun k hk ↦ by have := hf k hk; omega
        exact (packSlots_sub13 (f := fun _ ↦ 32768 + denom) (g := f) hle).symm
      rw [hsum_eq] at hsub_and
      intro i hi
      have hhi_bit : (hi16Spec13 M).testBit (16 * i + 15) = true := by
        rw [hi16Spec13_eq_packSlots, ← testBit_15_of_shift_and_65535_13,
          packSlots_extract (fun _ _ ↦ by decide) hi]
        decide
      have hg_pack_bit : (packSlots 16 M g).testBit (16 * i + 15) = true := by
        have htb := congrArg (fun x ↦ x.testBit (16 * i + 15)) hsub_and
        rw [Nat.testBit_and, hhi_bit, Bool.and_true] at htb
        exact htb
      have hgi_bit : (g i).testBit 15 = true := by
        have hex := packSlots_extract hg_lt hi
        rw [← hex, testBit_15_of_shift_and_65535_13]
        exact hg_pack_bit
      have h32_le : 2 ^ 15 ≤ g i := two_pow_le_of_testBit_true13 hgi_bit
      have hfi := hf i hi
      dsimp [g] at h32_le
      omega

end BitwiseAndPackSlots

/-! ### 2. Co-Lexicographic Pair & Triangle Bijections and `NatTrie` Support Bounds -/

section PairAndTriBijections

lemma choose2Fast_eq_choose (n : ℕ) : choose2Fast n = n.choose 2 := by
  unfold choose2Fast
  rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.choose_two_right]

lemma choose2Fast_succ (n : ℕ) : choose2Fast (n + 1) = choose2Fast n + n := by
  rw [choose2Fast_eq_choose, choose2Fast_eq_choose, Nat.choose_succ_succ, Nat.choose_one_right,
    add_comm]

lemma choose2Fast_mono {a b : ℕ} (h : a ≤ b) : choose2Fast a ≤ choose2Fast b := by
  rw [choose2Fast_eq_choose, choose2Fast_eq_choose]
  exact Nat.choose_le_choose 2 h

lemma choose3Fast_eq_choose (n : ℕ) : choose3Fast n = n.choose 3 := by
  induction n with
  | zero => rfl
  | succ c ih =>
    unfold choose3Fast
    rw [ih, choose2Fast_eq_choose, Nat.choose_succ_succ, add_comm]

lemma pairRankOrd_eq (lo hi : ℕ) : pairRankOrd lo hi = choose2Fast hi + lo := rfl

lemma pairRankOrd_lt {lo hi n : ℕ} (h1 : lo < hi) (h2 : hi < n) :
    pairRankOrd lo hi < choose2Fast n := by
  have hle : choose2Fast (hi + 1) ≤ choose2Fast n := choose2Fast_mono h2
  rw [choose2Fast_succ] at hle
  rw [pairRankOrd_eq]
  omega

lemma pairRankOrd_inj {u₁ v₁ u₂ v₂ : ℕ} (h1 : u₁ < v₁) (h2 : u₂ < v₂)
    (heq : pairRankOrd u₁ v₁ = pairRankOrd u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hv : v₁ = v₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := pairRankOrd_lt h1 hlt
      rw [heq, pairRankOrd_eq] at hlt1
      omega
    · have hlt2 := pairRankOrd_lt h2 hgt
      rw [← heq, pairRankOrd_eq] at hlt2
      omega
  subst hv
  rw [pairRankOrd_eq, pairRankOrd_eq] at heq
  exact ⟨by omega, rfl⟩

lemma pairRank_comm (u v : ℕ) : pairRank u v = pairRank v u := by
  unfold pairRank
  by_cases huv : u = v
  · subst huv; rfl
  · rcases lt_or_gt_of_ne huv with hlt | hgt
    · have h1 : natBlt u v = true := natBlt_eq_true_iff.mpr hlt
      have h2 : natBlt v u = false := by
        cases hb : natBlt v u
        · rfl
        · have := natBlt_eq_true_iff.mp hb; omega
      rw [h1, h2]
    · have h1 : natBlt v u = true := natBlt_eq_true_iff.mpr hgt
      have h2 : natBlt u v = false := by
        cases hb : natBlt u v
        · rfl
        · have := natBlt_eq_true_iff.mp hb; omega
      rw [h1, h2]

lemma pairRank_eq_ord {u v : ℕ} (h : u < v) : pairRank u v = pairRankOrd u v := by
  unfold pairRank
  rw [natBlt_eq_true_iff.mpr h]

lemma pairRank_lt {u v n : ℕ} (hne : u ≠ v) (hu : u < n) (hv : v < n) :
    pairRank u v < choose2Fast n := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [pairRank_eq_ord hlt]; exact pairRankOrd_lt hlt hv
  · rw [pairRank_comm, pairRank_eq_ord hgt]; exact pairRankOrd_lt hgt hu

/-- Co-lexicographic rank lifted to unordered pairs `Sym2 (Fin n)`. -/
def sym2Rank {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j ↦ pairRank i.1 j.1, fun i j ↦ pairRank_comm i.1 j.1⟩

@[simp]
lemma sym2Rank_mk {n : ℕ} (i j : Fin n) : sym2Rank s(i, j) = pairRank i.1 j.1 := rfl

lemma sym2Rank_lt {n : ℕ} {e : Sym2 (Fin n)} (he : e ∈ offDiagSym2 (Fin n)) :
    sym2Rank e < choose2Fast n := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [mem_offDiagSym2_iff, Sym2.mk_isDiag_iff] at he
    exact pairRank_lt (Fin.val_ne_of_ne he) i.2 j.2

lemma sym2Rank_injOn_offDiag (n : ℕ) :
    Set.InjOn (sym2Rank (n := n)) (offDiagSym2 (Fin n)) := by
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with
  | _ i₁ j₁ =>
    induction e₂ using Sym2.ind with
    | _ i₂ j₂ =>
      rw [Finset.mem_coe, mem_offDiagSym2_iff, Sym2.mk_isDiag_iff] at he₁ he₂
      dsimp [sym2Rank] at heq
      have hne1 : i₁.1 ≠ j₁.1 := Fin.val_ne_of_ne he₁
      have hne2 : i₂.1 ≠ j₂.1 := Fin.val_ne_of_ne he₂
      rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
      · rw [pairRank_eq_ord h1, pairRank_eq_ord h2] at heq
        obtain ⟨ha, hb⟩ := pairRankOrd_inj h1 h2 heq
        rw [Fin.ext ha, Fin.ext hb]
      · rw [pairRank_eq_ord h1, pairRank_comm i₂.1 j₂.1, pairRank_eq_ord h2] at heq
        obtain ⟨ha, hb⟩ := pairRankOrd_inj h1 h2 heq
        rw [Fin.ext ha, Fin.ext hb, Sym2.eq_swap]
      · rw [pairRank_comm i₁.1 j₁.1, pairRank_eq_ord h1, pairRank_eq_ord h2] at heq
        obtain ⟨ha, hb⟩ := pairRankOrd_inj h1 h2 heq
        rw [Fin.ext ha, Fin.ext hb, Sym2.eq_swap]
      · rw [pairRank_comm i₁.1 j₁.1, pairRank_eq_ord h1, pairRank_comm i₂.1 j₂.1,
          pairRank_eq_ord h2] at heq
        obtain ⟨ha, hb⟩ := pairRankOrd_inj h1 h2 heq
        rw [Fin.ext ha, Fin.ext hb]

/-- Pure-`Bool` validator verifying every entry in a static `NatTrie` has index `< bound`. -/
def checkTrieSupportLt : NatTrie → Nat → Nat → Nat → Bool
  | .empty, _, _, _ => true
  | .leaf _, offset, _, bound => natBlt offset bound
  | .node _ l r, offset, stride, bound =>
      natBlt offset bound &&
      checkTrieSupportLt l (offset + stride) (2 * stride) bound &&
      checkTrieSupportLt r (offset + 2 * stride) (2 * stride) bound

theorem checkTrieSupportLt_aux {t : NatTrie} {offset stride bound k v : ℕ}
    (hok : checkTrieSupportLt t offset stride bound = true)
    (hget : t.get? k = some v) :
    offset + stride * k < bound := by
  induction t generalizing offset stride k with
  | empty => cases hget
  | leaf w =>
    cases k with
    | zero =>
      unfold checkTrieSupportLt at hok
      have := natBlt_eq_true_iff.mp hok
      omega
    | succ _ => cases hget
  | node w l r ihl ihr =>
    unfold checkTrieSupportLt at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hoff, hl⟩, hr⟩
    cases k with
    | zero =>
      have := natBlt_eq_true_iff.mp hoff
      omega
    | succ n =>
      dsimp only [NatTrie.get?] at hget
      have hn_lt : (n &&& 1) < 2 := by
        have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
        rw [h1, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hdiv : n = 2 * (n >>> 1) + (n &&& 1) := by
        have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
        rw [Nat.shiftRight_eq_div_pow, pow_one, h1, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rcases (show (n &&& 1) = 0 ∨ (n &&& 1) = 1 by omega) with h0 | h1
      · rw [h0] at hget hdiv
        change l.get? (n >>> 1) = some v at hget
        have hlt := ihl hl hget
        nlinarith
      · rw [h1] at hget hdiv
        change r.get? (n >>> 1) = some v at hget
        have hlt := ihr hr hget
        nlinarith

theorem checkTrieSupportLt_sound {t : NatTrie} {bound idx v : ℕ}
    (hok : checkTrieSupportLt t 0 1 bound = true)
    (hget : t.get? idx = some v) : idx < bound := by
  have h := checkTrieSupportLt_aux hok hget
  omega

/-- Pure-`Bool` check that every entry `rk < 286` of `triTrie13` satisfies
`rk = choose3Fast (triC tPack) + choose2Fast (triB tPack) + triA tPack`. -/
noncomputable def checkTriRankFormula : Nat → Bool
  | 0 => true
  | rk + 1 =>
      match triTrie13.get? rk with
      | none => false
      | some tPack =>
          Nat.beq rk (choose3Fast (triC tPack) + choose2Fast (triB tPack) + triA tPack) &&
          checkTriRankFormula rk

kernel_bool_true triTrie13_rank_formula_true : checkTriRankFormula 286

theorem triTrie13_rank_eq {rk tPack : ℕ} (hrk : rk < 286)
    (hget : triTrie13.get? rk = some tPack) :
    rk = choose3Fast (triC tPack) + choose2Fast (triB tPack) + triA tPack := by
  have haux : ∀ bound, checkTriRankFormula bound = true → rk < bound →
      rk = choose3Fast (triC tPack) + choose2Fast (triB tPack) + triA tPack := by
    intro bound hok hlt
    induction bound with
    | zero => omega
    | succ b ih =>
      unfold checkTriRankFormula at hok
      cases hg : triTrie13.get? b with
      | none => rw [hg] at hok; cases hok
      | some tp =>
        rw [hg] at hok
        dsimp only at hok
        rw [Bool.and_eq_true] at hok
        by_cases heq : rk = b
        · subst heq
          rw [hget] at hg
          injection hg with htp
          subst htp
          exact Nat.eq_of_beq_eq_true hok.1
        · exact ih hok.2 (by omega)
  exact haux 286 triTrie13_rank_formula_true hrk

end PairAndTriBijections

/-! ### 3. `packedToSimpleGraph` & `checkPackedGraphWF` Soundness -/

section PackedGraphSemantics

/-- The `SimpleGraph (Fin n)` represented by a packed missing-edge graph `gPack : Nat`. -/
def packedToSimpleGraph (n gPack : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ gIsMissing gPack i.1 j.1 = false
  symm := ⟨by
    intro i j ⟨hne, hmiss⟩
    refine ⟨hne.symm, ?_⟩
    simpa only [gIsMissing, pairRank_comm] using hmiss⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelPackedToSimpleGraph (n gPack : ℕ) :
    DecidableRel (packedToSimpleGraph n gPack).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ gIsMissing gPack i.1 j.1 = false))

@[simp]
lemma packedToSimpleGraph_adj {n gPack : ℕ} {i j : Fin n} :
    (packedToSimpleGraph n gPack).Adj i j ↔ i ≠ j ∧ gIsMissing gPack i.1 j.1 = false :=
  Iff.rfl

lemma packedToSimpleGraph_compl_adj {n gPack : ℕ} {i j : Fin n} :
    (packedToSimpleGraph n gPack)ᶜ.Adj i j ↔ i ≠ j ∧ gIsMissing gPack i.1 j.1 = true := by
  simp only [compl_adj, packedToSimpleGraph_adj]
  by_cases hne : i = j
  · subst hne; simp
  · cases hm : gIsMissing gPack i.1 j.1 <;> simp [hne]

lemma gIsMissing_eq_testBit_gEdgeMask {gPack u v : ℕ} (hrk : pairRank u v < 78) :
    gIsMissing gPack u v = (gEdgeMask gPack).testBit (pairRank u v) := by
  unfold gIsMissing gEdgeMask
  have h78 : (0x3fffffffffffffffffff : ℕ) = 2 ^ 78 - 1 := rfl
  rw [h78, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
    decide_eq_true hrk, Bool.true_and, Nat.shiftRight_add]
  cases htb : (gPack >>> 68).testBit (pairRank u v)
  · rw [← Bool.not_eq_true]
    intro h1
    have := (beq_shift_and_one_one_iff (gPack >>> 68) (pairRank u v)).mp h1
    rw [htb] at this; cases this
  · exact (beq_shift_and_one_one_iff (gPack >>> 68) (pairRank u v)).mpr htb

lemma gIsMissingOrd_eq_gIsMissing {gPack u v : ℕ} (huv : u < v) :
    gIsMissingOrd gPack u v = gIsMissing gPack u v := by
  unfold gIsMissingOrd gIsMissing
  rw [pairRank_eq_ord huv]

/-- Unpack `rem` 8-bit `(u, v)` pairs from `ep`. -/
def unpackEdgeList : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | rem + 1, ep => (ep &&& 15, (ep >>> 4) &&& 15) :: unpackEdgeList rem (ep >>> 8)

@[simp]
lemma length_unpackEdgeList (rem ep : ℕ) : (unpackEdgeList rem ep).length = rem := by
  induction rem generalizing ep with
  | zero => rfl
  | succ r ih => simp [unpackEdgeList, ih]

private lemma rebuildMaskAndDeg_zero (k ep accMask accDeg : ℕ) :
    rebuildMaskAndDeg 0 k ep accMask accDeg =
      (match Nat.beq ep 0 with | true => some (accMask, accDeg) | false => none) := rfl

private lemma rebuildMaskAndDeg_succ (rem k ep accMask accDeg : ℕ) :
    rebuildMaskAndDeg (rem + 1) k ep accMask accDeg =
      (forceNat (ep &&& 15) fun u =>
       forceNat ((ep >>> 4) &&& 15) fun v =>
       forceNat (pairRankOrd u v) fun prk =>
       match natBlt u v && natBlt v k && Nat.beq ((accMask >>> prk) &&& 1) 0 with
       | true =>
           forceNat (ep >>> 8) fun ep' =>
           forceNat (accMask ||| (1 <<< prk)) fun mask' =>
           forceNat (accDeg + (1 <<< (4 * u)) + (1 <<< (4 * v))) fun deg' =>
           rebuildMaskAndDeg rem k ep' mask' deg'
       | false => none) := rfl

lemma rebuildMaskAndDeg_sound_aux {rem k ep accMask accDeg mask dpack : ℕ}
    (hk : k ≤ 13)
    (S₀ : Finset (ℕ × ℕ))
    (hS₀_ord : ∀ p ∈ S₀, p.1 < p.2 ∧ p.2 < k)
    (hmask₀ : ∀ rk, accMask.testBit rk = true ↔ ∃ p ∈ S₀, pairRankOrd p.1 p.2 = rk)
    (hdeg₀ : accDeg = packSlots 4 13 (fun w ↦ (S₀.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card))
    (hok : rebuildMaskAndDeg rem k ep accMask accDeg = some (mask, dpack)) :
    ∃ S : Finset (ℕ × ℕ),
      S₀ ⊆ S ∧
      S.card = S₀.card + rem ∧
      (∀ p ∈ S, p.1 < p.2 ∧ p.2 < k) ∧
      (∀ p ∈ unpackEdgeList rem ep, p ∈ S) ∧
      (∀ p ∈ S, p ∈ S₀ ∨ p ∈ unpackEdgeList rem ep) ∧
      (∀ rk, mask.testBit rk = true ↔ ∃ p ∈ S, pairRankOrd p.1 p.2 = rk) ∧
      dpack = packSlots 4 13 (fun w ↦ (S.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card) := by
  induction rem generalizing ep accMask accDeg S₀ with
  | zero =>
    rw [rebuildMaskAndDeg_zero] at hok
    cases h0 : Nat.beq ep 0 with
    | false => rw [h0] at hok; cases hok
    | true =>
      rw [h0] at hok
      injection hok with hpair
      injection hpair with hm hd
      subst hm; subst hd
      exact ⟨S₀, Subset.rfl, by omega, hS₀_ord, by simp [unpackEdgeList],
        fun _ hp ↦ Or.inl hp, hmask₀, hdeg₀⟩
  | succ rem' ih =>
    rw [rebuildMaskAndDeg_succ] at hok
    simp only [forceNat_eq] at hok
    set u := ep &&& 15
    set v := (ep >>> 4) &&& 15
    set prk := pairRankOrd u v
    cases hcond : (natBlt u v && natBlt v k && Nat.beq ((accMask >>> prk) &&& 1) 0) with
    | false => rw [hcond] at hok; cases hok
    | true =>
      rw [hcond] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨huv_b, hvk_b⟩, hbit_b⟩
      have huv : u < v := natBlt_eq_true_iff.mp huv_b
      have hvk : v < k := natBlt_eq_true_iff.mp hvk_b
      have hbit0 : accMask.testBit prk = false := (beq_shift_and_one_zero_iff accMask prk).mp hbit_b
      have hnot_mem : (u, v) ∉ S₀ := by
        intro hmem
        have htrue : accMask.testBit prk = true := (hmask₀ prk).mpr ⟨(u, v), hmem, rfl⟩
        rw [hbit0] at htrue; cases htrue
      let S₁ := insert (u, v) S₀
      have hS₁_ord : ∀ p ∈ S₁, p.1 < p.2 ∧ p.2 < k := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp₀
        · exact ⟨huv, hvk⟩
        · exact hS₀_ord p hp₀
      have hmask₁ : ∀ rk, (accMask ||| (1 <<< prk)).testBit rk = true ↔
          ∃ p ∈ S₁, pairRankOrd p.1 p.2 = rk := by
        intro rk
        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq, hmask₀]
        constructor
        · rintro (⟨p, hp, rfl⟩ | rfl)
          · exact ⟨p, Finset.mem_insert_of_mem hp, rfl⟩
          · exact ⟨(u, v), Finset.mem_insert_self _ _, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          rcases Finset.mem_insert.mp hp with rfl | hp₀
          · exact Or.inr rfl
          · exact Or.inl ⟨p, hp₀, rfl⟩
      have hdeg₁ : accDeg + (1 <<< (4 * u)) + (1 <<< (4 * v)) =
          packSlots 4 13 (fun w ↦ (S₁.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card) := by
        have hu13 : u < 13 := by omega
        have hv13 : v < 13 := by omega
        rw [hdeg₀, ← packSlots_single (B := 4) (M := 13) hu13,
          ← packSlots_single (B := 4) (M := 13) hv13, ← packSlots_add, ← packSlots_add]
        refine packSlots_congr fun w _ ↦ ?_
        have hfilt : S₁.filter (fun p ↦ p.1 = w ∨ p.2 = w) =
            if u = w ∨ v = w then insert (u, v) (S₀.filter (fun p ↦ p.1 = w ∨ p.2 = w))
            else S₀.filter (fun p ↦ p.1 = w ∨ p.2 = w) := by
          split_ifs with h
          · simp [S₁, Finset.filter_insert, h]
          · simp [S₁, Finset.filter_insert, h]
        rw [hfilt]
        by_cases huw : w = u
        · rw [huw]
          have hvu : v ≠ u := by omega
          have hnot' : (u, v) ∉ S₀.filter (fun p ↦ p.1 = u ∨ p.2 = u) :=
            fun hm ↦ hnot_mem (Finset.mem_of_mem_filter _ hm)
          simp [hvu.symm, Finset.card_insert_of_notMem hnot']
        · by_cases hvw : w = v
          · rw [hvw]
            have huv' : u ≠ v := by omega
            have hnot' : (u, v) ∉ S₀.filter (fun p ↦ p.1 = v ∨ p.2 = v) :=
              fun hm ↦ hnot_mem (Finset.mem_of_mem_filter _ hm)
            simp [huv'.symm, Finset.card_insert_of_notMem hnot']
          · have hfalse : ¬ (u = w ∨ v = w) := by omega
            simp [huw, hvw, hfalse]
      obtain ⟨S, hsub, hcard, hord, hlist_in, hin_list, hmask, hdeg⟩ :=
        ih S₁ hS₁_ord hmask₁ hdeg₁ hok
      refine ⟨S, (Finset.subset_insert _ _).trans hsub, ?_, hord, ?_, ?_, hmask, hdeg⟩
      · rw [hcard, Finset.card_insert_of_notMem hnot_mem]; omega
      · intro p hp
        simp only [unpackEdgeList, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hsub (Finset.mem_insert_self _ _)
        · exact hlist_in p hp'
      · intro p hp
        rcases hin_list p hp with hp₁ | hp'
        · rcases Finset.mem_insert.mp hp₁ with rfl | hp₀
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hp₀
        · exact Or.inr (List.mem_cons_of_mem _ hp')

private lemma computeMaxDegFromPack_zero (dpack best : ℕ) :
    computeMaxDegFromPack dpack 0 best = best := rfl

private lemma computeMaxDegFromPack_succ (dpack u best : ℕ) :
    computeMaxDegFromPack dpack (u + 1) best =
      forceNat (natMax best ((dpack >>> (4 * u)) &&& 15))
        (fun best' => computeMaxDegFromPack dpack u best') := rfl

lemma computeMaxDegFromPack_spec (dpack : ℕ) (rem best : ℕ) :
    (best ≤ computeMaxDegFromPack dpack rem best ∧
     ∀ u < rem, ((dpack >>> (4 * u)) &&& 15) ≤ computeMaxDegFromPack dpack rem best) ∧
    (computeMaxDegFromPack dpack rem best = best ∨
     ∃ u < rem, computeMaxDegFromPack dpack rem best = (dpack >>> (4 * u)) &&& 15) := by
  induction rem generalizing best with
  | zero =>
    rw [computeMaxDegFromPack_zero]
    exact ⟨⟨le_rfl, fun _ h ↦ by omega⟩, Or.inl rfl⟩
  | succ u ih =>
    rw [computeMaxDegFromPack_succ]
    rw [forceNat_eq, natMax_eq_max]
    set cur := (dpack >>> (4 * u)) &&& 15
    obtain ⟨⟨hbest_le, hall_le⟩, heq_or⟩ := ih (max best cur)
    refine ⟨⟨(le_max_left _ _).trans hbest_le, fun w hw ↦ ?_⟩, ?_⟩
    · by_cases hwu : w = u
      · subst hwu; exact (le_max_right _ _).trans hbest_le
      · exact hall_le w (by omega)
    · rcases heq_or with h1 | ⟨w, hw, h2⟩
      · rw [h1]
        by_cases hle : best ≤ cur
        · exact Or.inr ⟨u, Nat.lt_succ_self u, max_eq_right hle⟩
        · exact Or.inl (max_eq_left (by omega))
      · exact Or.inr ⟨w, by omega, h2⟩

lemma gDegAt_eq_dpack_slot {gPack dpack u : ℕ} (hu : u < 13)
    (hdpack : dpack = (gPack >>> 16) &&& ((1 <<< 52) - 1)) :
    gDegAt gPack u = (dpack >>> (4 * u)) &&& 15 := by
  unfold gDegAt
  have h52 : (1 <<< 52) - 1 = 2 ^ 52 - 1 := rfl
  have h15 : (15 : ℕ) = 2 ^ 4 - 1 := rfl
  rw [h52, Nat.and_two_pow_sub_one_eq_mod] at hdpack
  rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_add]
  set X := gPack >>> 16
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hX : X = dpack + 2 ^ 52 * (X / 2 ^ 52) := by
    rw [hdpack]; exact (Nat.mod_add_div X (2 ^ 52)).symm
  have hexp : 2 ^ 52 * (X / 2 ^ 52) = 2 ^ (4 * u) * (16 * (2 ^ (48 - 4 * u) * (X / 2 ^ 52))) := by
    have hpow : (2 : ℕ) ^ 52 = 2 ^ (4 * u) * (16 * 2 ^ (48 - 4 * u)) := by
      have : (16 : ℕ) = 2 ^ 4 := rfl
      rw [this, ← pow_add, ← pow_add]
      congr 1; omega
    rw [hpow]; ring
  rw [hX, hexp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (4 * u)), Nat.add_mul_mod_self_left]

/-- Complete semantic characterization of `checkPackedGraphWF r gPack = true`. -/
theorem checkPackedGraphWF_sound {r gPack : ℕ} (hok : checkPackedGraphWF r gPack = true) :
    gK gPack ≤ 13 ∧
    gNumEdges gPack = r ∧
    r ≤ 13 ∧
    ∃ S : Finset (ℕ × ℕ),
      S.card = r ∧
      (∀ p ∈ S, p.1 < p.2 ∧ p.2 < gK gPack) ∧
      (∀ p, p ∈ S ↔ p ∈ unpackEdgeList r (gEdgesPack gPack)) ∧
      (∀ rk, (gEdgeMask gPack).testBit rk = true ↔ ∃ p ∈ S, pairRankOrd p.1 p.2 = rk) ∧
      (∀ w < 13, gDegAt gPack w = (S.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card) ∧
      (∀ w < gK gPack, gDegAt gPack w ≤ gMaxDeg gPack) ∧
      (gMaxDeg gPack = 0 ∨ ∃ w < gK gPack, gMaxDeg gPack = gDegAt gPack w) := by
  unfold checkPackedGraphWF at hok
  simp only [forceNat_eq] at hok
  cases h1 : (Nat.ble (gK gPack) 13 && Nat.beq (gNumEdges gPack) r && Nat.ble r 13) with
  | false => rw [h1] at hok; cases hok
  | true =>
    rw [h1] at hok
    dsimp only at hok
    simp only [Bool.and_eq_true] at h1
    rcases h1 with ⟨⟨hk13_b, hne_b⟩, hr13_b⟩
    have hk13 : gK gPack ≤ 13 := natBle_eq_true_iff.mp hk13_b
    have hne : gNumEdges gPack = r := Nat.eq_of_beq_eq_true hne_b
    have hr13 : r ≤ 13 := natBle_eq_true_iff.mp hr13_b
    cases hreb : rebuildMaskAndDeg r (gK gPack) (gEdgesPack gPack) 0 0 with
    | none => rw [hreb] at hok; cases hok
    | some pair =>
      rcases pair with ⟨mask, dpack⟩
      rw [hreb] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨hmask_b, hdpack_b⟩, hmd_b⟩, _⟩
      have hmask_eq : mask = gEdgeMask gPack := Nat.eq_of_beq_eq_true hmask_b
      have hdpack_eq : dpack = (gPack >>> 16) &&& ((1 <<< 52) - 1) := Nat.eq_of_beq_eq_true hdpack_b
      have hmd_eq : computeMaxDegFromPack dpack (gK gPack) 0 = gMaxDeg gPack :=
        Nat.eq_of_beq_eq_true hmd_b
      obtain ⟨S, _, hScard, hSord, hlist_in, hin_list, hSmask, hSdeg⟩ :=
        rebuildMaskAndDeg_sound_aux hk13 ∅ (by simp) (by simp) (by simp) hreb
      rw [Finset.card_empty, Nat.zero_add] at hScard
      rw [hmask_eq] at hSmask
      have hdeg_slot : ∀ w < 13, gDegAt gPack w = (S.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card := by
        intro w hw
        rw [gDegAt_eq_dpack_slot hw hdpack_eq, hSdeg]
        have hlt16 : ∀ i < 13, (S.filter (fun p ↦ p.1 = i ∨ p.2 = i)).card < 2 ^ 4 := by
          intro i _
          have hle : (S.filter (fun p ↦ p.1 = i ∨ p.2 = i)).card ≤ S.card :=
            Finset.card_filter_le _ _
          omega
        simpa using packSlots_extract hlt16 hw
      obtain ⟨⟨_, hall_le⟩, heq_or⟩ := computeMaxDegFromPack_spec dpack (gK gPack) 0
      rw [hmd_eq] at hall_le heq_or
      refine ⟨hk13, hne, hr13, S, hScard, hSord, ?_, hSmask, hdeg_slot, ?_, ?_⟩
      · intro p
        exact ⟨fun hp ↦ (hin_list p hp).resolve_left (Finset.notMem_empty p), hlist_in p⟩
      · intro w hw
        rw [gDegAt_eq_dpack_slot (by omega) hdpack_eq]
        exact hall_le w hw
      · rcases heq_or with h0 | ⟨w, hw, hmaxw⟩
        · exact Or.inl h0
        · refine Or.inr ⟨w, hw, ?_⟩
          rw [hmaxw, gDegAt_eq_dpack_slot (by omega) hdpack_eq]

/-- On `Fin n` ($gK \le n \le 13$), a well-formed `gPack` at layer `r` defines a graph with
exactly `r` missing edges and `codeg (packedToSimpleGraph n gPack) x = gDegAt gPack x.1`. -/
theorem packedToSimpleGraph_missing_and_codeg {n r gPack : ℕ}
    (hn13 : n ≤ 13) (hkn : gK gPack ≤ n) (hwf : checkPackedGraphWF r gPack = true) :
    numMissingEdges (packedToSimpleGraph n gPack) = r ∧
    (∀ x : Fin n, codeg (packedToSimpleGraph n gPack) x = gDegAt gPack x.1) ∧
    (∀ x : Fin n, gK gPack ≤ x.1 → codeg (packedToSimpleGraph n gPack) x = 0) := by
  obtain ⟨hk13, _, _, S, hScard, hSord, _, hSmask, hSdeg, _, _⟩ := checkPackedGraphWF_sound hwf
  set H := packedToSimpleGraph n gPack
  have hH_compl : ∀ a b : Fin n, Hᶜ.Adj a b ↔ a ≠ b ∧ gIsMissing gPack a.1 b.1 = true :=
    fun _ _ ↦ packedToSimpleGraph_compl_adj
  -- Map p ∈ S to unordered missing edge s(⟨p.1, _⟩, ⟨p.2, _⟩) ∈ Hᶜ.edgeFinset
  let toEdge : (p : ℕ × ℕ) → p ∈ S → Sym2 (Fin n) := fun p hp ↦
    have h := hSord p hp
    s(⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  have hEqEdges : Hᶜ.edgeFinset = S.attach.image (fun p ↦ toEdge p.1 p.2) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, hH_compl, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hne, hmiss⟩
        have hrk78 : pairRank x.1 y.1 < 78 :=
          (pairRank_lt (Fin.val_ne_of_ne hne) x.2 y.2).trans_le (choose2Fast_mono hn13)
        rw [gIsMissing_eq_testBit_gEdgeMask hrk78, hSmask] at hmiss
        obtain ⟨p, hp, hprk⟩ := hmiss
        obtain ⟨hp12, hp2k⟩ := hSord p hp
        refine ⟨p, hp, ?_⟩
        dsimp [toEdge]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hxy | hyx
        · rw [pairRank_eq_ord hxy] at hprk
          obtain ⟨ha, hb⟩ := pairRankOrd_inj hp12 hxy hprk
          have hx : (⟨p.1, by omega⟩ : Fin n) = x := Fin.ext ha
          have hy : (⟨p.2, by omega⟩ : Fin n) = y := Fin.ext hb
          rw [hx, hy]
        · rw [pairRank_comm, pairRank_eq_ord hyx] at hprk
          obtain ⟨ha, hb⟩ := pairRankOrd_inj hp12 hyx hprk
          have hy : (⟨p.1, by omega⟩ : Fin n) = y := Fin.ext ha
          have hx : (⟨p.2, by omega⟩ : Fin n) = x := Fin.ext hb
          rw [hy, hx, Sym2.eq_swap]
      · rintro ⟨p, hp, hsym⟩
        obtain ⟨hp12, hp2k⟩ := hSord p hp
        have hne_p : (⟨p.1, by omega⟩ : Fin n) ≠ ⟨p.2, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hrk78 : pairRank p.1 p.2 < 78 :=
          (pairRank_lt (by omega) (by omega) (by omega)).trans_le (choose2Fast_mono hn13)
        have hmiss_p : gIsMissing gPack p.1 p.2 = true := by
          rw [gIsMissing_eq_testBit_gEdgeMask hrk78, hSmask]
          exact ⟨p, hp, (pairRank_eq_ord hp12).symm⟩
        dsimp [toEdge] at hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne_p, hmiss_p⟩
        · refine ⟨hne_p.symm, ?_⟩
          simpa only [gIsMissing, pairRank_comm] using hmiss_p
  have hinj : Set.InjOn (fun p : {p // p ∈ S} ↦ toEdge p.1 p.2) (S.attach : Set {p // p ∈ S}) := by
    intro a _ b _ heq
    dsimp [toEdge] at heq
    obtain ⟨ha12, _⟩ := hSord a.1 a.2
    obtain ⟨hb12, _⟩ := hSord b.1 b.2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : a.1.1 = b.1.1 := congrArg Fin.val h1
      have e2 : a.1.2 = b.1.2 := congrArg Fin.val h2
      exact Subtype.ext (Prod.ext e1 e2)
    · have e1 : a.1.1 = b.1.2 := congrArg Fin.val h1
      have e2 : a.1.2 = b.1.1 := congrArg Fin.val h2
      omega
  have hnum : numMissingEdges H = r := by
    unfold numMissingEdges
    rw [hEqEdges, Finset.card_image_of_injOn hinj, Finset.card_attach, hScard]
  have hcodeg : ∀ x : Fin n, codeg H x = gDegAt gPack x.1 := by
    intro x
    rw [hSdeg x.1 (lt_of_lt_of_le x.2 hn13)]
    unfold codeg
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    -- Bijection between S.filter (p.1 = x.1 ∨ p.2 = x.1) and Hᶜ.neighborFinset x
    let Sx := S.filter (fun p ↦ p.1 = x.1 ∨ p.2 = x.1)
    let toNbr : (p : ℕ × ℕ) → p ∈ Sx → Fin n := fun p hp ↦
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hord := hSord p hpS
      if p.1 = x.1 then ⟨p.2, by omega⟩ else ⟨p.1, by omega⟩
    have hNbrEq : Hᶜ.neighborFinset x = Sx.attach.image (fun p ↦ toNbr p.1 p.2) := by
      ext y
      simp only [mem_neighborFinset, hH_compl, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hne, hmiss⟩
        have hrk78 : pairRank x.1 y.1 < 78 :=
          (pairRank_lt (Fin.val_ne_of_ne hne) x.2 y.2).trans_le (choose2Fast_mono hn13)
        rw [gIsMissing_eq_testBit_gEdgeMask hrk78, hSmask] at hmiss
        obtain ⟨p, hp, hprk⟩ := hmiss
        obtain ⟨hp12, _⟩ := hSord p hp
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hxy | hyx
        · rw [pairRank_eq_ord hxy] at hprk
          obtain ⟨ha, hb⟩ := pairRankOrd_inj hp12 hxy hprk
          have hpSx : p ∈ Sx := Finset.mem_filter.mpr ⟨hp, Or.inl ha⟩
          refine ⟨p, hpSx, ?_⟩
          dsimp [toNbr]; simp only [ha, ↓reduceIte]; exact Fin.ext hb
        · rw [pairRank_comm, pairRank_eq_ord hyx] at hprk
          obtain ⟨ha, hb⟩ := pairRankOrd_inj hp12 hyx hprk
          have hpSx : p ∈ Sx := Finset.mem_filter.mpr ⟨hp, Or.inr hb⟩
          refine ⟨p, hpSx, ?_⟩
          have hnot1 : p.1 ≠ x.1 := by omega
          dsimp [toNbr]; simp only [hnot1, ↓reduceIte]; exact Fin.ext ha
      · rintro ⟨p, hpSx, rfl⟩
        obtain ⟨hpS, hpor⟩ := Finset.mem_filter.mp hpSx
        obtain ⟨hp12, hp2k⟩ := hSord p hpS
        have hrk78 : pairRank p.1 p.2 < 78 :=
          (pairRank_lt (by omega) (by omega) (by omega)).trans_le (choose2Fast_mono hn13)
        have hmiss_p : gIsMissing gPack p.1 p.2 = true := by
          rw [gIsMissing_eq_testBit_gEdgeMask hrk78, hSmask]
          exact ⟨p, hpS, (pairRank_eq_ord hp12).symm⟩
        dsimp [toNbr]
        by_cases h1 : p.1 = x.1
        · simp only [h1, ↓reduceIte]
          refine ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
          simpa [← h1] using hmiss_p
        · simp only [h1, ↓reduceIte]
          have h2 : p.2 = x.1 := hpor.resolve_left h1
          refine ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
          simpa only [← h2, gIsMissing, pairRank_comm] using hmiss_p
    have hinjNbr : Set.InjOn (fun p : {p // p ∈ Sx} ↦ toNbr p.1 p.2)
        (Sx.attach : Set {p // p ∈ Sx}) := by
      intro a _ b _ heq
      obtain ⟨haS, haor⟩ := Finset.mem_filter.mp a.2
      obtain ⟨hbS, hbor⟩ := Finset.mem_filter.mp b.2
      obtain ⟨ha12, _⟩ := hSord a.1 haS
      obtain ⟨hb12, _⟩ := hSord b.1 hbS
      dsimp [toNbr] at heq
      by_cases h1a : a.1.1 = x.1 <;> by_cases h1b : b.1.1 = x.1
      · simp only [h1a, h1b, ↓reduceIte] at heq
        have hv : a.1.2 = b.1.2 := congrArg Fin.val heq
        exact Subtype.ext (Prod.ext (h1a.trans h1b.symm) hv)
      · simp only [h1a, h1b, ↓reduceIte] at heq
        have hv : a.1.2 = b.1.1 := congrArg Fin.val heq
        have h2b : b.1.2 = x.1 := hbor.resolve_left h1b
        omega
      · simp only [h1a, h1b, ↓reduceIte] at heq
        have hv : a.1.1 = b.1.2 := congrArg Fin.val heq
        have h2a : a.1.2 = x.1 := haor.resolve_left h1a
        omega
      · simp only [h1a, h1b, ↓reduceIte] at heq
        have hv : a.1.1 = b.1.1 := congrArg Fin.val heq
        have h2a : a.1.2 = x.1 := haor.resolve_left h1a
        have h2b : b.1.2 = x.1 := hbor.resolve_left h1b
        exact Subtype.ext (Prod.ext hv (h2a.trans h2b.symm))
    rw [hNbrEq, Finset.card_image_of_injOn hinjNbr, Finset.card_attach]
  refine ⟨hnum, hcodeg, fun x hkx ↦ ?_⟩
  rw [hcodeg x, hSdeg x.1 (lt_of_lt_of_le x.2 hn13)]
  suffices S.filter (fun p ↦ p.1 = x.1 ∨ p.2 = x.1) = ∅ by simp [this]
  rw [Finset.filter_eq_empty_iff]
  intro p hp
  have := hSord p hp
  omega

lemma gMaxDeg_le_of_codeg_le {n r gPack degCap : ℕ}
    (hn13 : n ≤ 13) (hkn : gK gPack ≤ n) (hwf : checkPackedGraphWF r gPack = true)
    (hdeg : ∀ x : Fin n, codeg (packedToSimpleGraph n gPack) x ≤ degCap) :
    gMaxDeg gPack ≤ degCap := by
  obtain ⟨_, hcodeg, _⟩ := packedToSimpleGraph_missing_and_codeg hn13 hkn hwf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmd_or⟩ := checkPackedGraphWF_sound hwf
  rcases hmd_or with h0 | ⟨w, hw, hmd_eq⟩
  · omega
  · rw [hmd_eq, ← hcodeg ⟨w, lt_of_lt_of_le hw hkn⟩]
    exact hdeg ⟨w, lt_of_lt_of_le hw hkn⟩

end PackedGraphSemantics

/-! ### 4. Isomorphism Transfer & LP Certificate Soundness (`verifyOneLPCertWord_sound`) -/

section LPCertSoundness

/-- Transfer `IsBoundedUncoveredPacking` across an explicit vertex permutation equivalence
`φ : Fin n ≃ Fin n` satisfying `∀ x y, G.Adj x y ↔ H.Adj (φ x) (φ y)`. -/
theorem IsBoundedUncoveredPacking.of_perm_iso {n : ℕ}
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : Fin n ≃ Fin n) (hφ : ∀ x y : Fin n, G.Adj x y ↔ H.Adj (φ x) (φ y))
    {β uMax : ℝ} {w : Finset (Fin n) → ℝ≥0}
    (hw : IsBoundedUncoveredPacking H β uMax w) :
    ∃ wG : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G β uMax wG := by
  let mapSet : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun T ↦ T.map φ.toEmbedding
      invFun := fun T ↦ T.map φ.symm.toEmbedding
      left_inv := fun T ↦ by ext x; simp
      right_inv := fun T ↦ by ext x; simp }
  let wG : Finset (Fin n) → ℝ≥0 := fun T ↦ w (mapSet T)
  have hsupp : ∀ T : Finset (Fin n), wG T ≠ 0 → G.IsNClique 3 T := by
    intro T hne
    have hcl := hw.1.1 (mapSet T) hne
    refine ⟨?_, by simpa [mapSet] using hcl.card_eq⟩
    intro x hx y hy hxy
    rw [hφ]
    exact hcl.isClique (Finset.mem_map_of_mem φ.toEmbedding hx)
      (Finset.mem_map_of_mem φ.toEmbedding hy) (φ.injective.ne hxy)
  have hload_eq : ∀ e : Sym2 (Fin n), edgeLoad wG e = edgeLoad w (Sym2.map φ e) := by
    intro e
    unfold edgeLoad
    have hmem_iff : ∀ T : Finset (Fin n),
        e ∈ triangleEdges T ↔ Sym2.map φ e ∈ triangleEdges (mapSet T) := by
      intro T
      induction e using Sym2.ind with
      | _ x y =>
        simp [mapSet, mem_triangleEdges_iff, φ.injective.eq_iff]
    calc
      ∑ T : Finset (Fin n) with e ∈ triangleEdges T, w (mapSet T)
          = ∑ T : Finset (Fin n), (if Sym2.map φ e ∈ triangleEdges (mapSet T) then w (mapSet T) else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            by_cases h : e ∈ triangleEdges T
            · simp [h, (hmem_iff T).mp h]
            · have h' : Sym2.map φ e ∉ triangleEdges (mapSet T) := fun hc ↦ h ((hmem_iff T).mpr hc)
              simp [h, h']
      _ = ∑ S : Finset (Fin n), (if Sym2.map φ e ∈ triangleEdges S then w S else 0) :=
            Equiv.sum_comp mapSet (fun S ↦ if Sym2.map φ e ∈ triangleEdges S then w S else 0)
      _ = ∑ S : Finset (Fin n) with Sym2.map φ e ∈ triangleEdges S, w S := by
            rw [Finset.sum_filter]
  have hpack : IsFractionalTrianglePacking G wG :=
    ⟨hsupp, fun e ↦ (hload_eq e).trans_le (hw.1.2 (Sym2.map φ e))⟩
  have hcardE : G.edgeFinset.card = H.edgeFinset.card := by
    have hEq : H.edgeFinset = G.edgeFinset.image (Sym2.map φ) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image]
        constructor
        · intro hadj
          refine ⟨s(φ.symm x, φ.symm y), ?_, by simp⟩
          rw [SimpleGraph.mem_edgeSet, hφ]; simpa using hadj
        · rintro ⟨e₀, he₀, hmap⟩
          induction e₀ using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeSet, hφ] at he₀
            change s(φ u, φ v) = s(x, y) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he₀
            · exact he₀.symm
    rw [hEq, Finset.card_image_of_injective _ (Sym2.map.injective φ.injective)]
  have hfw : fractionalWeight wG = fractionalWeight w :=
    Equiv.sum_comp mapSet (fun S ↦ (w S : ℝ))
  refine ⟨wG, hpack, fun T ↦ hw.2.1 (mapSet T), ?_⟩
  rw [uncoveredWeight_eq_card_sub_three_mul hpack, hcardE, hfw,
    ← uncoveredWeight_eq_card_sub_three_mul hw.1]
  exact hw.2.2

/-- Map a valid triangle rank `rk < choose3Fast n` ($n \le 13$) to its 3-element `Finset (Fin n)`. -/
def triSetOfPack {n : ℕ} (tPack : ℕ) (hc : triC tPack < n)
    (hab : triA tPack < triB tPack) (hbc : triB tPack < triC tPack) : Finset (Fin n) :=
  {⟨triA tPack, by omega⟩, ⟨triB tPack, by omega⟩, ⟨triC tPack, hc⟩}

lemma triSetOfPack_eq_imp_coords_eq {n t₁ t₂ : ℕ}
    (hc₁ : triC t₁ < n) (hab₁ : triA t₁ < triB t₁) (hbc₁ : triB t₁ < triC t₁)
    (hc₂ : triC t₂ < n) (hab₂ : triA t₂ < triB t₂) (hbc₂ : triB t₂ < triC t₂)
    (heq : triSetOfPack t₁ hc₁ hab₁ hbc₁ = triSetOfPack t₂ hc₂ hab₂ hbc₂) :
    triA t₁ = triA t₂ ∧ triB t₁ = triB t₂ ∧ triC t₁ = triC t₂ := by
  have hmemA1 : (⟨triA t₁, by omega⟩ : Fin n) ∈ triSetOfPack t₂ hc₂ hab₂ hbc₂ := by
    rw [← heq]; simp [triSetOfPack]
  have hmemC1 : (⟨triC t₁, hc₁⟩ : Fin n) ∈ triSetOfPack t₂ hc₂ hab₂ hbc₂ := by
    rw [← heq]; simp [triSetOfPack]
  have hmemA2 : (⟨triA t₂, by omega⟩ : Fin n) ∈ triSetOfPack t₁ hc₁ hab₁ hbc₁ := by
    rw [heq]; simp [triSetOfPack]
  have hmemC2 : (⟨triC t₂, hc₂⟩ : Fin n) ∈ triSetOfPack t₁ hc₁ hab₁ hbc₁ := by
    rw [heq]; simp [triSetOfPack]
  simp only [triSetOfPack, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmemA1 hmemC1 hmemA2 hmemC2
  have ha : triA t₁ = triA t₂ := by omega
  have hc : triC t₁ = triC t₂ := by omega
  have hmemB1 : (⟨triB t₁, by omega⟩ : Fin n) ∈ triSetOfPack t₂ hc₂ hab₂ hbc₂ := by
    rw [← heq]; simp [triSetOfPack]
  simp only [triSetOfPack, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmemB1
  exact ⟨ha, by omega, hc⟩

/-- Integer load on unordered pair `e : Sym2 (Fin n)` from integer triangle weights `W`. -/
def intSym2Load {n : ℕ} (W : Finset (Fin n) → ℕ) (e : Sym2 (Fin n)) : ℕ :=
  ∑ T : Finset (Fin n) with e ∈ triangleEdges T, W T

/-- Integer load at co-lexicographic pair rank `rk_e` from integer triangle weights `W`. -/
def loadSlot {n : ℕ} (W : Finset (Fin n) → ℕ) (rk_e : ℕ) : ℕ :=
  ∑ e ∈ (offDiagSym2 (Fin n)).filter (fun e ↦ sym2Rank e = rk_e), intSym2Load W e

lemma loadSlot_zero (n : ℕ) : loadSlot (n := n) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext rk_e
  simp [loadSlot, intSym2Load]

lemma loadSlot_eq_intSym2Load {n : ℕ} (W : Finset (Fin n) → ℕ) {e : Sym2 (Fin n)}
    (he : e ∈ offDiagSym2 (Fin n)) :
    loadSlot W (sym2Rank e) = intSym2Load W e := by
  unfold loadSlot
  have hsing : (offDiagSym2 (Fin n)).filter (fun e' ↦ sym2Rank e' = sym2Rank e) = {e} := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨he', h⟩ ↦ sym2Rank_injOn_offDiag n he' he h, ?_⟩
    rintro rfl
    exact ⟨he, rfl⟩
  rw [hsing, Finset.sum_singleton]

lemma loadSlot_le_sum {n : ℕ} (W : Finset (Fin n) → ℕ) (rk_e : ℕ) :
    loadSlot W rk_e ≤ ∑ T : Finset (Fin n), W T := by
  by_cases hex : ∃ e ∈ offDiagSym2 (Fin n), sym2Rank e = rk_e
  · obtain ⟨e, he, rfl⟩ := hex
    rw [loadSlot_eq_intSym2Load W he]
    unfold intSym2Load
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · push Not at hex
    have hemp : (offDiagSym2 (Fin n)).filter (fun e ↦ sym2Rank e = rk_e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact hex
    simp [loadSlot, hemp]

lemma packSlots_loadSlot_add_tri {n tPack : ℕ}
    (W : Finset (Fin n) → ℕ) (w : ℕ)
    (hab : triA tPack < triB tPack) (hbc : triB tPack < triC tPack) (hcn : triC tPack < n)
    (hla : triLoadAdd tPack =
      (1 <<< (16 * pairRankOrd (triA tPack) (triB tPack))) +
      (1 <<< (16 * pairRankOrd (triA tPack) (triC tPack))) +
      (1 <<< (16 * pairRankOrd (triB tPack) (triC tPack)))) :
    let T₀ := triSetOfPack tPack hcn hab hbc
    let W' := fun T ↦ W T + (if T = T₀ then w else 0)
    packSlots 16 (choose2Fast n) (loadSlot W') =
      packSlots 16 (choose2Fast n) (loadSlot W) + w * triLoadAdd tPack := by
  intro T₀ W'
  let u : Fin n := ⟨triA tPack, by omega⟩
  let v : Fin n := ⟨triB tPack, by omega⟩
  let z : Fin n := ⟨triC tPack, hcn⟩
  have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
  have huz : u ≠ z := Fin.ne_of_val_ne (by dsimp [u, z]; omega)
  have hvz : v ≠ z := Fin.ne_of_val_ne (by dsimp [v, z]; omega)
  let e0 := pairRankOrd (triA tPack) (triB tPack)
  let e1 := pairRankOrd (triA tPack) (triC tPack)
  let e2 := pairRankOrd (triB tPack) (triC tPack)
  have he0_lt : e0 < choose2Fast n := pairRankOrd_lt hab (by omega)
  have he1_lt : e1 < choose2Fast n := pairRankOrd_lt (lt_trans hab hbc) hcn
  have he2_lt : e2 < choose2Fast n := pairRankOrd_lt hbc hcn
  have hEdgesT₀ : triangleEdges T₀ = {s(u, v), s(u, z), s(v, z)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [T₀, triSetOfPack, mem_triangleEdges_iff, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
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
  have hslot_step : ∀ rk_e < choose2Fast n,
      loadSlot W' rk_e = loadSlot W rk_e +
        w * ((if rk_e = e0 then 1 else 0) + (if rk_e = e1 then 1 else 0) +
             (if rk_e = e2 then 1 else 0)) := by
    intro rk_e _
    have hint : ∀ e : Sym2 (Fin n),
        intSym2Load W' e = intSym2Load W e + (if e ∈ triangleEdges T₀ then w else 0) := by
      intro e
      unfold intSym2Load
      rw [Finset.sum_add_distrib]
      congr 1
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
    simp_rw [hint, Finset.sum_add_distrib]
    congr 1
    have hs0 : sym2Rank s(u, v) = e0 := pairRank_eq_ord hab
    have hs1 : sym2Rank s(u, z) = e1 := pairRank_eq_ord (lt_trans hab hbc)
    have hs2 : sym2Rank s(v, z) = e2 := pairRank_eq_ord hbc
    have hmem0 : s(u, v) ∈ offDiagSym2 (Fin n) := by simp [Sym2.mk_isDiag_iff, huv]
    have hmem1 : s(u, z) ∈ offDiagSym2 (Fin n) := by simp [Sym2.mk_isDiag_iff, huz]
    have hmem2 : s(v, z) ∈ offDiagSym2 (Fin n) := by simp [Sym2.mk_isDiag_iff, hvz]
    have he01 : e0 ≠ e1 := fun h ↦ by
      have := sym2Rank_injOn_offDiag n hmem0 hmem1 (hs0.trans (h.trans hs1.symm))
      rw [Sym2.eq_iff] at this
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvz h2
      · exact huz h1
    have he02 : e0 ≠ e2 := fun h ↦ by
      have := sym2Rank_injOn_offDiag n hmem0 hmem2 (hs0.trans (h.trans hs2.symm))
      rw [Sym2.eq_iff] at this
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact huz h1
    have he12 : e1 ≠ e2 := fun h ↦ by
      have := sym2Rank_injOn_offDiag n hmem1 hmem2 (hs1.trans (h.trans hs2.symm))
      rw [Sym2.eq_iff] at this
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact huz h1
    by_cases h0 : rk_e = e0
    · subst h0
      have hsing : (offDiagSym2 (Fin n)).filter (fun e ↦ sym2Rank e = e0) = {s(u, v)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨he, h⟩ ↦ sym2Rank_injOn_offDiag n he hmem0 (h.trans hs0.symm),
          fun h ↦ h ▸ ⟨hmem0, hs0⟩⟩
      rw [hsing, Finset.sum_singleton, hEdgesT₀]
      simp [he01, he02]
    · by_cases h1 : rk_e = e1
      · subst h1
        have hsing : (offDiagSym2 (Fin n)).filter (fun e ↦ sym2Rank e = e1) = {s(u, z)} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨he, h⟩ ↦ sym2Rank_injOn_offDiag n he hmem1 (h.trans hs1.symm),
            fun h ↦ h ▸ ⟨hmem1, hs1⟩⟩
        rw [hsing, Finset.sum_singleton, hEdgesT₀]
        simp [Ne.symm he01, he12]
      · by_cases h2 : rk_e = e2
        · subst h2
          have hsing : (offDiagSym2 (Fin n)).filter (fun e ↦ sym2Rank e = e2) = {s(v, z)} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨he, h⟩ ↦ sym2Rank_injOn_offDiag n he hmem2 (h.trans hs2.symm),
              fun h ↦ h ▸ ⟨hmem2, hs2⟩⟩
          rw [hsing, Finset.sum_singleton, hEdgesT₀]
          simp [Ne.symm he02, Ne.symm he12]
        · refine (Finset.sum_eq_zero fun e he ↦ ?_).trans (by simp [h0, h1, h2])
          have hrke : sym2Rank e = rk_e := (Finset.mem_filter.mp he).2
          have hnot : e ∉ triangleEdges T₀ := by
            rw [hEdgesT₀]; simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl)
            · exact h0 (hrke.symm.trans hs0)
            · exact h1 (hrke.symm.trans hs1)
            · exact h2 (hrke.symm.trans hs2)
          simp [hnot]
  rw [packSlots_congr hslot_step, packSlots_add, ← packSlots_const_mul,
    packSlots_add, packSlots_add, packSlots_single he0_lt, packSlots_single he1_lt,
    packSlots_single he2_lt, ← hla]

/-- Triangle-rank witness predicate tracking `seenMask` across groups. -/
def SeenRankWitness (n : ℕ) (seenMask : ℕ) (T : Finset (Fin n)) : Prop :=
  ∃ rk < choose3Fast n, seenMask.testBit rk = true ∧
    ∃ (tPack : ℕ) (hc : triC tPack < n) (hab : triA tPack < triB tPack)
      (hbc : triB tPack < triC tPack),
      triTrie13.get? rk = some tPack ∧ T = triSetOfPack tPack hc hab hbc

private lemma loopLPGroupRanks_zero (maxTriRk edgeMask rp grpAdd seenMask : ℕ) :
    loopLPGroupRanks maxTriRk edgeMask 0 rp grpAdd seenMask =
      (match Nat.beq rp 0 with | true => some (grpAdd, seenMask) | false => none) := rfl

private lemma loopLPGroupRanks_succ (maxTriRk edgeMask rem rp grpAdd seenMask : ℕ) :
    loopLPGroupRanks maxTriRk edgeMask (rem + 1) rp grpAdd seenMask =
      (forceNat (rp &&& 511) fun rk =>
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
                   loopLPGroupRanks maxTriRk edgeMask rem rp' grpAdd' seenMask') := rfl

lemma loopLPGroupRanks_sound {n gPack denom w cnt rp grpAdd seenMask grpAddOut seenMaskOut : ℕ}
    (hn13 : n ≤ 13) (hw2 : 2 * w ≤ denom)
    (W : Finset (Fin n) → ℕ)
    (hW_clq : ∀ T, W T ≠ 0 → (packedToSimpleGraph n gPack).IsNClique 3 T)
    (hW_ub : ∀ T, 2 * W T ≤ denom)
    (hW_seen : ∀ T, W T ≠ 0 → SeenRankWitness n seenMask T)
    (hok : loopLPGroupRanks (choose3Fast n) (gEdgeMask gPack) cnt rp grpAdd seenMask =
      some (grpAddOut, seenMaskOut)) :
    ∃ W' : Finset (Fin n) → ℕ,
      (∀ T, W' T ≠ 0 → (packedToSimpleGraph n gPack).IsNClique 3 T) ∧
      (∀ T, 2 * W' T ≤ denom) ∧
      (∀ T, W' T ≠ 0 → SeenRankWitness n seenMaskOut T) ∧
      (∑ T : Finset (Fin n), W' T) = (∑ T : Finset (Fin n), W T) + w * cnt ∧
      packSlots 16 (choose2Fast n) (loadSlot W') + w * grpAdd =
        packSlots 16 (choose2Fast n) (loadSlot W) + w * grpAddOut := by
  induction cnt generalizing rp grpAdd seenMask W with
  | zero =>
    rw [loopLPGroupRanks_zero] at hok
    cases hrp : Nat.beq rp 0 with
    | false => rw [hrp] at hok; cases hok
    | true =>
      rw [hrp] at hok
      injection hok with hpair
      injection hpair with hga hsm
      subst hga; subst hsm
      exact ⟨W, hW_clq, hW_ub, hW_seen, by omega, rfl⟩
  | succ rem ih =>
    rw [loopLPGroupRanks_succ] at hok
    rw [forceNat_eq] at hok
    set rk := rp &&& 511
    cases hskip : (Nat.ble (choose3Fast n) rk || !Nat.beq (((seenMask >>> rk) &&& 1)) 0) with
    | true => rw [hskip] at hok; cases hok
    | false =>
      rw [hskip] at hok
      dsimp only at hok
      rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at hskip
      have hrk_lt : rk < choose3Fast n := natBle_eq_false_iff.mp hskip.1
      have hseen0 : seenMask.testBit rk = false :=
        (beq_shift_and_one_zero_iff seenMask rk).mp hskip.2
      obtain ⟨tPack, hget, hab, hbc, hcn, htem, htla⟩ := triTrie13_entry_spec hn13 hrk_lt
      rw [hget] at hok
      dsimp only at hok
      cases hdisj : Nat.beq (gEdgeMask gPack &&& triEdgeMask tPack) 0 with
      | false => rw [hdisj] at hok; cases hok
      | true =>
        rw [hdisj] at hok
        dsimp only at hok
        simp only [forceNat_eq] at hok
        have hand0 : gEdgeMask gPack &&& triEdgeMask tPack = 0 := Nat.eq_of_beq_eq_true hdisj
        let T₀ := triSetOfPack tPack hcn hab hbc
        -- Verify T₀ is a 3-clique in packedToSimpleGraph n gPack
        have hT₀_clq : (packedToSimpleGraph n gPack).IsNClique 3 T₀ := by
          let u : Fin n := ⟨triA tPack, by omega⟩
          let v : Fin n := ⟨triB tPack, by omega⟩
          let z : Fin n := ⟨triC tPack, hcn⟩
          have huv : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
          have huz : u ≠ z := Fin.ne_of_val_ne (by dsimp [u, z]; omega)
          have hvz : v ≠ z := Fin.ne_of_val_ne (by dsimp [v, z]; omega)
          have hbit0 : ∀ e_rk, (triEdgeMask tPack).testBit e_rk = true →
              (gEdgeMask gPack).testBit e_rk = false := by
            intro e_rk hte
            have h0 : (gEdgeMask gPack &&& triEdgeMask tPack).testBit e_rk = false := by
              rw [hand0]; exact Nat.zero_testBit e_rk
            rw [Nat.testBit_and, hte, Bool.and_true] at h0
            exact h0
          have hadj_pair : ∀ (x y : Fin n), x.1 < y.1 →
              (triEdgeMask tPack).testBit (pairRankOrd x.1 y.1) = true →
              (packedToSimpleGraph n gPack).Adj x y := by
            intro x y hxy hte
            have hne : x ≠ y := Fin.ne_of_val_ne (by omega)
            have hrk78 : pairRank x.1 y.1 < 78 :=
              (pairRank_lt (Fin.val_ne_of_ne hne) x.2 y.2).trans_le (choose2Fast_mono hn13)
            refine ⟨hne, ?_⟩
            rw [gIsMissing_eq_testBit_gEdgeMask hrk78, pairRank_eq_ord hxy]
            exact hbit0 _ hte
          have h01 : (packedToSimpleGraph n gPack).Adj u v := by
            refine hadj_pair u v hab ?_
            dsimp [u, v]; rw [htem]; simp [Nat.testBit_or]
          have h02 : (packedToSimpleGraph n gPack).Adj u z := by
            refine hadj_pair u z (lt_trans hab hbc) ?_
            dsimp [u, z]; rw [htem]; simp [Nat.testBit_or]
          have h12 : (packedToSimpleGraph n gPack).Adj v z := by
            refine hadj_pair v z hbc ?_
            dsimp [v, z]; rw [htem]; simp [Nat.testBit_or]
          exact SimpleGraph.is3Clique_iff.mpr ⟨u, v, z, h01, h02, h12, rfl⟩
        -- Verify W T₀ = 0 using seenMask.testBit rk = false and rank injectivity!
        have hWT₀ : W T₀ = 0 := by
          by_contra hne0
          obtain ⟨rk', hrk'_lt, hseen', tp', hc', hab', hbc', hget', hTeq⟩ := hW_seen T₀ hne0
          obtain ⟨ha_eq, hb_eq, hc_eq⟩ :=
            triSetOfPack_eq_imp_coords_eq hcn hab hbc hc' hab' hbc' hTeq
          have h286 : choose3Fast n ≤ 286 := by
            rw [choose3Fast_eq_choose]
            exact (Nat.choose_le_choose 3 hn13).trans (by decide)
          have hrk_eq : rk = rk' := by
            rw [triTrie13_rank_eq (lt_of_lt_of_le hrk_lt h286) hget,
              triTrie13_rank_eq (lt_of_lt_of_le hrk'_lt h286) hget', ha_eq, hb_eq, hc_eq]
          subst hrk_eq
          rw [hseen0] at hseen'; cases hseen'
        let W₁ : Finset (Fin n) → ℕ := fun T ↦ W T + (if T = T₀ then w else 0)
        have hW₁_clq : ∀ T, W₁ T ≠ 0 → (packedToSimpleGraph n gPack).IsNClique 3 T := by
          intro T hne
          by_cases hT : T = T₀
          · subst hT; exact hT₀_clq
          · simp only [W₁, hT, ↓reduceIte, Nat.add_zero] at hne
            exact hW_clq T hne
        have hW₁_ub : ∀ T, 2 * W₁ T ≤ denom := by
          intro T
          by_cases hT : T = T₀
          · subst hT; simp only [W₁, ↓reduceIte, hWT₀, Nat.zero_add]; exact hw2
          · simp only [W₁, hT, ↓reduceIte, Nat.add_zero]; exact hW_ub T
        have hW₁_seen : ∀ T, W₁ T ≠ 0 → SeenRankWitness n (seenMask ||| (1 <<< rk)) T := by
          intro T hne
          by_cases hT : T = T₀
          · subst hT
            refine ⟨rk, hrk_lt, ?_, tPack, hcn, hab, hbc, hget, rfl⟩
            simp [Nat.testBit_or]
          · simp only [W₁, hT, ↓reduceIte, Nat.add_zero] at hne
            obtain ⟨rk', hrk'_lt, hseen', rest⟩ := hW_seen T hne
            refine ⟨rk', hrk'_lt, ?_, rest⟩
            simp [Nat.testBit_or, hseen']
        have hW₁_sum : (∑ T : Finset (Fin n), W₁ T) = (∑ T : Finset (Fin n), W T) + w := by
          dsimp [W₁]
          rw [Finset.sum_add_distrib]
          congr 1
          simp
        have hW₁_pack := packSlots_loadSlot_add_tri W w hab hbc hcn htla
        obtain ⟨W', hclq', hub', hseen', hsum', hpack'⟩ :=
          ih W₁ hW₁_clq hW₁_ub hW₁_seen hok
        refine ⟨W', hclq', hub', hseen', ?_, ?_⟩
        · rw [hsum', hW₁_sum]; ring
        · dsimp only at hW₁_pack
          have : packSlots 16 (choose2Fast n) (loadSlot W') + w * grpAdd + w * triLoadAdd tPack =
              packSlots 16 (choose2Fast n) (loadSlot W) + w * grpAddOut + w * triLoadAdd tPack := by
            calc
              packSlots 16 (choose2Fast n) (loadSlot W') + w * grpAdd + w * triLoadAdd tPack
                  = packSlots 16 (choose2Fast n) (loadSlot W') + w * (grpAdd + triLoadAdd tPack) := by
                    ring
              _ = packSlots 16 (choose2Fast n) (loadSlot W₁) + w * grpAddOut := hpack'
              _ = packSlots 16 (choose2Fast n) (loadSlot W) + w * grpAddOut +
                    w * triLoadAdd tPack := by rw [hW₁_pack]; ring
          omega

private lemma loopLPGroupsWord_zero (denom maxTriRk edgeMask loadsPack sumW seenMask : ℕ)
    (cs : List ℕ) :
    loopLPGroupsWord denom maxTriRk edgeMask 0 loadsPack sumW seenMask cs =
      some (loadsPack, sumW, cs) := rfl

private lemma loopLPGroupsWord_succ (denom maxTriRk edgeMask gRem loadsPack sumW seenMask : ℕ)
    (cs : List ℕ) :
    loopLPGroupsWord denom maxTriRk edgeMask (gRem + 1) loadsPack sumW seenMask cs =
      (match cs with
       | [] => none
       | gw :: cs1 =>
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
                       loopLPGroupsWord denom maxTriRk edgeMask gRem loadsPack' sumW' seenMask' cs1) := rfl

lemma loopLPGroupsWord_sound {n gPack denom gRem loadsPack sumW seenMask loadsOut sumOut : ℕ}
    {cs csOut : List ℕ}
    (hn13 : n ≤ 13)
    (W : Finset (Fin n) → ℕ)
    (hW_clq : ∀ T, W T ≠ 0 → (packedToSimpleGraph n gPack).IsNClique 3 T)
    (hW_ub : ∀ T, 2 * W T ≤ denom)
    (hW_seen : ∀ T, W T ≠ 0 → SeenRankWitness n seenMask T)
    (hW_sum : (∑ T : Finset (Fin n), W T) = sumW)
    (hsum_le : sumW ≤ 21845)
    (hW_pack : loadsPack = packSlots 16 (choose2Fast n) (loadSlot W))
    (hok : loopLPGroupsWord denom (choose3Fast n) (gEdgeMask gPack)
      gRem loadsPack sumW seenMask cs = some (loadsOut, sumOut, csOut)) :
    ∃ W' : Finset (Fin n) → ℕ,
      (∀ T, W' T ≠ 0 → (packedToSimpleGraph n gPack).IsNClique 3 T) ∧
      (∀ T, 2 * W' T ≤ denom) ∧
      (∑ T : Finset (Fin n), W' T) = sumOut ∧
      sumOut ≤ 21845 ∧
      loadsOut = packSlots 16 (choose2Fast n) (loadSlot W') := by
  induction gRem generalizing loadsPack sumW seenMask cs W with
  | zero =>
    rw [loopLPGroupsWord_zero] at hok
    injection hok with h1
    rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    exact ⟨W, hW_clq, hW_ub, hW_sum, hsum_le, hW_pack⟩
  | succ rem ih =>
    rw [loopLPGroupsWord_succ] at hok
    cases cs with
    | nil => cases hok
    | cons gw cs1 =>
      dsimp only at hok
      simp only [forceNat_eq] at hok
      set w := gw &&& 65535
      set cnt := (gw >>> 16) &&& 65535
      cases hgw : (natBlt 0 w && Nat.ble (2 * w) denom && natBlt 0 cnt) with
      | false => rw [hgw] at hok; cases hok
      | true =>
        rw [hgw] at hok
        dsimp only at hok
        simp only [Bool.and_eq_true] at hgw
        have hw2 : 2 * w ≤ denom := natBle_eq_true_iff.mp hgw.1.2
        cases hgrp : loopLPGroupRanks (choose3Fast n) (gEdgeMask gPack) cnt (gw >>> 32) 0 seenMask with
        | none => rw [hgrp] at hok; cases hok
        | some pair =>
          rcases pair with ⟨grpAdd, seenMask'⟩
          rw [hgrp] at hok
          dsimp only at hok
          cases hcap : natBlt 21845 (sumW + w * cnt) with
          | true => rw [hcap] at hok; cases hok
          | false =>
            rw [hcap] at hok
            dsimp only at hok
            have hsum'_le : sumW + w * cnt ≤ 21845 := by
              by_contra hgt
              have : natBlt 21845 (sumW + w * cnt) = true := natBlt_eq_true_iff.mpr (by omega)
              rw [hcap] at this; cases this
            obtain ⟨W₁, hclq₁, hub₁, hseen₁, hsum₁, hpack₁⟩ :=
              loopLPGroupRanks_sound hn13 hw2 W hW_clq hW_ub hW_seen hgrp
            rw [Nat.mul_zero, Nat.add_zero, ← hW_pack] at hpack₁
            rw [hW_sum] at hsum₁
            exact ih W₁ hclq₁ hub₁ hseen₁ hsum₁ hsum'_le hpack₁.symm hok

/-- **Soundness of `verifyOneLPCertWord`**: any accepted LP certificate word sequence produces a
valid rational fractional triangle packing `w : Finset (Fin n) → ℝ≥0` with triangle weights
$\le 1 / 2$ and uncovered weight $\le a$. -/
theorem verifyOneLPCertWord_sound {n a m idx gPack : ℕ} {cs cs' : List ℕ}
    (hn13 : n ≤ 13) (hwf : checkPackedGraphWF m gPack = true)
    (hok : verifyOneLPCertWord n a m idx gPack cs = some cs') :
    ∃ w : Finset (Fin n) → ℝ≥0,
      IsBoundedUncoveredPacking (packedToSimpleGraph n gPack) (1 / 2) (a : ℝ) w := by
  cases cs with
  | nil => unfold verifyOneLPCertWord at hok; cases hok
  | cons hdr cs1 =>
    unfold verifyOneLPCertWord at hok
    simp only [forceNat_eq] at hok
    set gIdx := hdr &&& 0xffffff
    set denom := (hdr >>> 24) &&& 65535
    set nGroups := hdr >>> 40
    cases hbad : (!Nat.beq gIdx idx || !Nat.beq (gNumEdges gPack) m || natBlt n (gK gPack) ||
          Nat.beq denom 0 || natBlt 21845 denom) with
    | true => rw [hbad] at hok; cases hok
    | false =>
      rw [hbad] at hok
      dsimp only at hok
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
      rcases hbad with ⟨⟨⟨⟨_, _⟩, hkn_b⟩, hden0_b⟩, _⟩
      have hkn : gK gPack ≤ n := by
        by_contra hgt
        have : natBlt n (gK gPack) = true := natBlt_eq_true_iff.mpr (by omega)
        rw [hkn_b] at this; cases this
      have hden_pos : 0 < denom := by
        have := natBeq_eq_false_iff.mp hden0_b
        omega
      cases hloop : loopLPGroupsWord denom (choose3Fast n) (gEdgeMask gPack) nGroups 0 0 0 cs1 with
      | none => rw [hloop] at hok; cases hok
      | some trip =>
        rcases trip with ⟨loadsPack, sumW, cs2⟩
        rw [hloop] at hok
        dsimp only at hok
        cases hend : (Nat.ble ((choose2Fast n - m - a) * denom) (3 * sumW) &&
              checkLoads13SWAR (choose2Fast n) denom loadsPack) with
        | false => rw [hend] at hok; cases hok
        | true =>
          rw [Bool.and_eq_true] at hend
          have hcov_le : (choose2Fast n - m - a) * denom ≤ 3 * sumW :=
            natBle_eq_true_iff.mp hend.1
          obtain ⟨W, hW_clq, hW_ub, hW_sum, hsum_le, hW_pack⟩ :=
            loopLPGroupsWord_sound hn13 (fun _ ↦ 0) (by simp) (by simp) (by simp)
              (by simp) (Nat.zero_le _) (by simp [loadSlot_zero]) hloop
          have hM78 : choose2Fast n ≤ 78 := (choose2Fast_mono hn13).trans (by decide)
          have hslot_lt : ∀ i < choose2Fast n, loadSlot W i < 32768 := by
            intro i _
            have hle := loadSlot_le_sum W i
            omega
          have hloads_le : ∀ i < choose2Fast n, loadSlot W i ≤ denom :=
            checkLoads13SWAR_sound hM78 hslot_lt (hW_pack ▸ hend.2)
          set H := packedToSimpleGraph n gPack
          let dNN : ℝ≥0 := (denom : ℝ≥0)
          have hdNN_pos : (0 : ℝ≥0) < dNN := Nat.cast_pos.mpr hden_pos
          have hdR_pos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hden_pos
          let w : Finset (Fin n) → ℝ≥0 := fun T ↦ (W T : ℝ≥0) / dNN
          have hsupp : ∀ T : Finset (Fin n), w T ≠ 0 → H.IsNClique 3 T := by
            intro T hw0
            apply hW_clq T
            intro hW0
            apply hw0
            simp [w, hW0]
          have hload_le1 : ∀ e : Sym2 (Fin n), edgeLoad w e ≤ 1 := by
            intro e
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
            · have he_off : e ∈ offDiagSym2 (Fin n) := mem_offDiagSym2_iff.mpr hdiag
              have hint_le : intSym2Load W e ≤ denom := by
                rw [← loadSlot_eq_intSym2Load W he_off]
                exact hloads_le (sym2Rank e) (sym2Rank_lt he_off)
              exact Nat.cast_le.mpr hint_le
          have hpack : IsFractionalTrianglePacking H w := ⟨hsupp, hload_le1⟩
          have hw_half : ∀ T : Finset (Fin n), (w T : ℝ) ≤ 1 / 2 := by
            intro T
            have hcast : (w T : ℝ) = (W T : ℝ) / (denom : ℝ) := by simp [w, dNN]
            rw [hcast, div_le_div_iff₀ hdR_pos (by norm_num)]
            have h2 : (2 * (W T : ℝ)) ≤ (denom : ℝ) := by exact_mod_cast hW_ub T
            linarith
          have huncov : uncoveredWeight H w ≤ (a : ℝ) := by
            rw [uncoveredWeight_eq_card_sub_three_mul hpack]
            obtain ⟨hmissH, _, _⟩ := packedToSimpleGraph_missing_and_codeg hn13 hkn hwf
            have hcardAdd := card_edgeFinset_add_numMissingEdges H
            rw [Fintype.card_fin, ← choose2Fast_eq_choose, hmissH] at hcardAdd
            have hcardE : H.edgeFinset.card = choose2Fast n - m := by omega
            have hfw : fractionalWeight w = (sumW : ℝ) / (denom : ℝ) := by
              unfold fractionalWeight
              simp only [w, dNN, NNReal.coe_div, NNReal.coe_natCast, ← Finset.sum_div,
                ← Nat.cast_sum, hW_sum]
            have hsub_cast : (H.edgeFinset.card : ℝ) - (a : ℝ) ≤
                ((choose2Fast n - m - a : ℕ) : ℝ) := by
              rw [hcardE]
              by_cases hle : a ≤ choose2Fast n - m
              · rw [Nat.cast_sub hle]
              · have h0 : choose2Fast n - m - a = 0 := by omega
                have hlt : (choose2Fast n - m : ℕ) < a := by omega
                have hltR : ((choose2Fast n - m : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast hlt
                rw [h0]; push_cast; linarith
            have hcovR : ((choose2Fast n - m - a : ℕ) : ℝ) * (denom : ℝ) ≤ 3 * (sumW : ℝ) := by
              exact_mod_cast hcov_le
            have hmul : ((H.edgeFinset.card : ℝ) - (a : ℝ)) * (denom : ℝ) ≤
                (3 * fractionalWeight w) * (denom : ℝ) := by
              calc
                ((H.edgeFinset.card : ℝ) - (a : ℝ)) * (denom : ℝ)
                    ≤ ((choose2Fast n - m - a : ℕ) : ℝ) * (denom : ℝ) :=
                      mul_le_mul_of_nonneg_right hsub_cast hdR_pos.le
                _ ≤ 3 * (sumW : ℝ) := hcovR
                _ = (3 * fractionalWeight w) * (denom : ℝ) := by
                      rw [hfw]; field_simp [hdR_pos.ne']
            have hle3 : (H.edgeFinset.card : ℝ) - (a : ℝ) ≤ 3 * fractionalWeight w :=
              le_of_mul_le_mul_right hmul hdR_pos
            linarith
          exact ⟨w, hpack, hw_half, huncov⟩

/-- Combine `LPRangeVerified`, `LayerRangeWF`, and an explicit vertex permutation equivalence to
obtain `IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w`. -/
theorem lpRangeVerified_sound {n a m kCap degCap count idx gPack : ℕ} {layerM : NatTrie}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn13 : n ≤ 13)
    (hlwf : LayerRangeWF m layerM 0 count)
    (hlp : LPRangeVerified n a m kCap degCap layerM 0 count)
    (hidx : idx < count)
    (hget : layerM.get? idx = some gPack)
    (φ : Fin n ≃ Fin n)
    (hφ : ∀ x y : Fin n, G.Adj x y ↔ (packedToSimpleGraph n gPack).Adj (φ x) (φ y))
    (hkn : gK gPack ≤ n)
    (hk_le : gK gPack ≤ kCap)
    (hdeg_le : ∀ u : Fin n, codeg G u ≤ degCap) :
    ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
  obtain ⟨gp1, hget1, hwf⟩ := hlwf idx (Nat.zero_le _) (by omega)
  rw [hget] at hget1; injection hget1 with hgp1; subst hgp1
  obtain ⟨gp2, hget2, hcov⟩ := hlp idx (Nat.zero_le _) (by omega)
  rw [hget] at hget2; injection hget2 with hgp2; subst hgp2
  -- Transfer codeg bound from G to packedToSimpleGraph n gPack via φ.symm
  have hcodeg_H : ∀ x : Fin n, codeg (packedToSimpleGraph n gPack) x ≤ degCap := by
    intro x
    have hEq : codeg (packedToSimpleGraph n gPack) x = codeg G (φ.symm x) := by
      unfold codeg
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      have hImg : (packedToSimpleGraph n gPack)ᶜ.neighborFinset x =
          (Gᶜ.neighborFinset (φ.symm x)).image φ := by
        ext y
        simp only [mem_neighborFinset, compl_adj, Finset.mem_image]
        constructor
        · rintro ⟨hne, hnadj⟩
          refine ⟨φ.symm y, ⟨?_, ?_⟩, φ.apply_symm_apply y⟩
          · exact φ.symm.injective.ne hne
          · rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply]; exact hnadj
        · rintro ⟨z, ⟨hne, hnadj⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · intro h; exact hne (by rw [h, φ.symm_apply_apply])
          · intro hc; apply hnadj; rw [hφ, φ.apply_symm_apply]; exact hc
      rw [hImg, Finset.card_image_of_injective _ φ.injective]
    rw [hEq]
    exact hdeg_le (φ.symm x)
  have hmd_le : gMaxDeg gPack ≤ degCap := gMaxDeg_le_of_codeg_le hn13 hkn hwf hcodeg_H
  rcases hcov with hk_gt | hd_gt | ⟨cs, cs', hcert⟩
  · omega
  · omega
  · obtain ⟨wH, hwH⟩ := verifyOneLPCertWord_sound hn13 hwf hcert
    exact IsBoundedUncoveredPacking.of_perm_iso φ hφ hwH

end LPCertSoundness

end Erdos76
