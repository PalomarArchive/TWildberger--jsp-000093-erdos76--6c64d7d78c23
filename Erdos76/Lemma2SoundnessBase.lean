module

public import Erdos76.Lemma2RangeProps
public import Erdos76.Lemma1SoundnessLP
public import Erdos76.Pentagon
public import Erdos76.AlmostBipSmallN

/-!
# Soundness of `Lemma2Checker` Part I: SWAR Loads, Subtemplate Isomorphism, Pentagon-17 & $L_{18}$ Cover

Proves (`0` `sorry`s, `0` `native_decide`, standard axioms only):
1. `trieGet_eq_get?`, `packSlots_sub`, `ones16Spec_eq_packSlots`, `hi16Spec_eq_packSlots`, and
   `checkLoadsSWAR_sound`.
2. Partial 2-coloring semantics (`RespectsMasks rMask bMask G`), symmetric $18 \times 18$ bit-matrix
   invariant (`SymMatSound`), `buildSymMat_sound`, and `tag = 0` edge branching.
3. Isomorphism invariance (`nuStar_comap_equiv`, `fpack_comap_equiv`), `checkPermUltra_sound`,
   `checkRowJointU_sound`, `checkMasksJoint_sound`, and `checkSubIsoJoint_sound` (`tag = 2, 5`).
4. `IsInPentagonFamily17` complement/isomorphism invariance and `checkPentagon17Word_sound` (`tag = 3`).
5. `checkOneL18Cover_sound` and `l18CoverRangeVerified_sound` (`658` complete templates at $N = 18$).
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker Erdos76.Lemma2Checker
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. `trieGet`, `packSlots_sub`, and `O(1)` SWAR `checkLoadsSWAR_sound` -/

section SWARAndTries

lemma trieGet_eq_get? (t : NatTrie) (idx : ℕ) : trieGet t idx = t.get? idx := by
  induction t generalizing idx with
  | empty => rfl
  | leaf v =>
      cases idx <;> rfl
  | node v l r ihl ihr =>
      cases idx with
      | zero => rfl
      | succ m =>
          change @Bool.casesOn (fun _ => Option Nat) (Nat.beq (m &&& 1) 0)
            (trieGet r (m >>> 1)) (trieGet l (m >>> 1)) = (NatTrie.node v l r).get? (m + 1)
          unfold NatTrie.get?
          cases hb : Nat.beq (m &&& 1) 0
          · dsimp only
            rw [forceNat_eq, ihr]
          · dsimp only
            rw [forceNat_eq, ihl]

lemma packSlots_sub {B M : ℕ} {f g : ℕ → ℕ} (hfg : ∀ i < M, g i ≤ f i) :
    packSlots B M (fun i ↦ f i - g i) = packSlots B M f - packSlots B M g := by
  have hadd : packSlots B M (fun i ↦ f i - g i) + packSlots B M g = packSlots B M f := by
    rw [← packSlots_add]
    exact packSlots_congr fun i hi ↦ Nat.sub_add_cancel (hfg i hi)
  omega

lemma ones16Spec_eq_packSlots (M : ℕ) :
    ones16Spec M = packSlots 16 M (fun _ ↦ 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
      rw [ones16Spec, ih]
      unfold packSlots
      rw [Finset.sum_range_succ, Nat.shiftLeft_eq]

lemma hi16Spec_eq_packSlots (M : ℕ) :
    hi16Spec M = packSlots 16 M (fun _ ↦ 32768) := by
  induction M with
  | zero => rfl
  | succ m ih =>
      rw [hi16Spec, ih]
      unfold packSlots
      rw [Finset.sum_range_succ, Nat.shiftLeft_eq, Nat.one_mul, pow_add]
      have h15 : (2 : ℕ) ^ 15 = 32768 := by decide
      rw [h15, mul_comm (2 ^ (16 * m)) 32768]

lemma two_pow_le_of_testBit_true {x k : ℕ} (h : x.testBit k = true) : 2 ^ k ≤ x := by
  by_contra hlt
  have hdiv : x >>> k = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  have h0 : x.testBit (k + 0) = false := by
    rw [← Nat.testBit_shiftRight, hdiv]
    rfl
  rw [Nat.add_zero, h] at h0
  cases h0

lemma testBit_15_of_shift_and_65535 (x i : ℕ) :
    (((x >>> (16 * i)) &&& (2 ^ 16 - 1)).testBit 15) = x.testBit (16 * i + 15) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  have h15 : decide (15 < 16) = true := by decide
  rw [h15, Bool.true_and, Nat.testBit_shiftRight]

theorem checkLoadsSWAR_sound {M denom : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < M, f i < 32768)
    (hok : checkLoadsSWAR (16 * M) (hi16Spec M) (ones16Spec M) denom (packSlots 16 M f) = true) :
    ∀ i < M, f i ≤ denom := by
  unfold checkLoadsSWAR at hok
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
          (((hi16Spec M + denom * ones16Spec M) - packSlots 16 M f) &&& hi16Spec M) = hi16Spec M :=
        Nat.eq_of_beq_eq_true hdom
      let g : ℕ → ℕ := fun i ↦ 32768 + denom - f i
      have hg_lt : ∀ k < M, g k < 2 ^ 16 := by
        intro k _
        dsimp [g]
        omega
      have hsum_eq :
          (hi16Spec M + denom * ones16Spec M) - packSlots 16 M f = packSlots 16 M g := by
        rw [hi16Spec_eq_packSlots, ones16Spec_eq_packSlots, packSlots_const_mul]
        have h1 : packSlots 16 M (fun _ ↦ 32768) + packSlots 16 M (fun _ ↦ denom * 1) =
            packSlots 16 M (fun _ ↦ 32768 + denom) := by
          rw [← packSlots_add]
          simp
        rw [h1]
        have hle : ∀ k < M, f k ≤ 32768 + denom := fun k hk ↦ by have := hf k hk; omega
        exact (packSlots_sub (f := fun _ ↦ 32768 + denom) (g := f) hle).symm
      rw [hsum_eq] at hsub_and
      intro i hi
      have hhi_bit : (hi16Spec M).testBit (16 * i + 15) = true := by
        rw [hi16Spec_eq_packSlots, ← testBit_15_of_shift_and_65535,
          packSlots_extract (fun _ _ ↦ by decide) hi]
        decide
      have hg_pack_bit : (packSlots 16 M g).testBit (16 * i + 15) = true := by
        have htb := congrArg (fun x ↦ x.testBit (16 * i + 15)) hsub_and
        rw [Nat.testBit_and, hhi_bit, Bool.and_true] at htb
        exact htb
      have hgi_bit : (g i).testBit 15 = true := by
        have hex := packSlots_extract hg_lt hi
        rw [← hex, testBit_15_of_shift_and_65535]
        exact hg_pack_bit
      have h32_le : 2 ^ 15 ≤ g i := two_pow_le_of_testBit_true hgi_bit
      have hfi := hf i hi
      dsimp [g] at h32_le
      omega

end SWARAndTries

/-! ### 2. Partial 2-Coloring Semantics (`RespectsMasks`), `SymMatSound` & `buildSymMat_sound` -/

section MasksAndSymMat

/-- A graph `G : SimpleGraph (Fin N)` respects partial red/blue edge bitmasks `(rMask, bMask)` if
every set bit of `rMask` forces a red edge (`G.Adj`) and every set bit of `bMask` forces a blue edge
(`¬ G.Adj`, equivalently `Gᶜ.Adj`). -/
def RespectsMasks {N : ℕ} (rMask bMask : ℕ) (G : SimpleGraph (Fin N)) : Prop :=
  (∀ u v : Fin N, u.1 < v.1 → rMask.testBit (pairRankOrd u.1 v.1) = true → G.Adj u v) ∧
  (∀ u v : Fin N, u.1 < v.1 → bMask.testBit (pairRankOrd u.1 v.1) = true → ¬ G.Adj u v)

lemma RespectsMasks.adj_of_rMask {N rMask bMask : ℕ} {G : SimpleGraph (Fin N)}
    (h : RespectsMasks rMask bMask G) {u v : Fin N} (hne : u ≠ v)
    (hbit : rMask.testBit (pairRank u.1 v.1) = true) : G.Adj u v := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rw [pairRank_eq_ord hlt] at hbit
    exact h.1 u v hlt hbit
  · rw [pairRank_comm, pairRank_eq_ord hgt] at hbit
    exact (h.1 v u hgt hbit).symm

lemma RespectsMasks.not_adj_of_bMask {N rMask bMask : ℕ} {G : SimpleGraph (Fin N)}
    (h : RespectsMasks rMask bMask G) {u v : Fin N} (hne : u ≠ v)
    (hbit : bMask.testBit (pairRank u.1 v.1) = true) : ¬ G.Adj u v := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rw [pairRank_eq_ord hlt] at hbit
    exact h.2 u v hlt hbit
  · rw [pairRank_comm, pairRank_eq_ord hgt] at hbit
    exact fun hadj ↦ h.2 v u hgt hbit hadj.symm

lemma RespectsMasks.compl_adj_of_bMask {N rMask bMask : ℕ} {G : SimpleGraph (Fin N)}
    (h : RespectsMasks rMask bMask G) {u v : Fin N} (hne : u ≠ v)
    (hbit : bMask.testBit (pairRank u.1 v.1) = true) : Gᶜ.Adj u v :=
  (compl_adj G u v).mpr ⟨hne, h.not_adj_of_bMask hne hbit⟩

lemma respectsMasks_compl_iff {N rMask bMask : ℕ} {G : SimpleGraph (Fin N)} :
    RespectsMasks bMask rMask Gᶜ ↔ RespectsMasks rMask bMask G := by
  constructor
  · intro h
    refine ⟨fun u v hlt hr ↦ ?_, fun u v hlt hb hadj ↦ ?_⟩
    · have hne : u ≠ v := Fin.ne_of_val_ne (by omega)
      by_contra hnot
      exact h.2 u v hlt hr ((compl_adj G u v).mpr ⟨hne, hnot⟩)
    · exact ((compl_adj G u v).mp (h.1 u v hlt hb)).2 hadj
  · intro h
    refine ⟨fun u v hlt hb ↦ ?_, fun u v hlt hr hcadj ↦ ?_⟩
    · exact (compl_adj G u v).mpr ⟨Fin.ne_of_val_ne (by omega), h.2 u v hlt hb⟩
    · exact ((compl_adj G u v).mp hcadj).2 (h.1 u v hlt hr)

lemma RespectsMasks.mono {N r₁ r₂ b₁ b₂ : ℕ} {G : SimpleGraph (Fin N)}
    (h : RespectsMasks r₂ b₂ G)
    (hr : ∀ k, r₁.testBit k = true → r₂.testBit k = true)
    (hb : ∀ k, b₁.testBit k = true → b₂.testBit k = true) :
    RespectsMasks r₁ b₁ G :=
  ⟨fun u v hlt hbit ↦ h.1 u v hlt (hr _ hbit),
   fun u v hlt hbit ↦ h.2 u v hlt (hb _ hbit)⟩

lemma respectsMasks_zero {N : ℕ} (G : SimpleGraph (Fin N)) : RespectsMasks 0 0 G :=
  ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩

/-- Invariant relating a `153`-bit edge mask `mask` on `Fin N` (`N ≤ 18`) to its `18 × 18`
symmetric adjacency bit-matrix `mat` (`324` bits). -/
def SymMatSound (N mask mat : ℕ) : Prop :=
  mask >>> choose2Fast N = 0 ∧
  ∀ u v : ℕ, u < 18 → v < 18 →
    (mat.testBit (18 * u + v) = true ↔
      u ≠ v ∧ u < N ∧ v < N ∧ mask.testBit (pairRank u v) = true)

lemma testBit_false_of_shiftRight_eq_zero {x cap k : ℕ}
    (h0 : x >>> cap = 0) (hk : cap ≤ k) : x.testBit k = false := by
  have heq : k = cap + (k - cap) := by omega
  rw [heq, ← Nat.testBit_shiftRight, h0]
  exact Nat.zero_testBit _

lemma symBit18_testBit_iff {N prk symBit u v : ℕ}
    (hN : N ≤ 18) (hprk : prk < choose2Fast N)
    (hsym : trieGet pairSymTrie18 prk = some symBit)
    (hu18 : u < 18) (hv18 : v < 18) :
    symBit.testBit (18 * u + v) = true ↔
      u ≠ v ∧ u < N ∧ v < N ∧ pairRank u v = prk := by
  obtain ⟨pPack, _, hsym_eq, huv_p, hvN_p, hrk_p, _, _⟩ := pairTrie18_entry_spec hN hprk
  rw [hsym] at hsym_eq
  injection hsym_eq with hsb
  subst hsb
  set u₀ := pair18U pPack
  set v₀ := pair18V pPack
  rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h1 | h2
    · have hu_eq : u = u₀ := by omega
      have hv_eq : v = v₀ := by omega
      subst hu_eq; subst hv_eq
      exact ⟨by omega, by omega, hvN_p, by rw [pairRank_eq_ord huv_p, hrk_p]⟩
    · have hu_eq : u = v₀ := by omega
      have hv_eq : v = u₀ := by omega
      subst hu_eq; subst hv_eq
      exact ⟨by omega, hvN_p, by omega, by rw [pairRank_comm, pairRank_eq_ord huv_p, hrk_p]⟩
  · rintro ⟨hne, huN, hvN, hrk⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [pairRank_eq_ord hlt, ← hrk_p] at hrk
      obtain ⟨rfl, rfl⟩ := pairRankOrd_inj hlt huv_p hrk
      exact Or.inl rfl
    · rw [pairRank_comm, pairRank_eq_ord hgt, ← hrk_p] at hrk
      obtain ⟨rfl, rfl⟩ := pairRankOrd_inj hgt huv_p hrk
      exact Or.inr rfl

lemma symMatSound_or_bit {N mask mat prk symBit : ℕ}
    (hN : N ≤ 18) (hprk : prk < choose2Fast N)
    (hsym : trieGet pairSymTrie18 prk = some symBit)
    (hmat : SymMatSound N mask mat) :
    SymMatSound N (mask ||| (1 <<< prk)) (mat ||| symBit) := by
  refine ⟨?_, fun u v hu18 hv18 ↦ ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, Nat.testBit_shiftRight, Nat.testBit_or,
      ← Nat.testBit_shiftRight, hmat.1, Nat.zero_testBit, Bool.false_or, testBit_one_shiftLeft]
    simp [show prk ≠ choose2Fast N + k by omega]
  · rw [Nat.testBit_or, Bool.or_eq_true, hmat.2 u v hu18 hv18,
      symBit18_testBit_iff hN hprk hsym hu18 hv18]
    constructor
    · rintro (⟨hne, huN, hvN, hm⟩ | ⟨hne, huN, hvN, hrk⟩)
      · exact ⟨hne, huN, hvN, by simp [Nat.testBit_or, hm]⟩
      · exact ⟨hne, huN, hvN, by rw [Nat.testBit_or, testBit_one_shiftLeft]; simp [hrk]⟩
    · rintro ⟨hne, huN, hvN, hbit⟩
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hbit
      rcases hbit with hm | hrk
      · exact Or.inl ⟨hne, huN, hvN, hm⟩
      · exact Or.inr ⟨hne, huN, hvN, hrk.symm⟩

private noncomputable def buildSymMatLoop (rem : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat)
    (fun _ _ acc => acc)
    (fun _ ih prk m acc =>
      @Bool.casesOn (fun _ => Nat) (Nat.beq m 0)
        (forceNat (prk + 1) fun prk1 =>
         forceNat (m >>> 1) fun m' =>
         @Bool.casesOn (fun _ => Nat) (Nat.beq (m &&& 1) 0)
           (@Option.casesOn Nat (fun _ => Nat) (trieGet pairSymTrie18 prk) acc
             (fun sym => forceNat (acc ||| sym) fun acc' => ih prk1 m' acc'))
           (ih prk1 m' acc))
        acc)
    rem

private lemma buildSymMatLoop_sound {N rem prk mask0 acc : ℕ}
    (hN : N ≤ 18) (hcap : prk + rem ≤ choose2Fast N)
    (hhigh : mask0 >>> (prk + rem) = 0)
    (hacc : SymMatSound N (mask0 &&& ((1 <<< prk) - 1)) acc) :
    SymMatSound N mask0 (buildSymMatLoop rem prk (mask0 >>> prk) acc) := by
  induction rem generalizing prk acc with
  | zero =>
      change SymMatSound N mask0 acc
      have hmask_eq : mask0 &&& ((1 <<< prk) - 1) = mask0 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        apply Nat.mod_eq_of_lt
        by_contra hge
        have hpos : 0 < mask0 / 2 ^ prk := Nat.div_pos (by omega) (Nat.two_pow_pos prk)
        rw [Nat.shiftRight_eq_div_pow, Nat.add_zero] at hhigh
        omega
      rwa [← hmask_eq]
  | succ r ih =>
      have hexp :
          buildSymMatLoop (r + 1) prk (mask0 >>> prk) acc =
          @Bool.casesOn (fun _ => Nat) (Nat.beq (mask0 >>> prk) 0)
            (forceNat (prk + 1) fun prk1 =>
             forceNat ((mask0 >>> prk) >>> 1) fun m' =>
             @Bool.casesOn (fun _ => Nat) (Nat.beq ((mask0 >>> prk) &&& 1) 0)
               (@Option.casesOn Nat (fun _ => Nat) (trieGet pairSymTrie18 prk) acc
                 (fun sym => forceNat (acc ||| sym) fun acc' => buildSymMatLoop r prk1 m' acc'))
               (buildSymMatLoop r prk1 m' acc))
            acc := rfl
      rw [hexp]
      cases hm0 : Nat.beq (mask0 >>> prk) 0 with
      | true =>
          dsimp only
          have hsh0 : mask0 >>> prk = 0 := Nat.eq_of_beq_eq_true hm0
          have hmask_eq : mask0 &&& ((1 <<< prk) - 1) = mask0 := by
            apply Nat.eq_of_testBit_eq
            intro k
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
              Nat.testBit_mod_two_pow]
            by_cases hk : k < prk
            · simp [hk]
            · have hkf : mask0.testBit k = false :=
                testBit_false_of_shiftRight_eq_zero hsh0 (by omega)
              simp [hk, hkf]
          rwa [← hmask_eq]
      | false =>
          dsimp only
          simp only [forceNat_eq]
          have hsh_step : (mask0 >>> prk) >>> 1 = mask0 >>> (prk + 1) := by
            rw [Nat.shiftRight_add]
          rw [hsh_step]
          have hprk_lt : prk < choose2Fast N := by omega
          cases hb0 : Nat.beq ((mask0 >>> prk) &&& 1) 0 with
          | true =>
              dsimp only
              have hbit_f : mask0.testBit prk = false :=
                (beq_shift_and_one_zero_iff mask0 prk).mp hb0
              have hpref_eq :
                  mask0 &&& ((1 <<< (prk + 1)) - 1) = mask0 &&& ((1 <<< prk) - 1) := by
                apply Nat.eq_of_testBit_eq
                intro k
                rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
                  Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, Nat.one_mul,
                  Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
                by_cases hk : k < prk
                · have hk1 : k < prk + 1 := by omega
                  simp [hk, hk1]
                · by_cases heq : k = prk
                  · subst heq; simp [hbit_f]
                  · have h1 : ¬ (k < prk + 1) := by omega
                    simp [hk, h1]
              exact ih (by omega) (by simpa [Nat.add_right_comm, Nat.add_assoc] using hhigh)
                (by rwa [hpref_eq])
          | false =>
              dsimp only
              have hbit_t : mask0.testBit prk = true := by
                cases htb : mask0.testBit prk
                · have := (beq_shift_and_one_zero_iff mask0 prk).mpr htb
                  rw [hb0] at this; cases this
                · rfl
              obtain ⟨pPack, _, hsym, _, _, _, _, _⟩ := pairTrie18_entry_spec hN hprk_lt
              rw [hsym]
              dsimp only
              have hacc' := symMatSound_or_bit hN hprk_lt hsym hacc
              have hpref_eq :
                  (mask0 &&& ((1 <<< prk) - 1)) ||| (1 <<< prk) =
                    mask0 &&& ((1 <<< (prk + 1)) - 1) := by
                apply Nat.eq_of_testBit_eq
                intro k
                rw [Nat.testBit_or, testBit_one_shiftLeft,
                  Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
                  Nat.testBit_mod_two_pow,
                  Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
                  Nat.testBit_mod_two_pow]
                by_cases hk : k < prk
                · have hk1 : k < prk + 1 := by omega
                  have hne : prk ≠ k := by omega
                  simp [hk, hk1, hne]
                · by_cases heq : k = prk
                  · subst heq; simp [hbit_t]
                  · have h1 : ¬ (k < prk + 1) := by omega
                    have hne : prk ≠ k := by omega
                    simp [hk, h1, hne]
              rw [hpref_eq] at hacc'
              exact ih (by omega) (by simpa [Nat.add_right_comm, Nat.add_assoc] using hhigh) hacc'

theorem buildSymMat_sound {N cap mask0 : ℕ}
    (hN : N ≤ 18) (hcap : cap ≤ choose2Fast N) (hhigh : mask0 >>> cap = 0) :
    SymMatSound N mask0 (buildSymMat cap mask0) := by
  have hacc0 : SymMatSound N (mask0 &&& ((1 <<< 0) - 1)) 0 := by
    have h0 : mask0 &&& ((1 <<< 0) - 1) = 0 := by simp
    rw [h0]
    exact ⟨by simp, fun _ _ _ _ ↦ by simp⟩
  simpa [buildSymMat, buildSymMatLoop] using
    buildSymMatLoop_sound hN (prk := 0) (rem := cap) (by omega) (by simpa using hhigh) hacc0

/-- Soundness of `tag = 0` edge-branching on `prk < choose2Fast N`: any graph `G` respecting
`(rMask, bMask)` respects either the red branch `(rMask ||| 2^prk, bMask)` or the blue branch
`(rMask, bMask ||| 2^prk)`. -/
lemma respectsMasks_branch_or {N rMask bMask prk : ℕ} {G : SimpleGraph (Fin N)}
    (hN : N ≤ 18) (hprk : prk < choose2Fast N)
    (hG : RespectsMasks rMask bMask G) :
    RespectsMasks (rMask ||| (1 <<< prk)) bMask G ∨
    RespectsMasks rMask (bMask ||| (1 <<< prk)) G := by
  obtain ⟨pPack, _, _, huv, hvN, hrk, _, _⟩ := pairTrie18_entry_spec hN hprk
  let u₀ : Fin N := ⟨pair18U pPack, by omega⟩
  let v₀ : Fin N := ⟨pair18V pPack, hvN⟩
  by_cases hadj : G.Adj u₀ v₀
  · left
    refine ⟨fun u v hlt hbit ↦ ?_, hG.2⟩
    rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hbit
    rcases hbit with hr | hpeq
    · exact hG.1 u v hlt hr
    · rw [← hrk] at hpeq
      obtain ⟨hu, hv⟩ := pairRankOrd_inj huv hlt hpeq
      have hu' : u₀ = u := Fin.ext hu
      have hv' : v₀ = v := Fin.ext hv
      rwa [← hu', ← hv']
  · right
    refine ⟨hG.1, fun u v hlt hbit ↦ ?_⟩
    rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hbit
    rcases hbit with hb | hpeq
    · exact hG.2 u v hlt hb
    · rw [← hrk] at hpeq
      obtain ⟨hu, hv⟩ := pairRankOrd_inj huv hlt hpeq
      have hu' : u₀ = u := Fin.ext hu
      have hv' : v₀ = v := Fin.ext hv
      rwa [← hu', ← hv']

end MasksAndSymMat

/-! ### 3. Isomorphism Invariance & Joint Row Subtemplate Isomorphism (`checkSubIsoJoint_sound`) -/

section SubIsoSoundness

lemma nuStar_comap_le {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (π : V ≃ W) :
    nuStar (H.comap π) ≤ nuStar H := by
  refine csSup_le (fractionalPackingWeights_nonempty (H.comap π)) ?_
  rintro x ⟨w, hw, rfl⟩
  let mapEquiv : Finset V ≃ Finset W :=
    { toFun := fun T ↦ T.map π.toEmbedding
      invFun := fun S ↦ S.map π.symm.toEmbedding
      left_inv := fun T ↦ by ext a; simp
      right_inv := fun S ↦ by ext b; simp }
  let w' : Finset W → ℝ≥0 := fun S ↦ w (mapEquiv.symm S)
  have hsupp : ∀ S : Finset W, w' S ≠ 0 → H.IsNClique 3 S := by
    intro S hne
    have hcl := hw.1 (mapEquiv.symm S) hne
    have hS_eq : S = (mapEquiv.symm S).map π.toEmbedding := (mapEquiv.apply_symm_apply S).symm
    rw [isNClique_iff]
    refine ⟨fun a ha b hb hab ↦ ?_, by rw [hS_eq, card_map, hcl.card_eq]⟩
    have haS : a ∈ S := ha
    have hbS : b ∈ S := hb
    have ha' : π.symm a ∈ mapEquiv.symm S := by simp [mapEquiv, haS]
    have hb' : π.symm b ∈ mapEquiv.symm S := by simp [mapEquiv, hbS]
    have hab' : π.symm a ≠ π.symm b := π.symm.injective.ne hab
    have hadj := hcl.isClique ha' hb' hab'
    simpa [SimpleGraph.comap_adj] using hadj
  have hload : ∀ e : Sym2 W, edgeLoad w' e ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a = b
      · subst hab
        have h0 : edgeLoad w' s(a, a) = 0 := by
          unfold edgeLoad
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          have hmem := (mem_filter.mp hS).2
          simp [mem_triangleEdges_iff] at hmem
        simp [h0]
      · have heq : edgeLoad w' s(a, b) = edgeLoad w s(π.symm a, π.symm b) := by
          unfold edgeLoad
          simp only [Finset.sum_filter]
          have hiff : ∀ S : Finset W,
              s(a, b) ∈ triangleEdges S ↔
                s(π.symm a, π.symm b) ∈ triangleEdges (mapEquiv.symm S) := by
            intro S
            simp [mapEquiv, mem_triangleEdges_iff, π.symm.injective.ne hab, hab]
          simp_rw [hiff]
          exact Equiv.sum_comp mapEquiv.symm
            (fun T ↦ if s(π.symm a, π.symm b) ∈ triangleEdges T then w T else 0)
        rw [heq]
        exact hw.2 _
  have hpack' : IsFractionalTrianglePacking H w' := ⟨hsupp, hload⟩
  have hfw : fractionalWeight w = fractionalWeight w' := by
    unfold fractionalWeight
    exact (Equiv.sum_comp mapEquiv.symm (fun T ↦ (w T : ℝ))).symm
  rw [hfw]
  exact hpack'.fractionalWeight_le_nuStar

lemma nuStar_comap_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (π : V ≃ W) :
    nuStar (H.comap π) = nuStar H := by
  refine le_antisymm (nuStar_comap_le H π) ?_
  have hcomp : (H.comap π).comap π.symm = H := by
    ext a b
    simp
  simpa [hcomp] using nuStar_comap_le (H.comap π) π.symm

lemma compl_comap_equiv {V W : Type*} (G : SimpleGraph W) (π : V ≃ W) :
    (G.comap π)ᶜ = Gᶜ.comap π := by
  ext a b
  simp [SimpleGraph.comap_adj, SimpleGraph.compl_adj, π.injective.eq_iff]

lemma fpack_comap_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (π : V ≃ W) :
    fpack (G.comap π) = fpack G := by
  unfold fpack
  rw [compl_comap_equiv, nuStar_comap_equiv, nuStar_comap_equiv]

/-- 5-bit slot `k` extracted from a packed permutation word `permPack`. -/
def permAt (permPack k : ℕ) : ℕ :=
  (permPack >>> (5 * k)) &&& 31

lemma testBit_two_pow_sub_one_of_lt {N p : ℕ} (hp : p < N) :
    (2 ^ N - 1).testBit p = true := by
  have hp_lt : 1 <<< p < 2 ^ N := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hp
  have hand : (1 <<< p) &&& (2 ^ N - 1) = 1 <<< p := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hp_lt
  have htb : ((1 <<< p) &&& (2 ^ N - 1)).testBit p = true := by
    rw [hand, testBit_one_shiftLeft]
    simp
  rw [Nat.testBit_and, testBit_one_shiftLeft] at htb
  simpa using htb

private noncomputable def checkPermLoop (N rem : ℕ) : ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool)
    (fun pp s => Nat.beq s ((1 <<< N) - 1) && Nat.beq pp 0)
    (fun _ ih pp s =>
      forceNat (pp &&& 31) fun pi =>
      @Bool.casesOn (fun _ => Bool) (natBlt pi N)
        false
        (forceNat (pp >>> 5) fun pp' =>
         forceNat (s ||| (1 <<< pi)) fun s' =>
         ih pp' s'))
    rem

private lemma checkPermUltra_aux (N permPack : ℕ) :
    ∀ rem idx seen,
      checkPermLoop N rem (permPack >>> (5 * idx)) seen = true →
      (∀ j < rem, permAt permPack (idx + j) < N) ∧
      (∀ p < N, seen.testBit p = true ∨ ∃ j < rem, permAt permPack (idx + j) = p) := by
  intro rem
  induction rem with
  | zero =>
      intro idx seen hok
      change (Nat.beq seen ((1 <<< N) - 1) && Nat.beq (permPack >>> (5 * idx)) 0) = true at hok
      rw [Bool.and_eq_true] at hok
      have hseen : seen = (1 <<< N) - 1 := Nat.eq_of_beq_eq_true hok.1
      refine ⟨fun _ hj ↦ by omega, fun p hp ↦ Or.inl ?_⟩
      rw [hseen, Nat.shiftLeft_eq, Nat.one_mul]
      exact testBit_two_pow_sub_one_of_lt hp
  | succ r ih =>
      intro idx seen hok
      have hexp :
          checkPermLoop N (r + 1) (permPack >>> (5 * idx)) seen =
          (forceNat ((permPack >>> (5 * idx)) &&& 31) fun pi =>
           @Bool.casesOn (fun _ => Bool) (natBlt pi N)
             false
             (forceNat ((permPack >>> (5 * idx)) >>> 5) fun pp' =>
              forceNat (seen ||| (1 <<< pi)) fun s' =>
              checkPermLoop N r pp' s')) := rfl
      rw [hexp] at hok
      simp only [forceNat_eq] at hok
      have hpi_eq : ((permPack >>> (5 * idx)) &&& 31) = permAt permPack idx := rfl
      rw [hpi_eq] at hok
      cases hlt_b : natBlt (permAt permPack idx) N with
      | false => rw [hlt_b] at hok; cases hok
      | true =>
          rw [hlt_b] at hok
          dsimp only at hok
          have hpi_lt : permAt permPack idx < N := natBlt_eq_true_iff.mp hlt_b
          have hsh : (permPack >>> (5 * idx)) >>> 5 = permPack >>> (5 * (idx + 1)) := by
            rw [← Nat.shiftRight_add]; congr 1
          rw [hsh] at hok
          obtain ⟨hbounds, hcov⟩ := ih (idx + 1) (seen ||| (1 <<< permAt permPack idx)) hok
          refine ⟨fun j hj ↦ ?_, fun p hp ↦ ?_⟩
          · cases j with
            | zero => simpa using hpi_lt
            | succ j' =>
                simpa [Nat.add_assoc, Nat.add_comm 1 j'] using
                  hbounds j' (Nat.lt_of_succ_lt_succ hj)
          · rcases hcov p hp with hseen' | ⟨j', hj', heq⟩
            · rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
                decide_eq_true_eq] at hseen'
              rcases hseen' with hs | hpeq
              · exact Or.inl hs
              · exact Or.inr ⟨0, Nat.zero_lt_succ r, by simpa using hpeq⟩
            · refine Or.inr ⟨j' + 1, Nat.succ_lt_succ hj', ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm 1 j'] using heq

theorem checkPermUltra_sound {N permPack : ℕ} (hok : checkPermUltra N permPack = true) :
    ∃ π : Fin N ≃ Fin N, ∀ k : Fin N, (π k).1 = permAt permPack k.1 := by
  have hok0 : checkPermLoop N N (permPack >>> (5 * 0)) 0 = true := by
    simpa [checkPermUltra, checkPermLoop] using hok
  obtain ⟨hbounds, hcov⟩ := checkPermUltra_aux N permPack N 0 0 hok0
  let f : Fin N → Fin N := fun k ↦ ⟨permAt permPack k.1, by simpa using hbounds k.1 k.2⟩
  have hsurj : Function.Surjective f := by
    intro y
    rcases hcov y.1 y.2 with h0 | ⟨j, hj, heq⟩
    · simp at h0
    · exact ⟨⟨j, hj⟩, Fin.ext (by simpa [f] using heq)⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, fun k ↦ rfl⟩

private lemma checkRowJointU_sound {sRowR sRowB permPack : ℕ} :
    ∀ rem uOff rmR rmB,
      checkRowJointU sRowR sRowB rem (permPack >>> (5 * uOff)) rmR rmB = true →
      ∀ j < rem,
        (rmR.testBit j = true → sRowR.testBit (permAt permPack (uOff + j)) = true) ∧
        (rmB.testBit j = true → sRowB.testBit (permAt permPack (uOff + j)) = true) := by
  intro rem
  induction rem with
  | zero =>
      intro _ _ _ _ _ hj; omega
  | succ r ih =>
      intro uOff rmR rmB hok
      have hexp :
          checkRowJointU sRowR sRowB (r + 1) (permPack >>> (5 * uOff)) rmR rmB =
          @Bool.casesOn (fun _ => Bool) (Nat.beq (rmR ||| rmB) 0)
            (forceNat ((permPack >>> (5 * uOff)) &&& 31) fun pu =>
             forceNat ((permPack >>> (5 * uOff)) >>> 5) fun pp' =>
             forceNat (rmR >>> 1) fun rmR' =>
             forceNat (rmB >>> 1) fun rmB' =>
             @Bool.casesOn (fun _ => Bool)
               ((Nat.beq (rmR &&& 1) 0 || Nat.beq ((sRowR >>> pu) &&& 1) 1) &&
                (Nat.beq (rmB &&& 1) 0 || Nat.beq ((sRowB >>> pu) &&& 1) 1))
               false
               (checkRowJointU sRowR sRowB r pp' rmR' rmB'))
            true := rfl
      rw [hexp] at hok
      cases hzero : Nat.beq (rmR ||| rmB) 0 with
      | true =>
          have hor0 : rmR ||| rmB = 0 := Nat.eq_of_beq_eq_true hzero
          intro j _
          have h0 : (rmR ||| rmB).testBit j = false := by rw [hor0]; exact Nat.zero_testBit j
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at h0
          exact ⟨fun h ↦ (by rw [h0.1] at h; cases h), fun h ↦ (by rw [h0.2] at h; cases h)⟩
      | false =>
          rw [hzero] at hok
          dsimp only at hok
          simp only [forceNat_eq] at hok
          set pu := (permPack >>> (5 * uOff)) &&& 31
          cases hchk :
              ((Nat.beq (rmR &&& 1) 0 || Nat.beq ((sRowR >>> pu) &&& 1) 1) &&
               (Nat.beq (rmB &&& 1) 0 || Nat.beq ((sRowB >>> pu) &&& 1) 1)) with
          | false => rw [hchk] at hok; cases hok
          | true =>
              rw [hchk] at hok
              dsimp only at hok
              have hsh : (permPack >>> (5 * uOff)) >>> 5 = permPack >>> (5 * (uOff + 1)) := by
                rw [← Nat.shiftRight_add]; congr 1
              rw [hsh] at hok
              have htail := ih (uOff + 1) (rmR >>> 1) (rmB >>> 1) hok
              rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hchk
              intro j hj
              cases j with
              | zero =>
                  have hpu : pu = permAt permPack uOff := rfl
                  simp only [Nat.add_zero]
                  refine ⟨fun hr0 ↦ ?_, fun hb0 ↦ ?_⟩
                  · rcases hchk.1 with h0 | h1
                    · have : rmR.testBit 0 = false := by
                        simpa using (beq_shift_and_one_zero_iff rmR 0).mp h0
                      rw [hr0] at this; cases this
                    · rw [← hpu]; exact (beq_shift_and_one_one_iff sRowR pu).mp h1
                  · rcases hchk.2 with h0 | h1
                    · have : rmB.testBit 0 = false := by
                        simpa using (beq_shift_and_one_zero_iff rmB 0).mp h0
                      rw [hb0] at this; cases this
                    · rw [← hpu]; exact (beq_shift_and_one_one_iff sRowB pu).mp h1
              | succ j' =>
                  have ht := htail j' (Nat.lt_of_succ_lt_succ hj)
                  have hidx : uOff + 1 + j' = uOff + (j' + 1) := by omega
                  rw [hidx] at ht
                  have hr_sh : (rmR >>> 1).testBit j' = rmR.testBit (j' + 1) := by
                    rw [Nat.testBit_shiftRight, Nat.add_comm]
                  have hb_sh : (rmB >>> 1).testBit j' = rmB.testBit (j' + 1) := by
                    rw [Nat.testBit_shiftRight, Nat.add_comm]
                  exact ⟨fun h ↦ ht.1 (hr_sh.trans h), fun h ↦ ht.2 (hb_sh.trans h)⟩

private noncomputable def checkMasksJointLoop (matR matB permPack rem : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ _ tR tB => Nat.beq (tR ||| tB) 0)
    (fun _ ih vCur ppV tR tB =>
      @Bool.casesOn (fun _ => Bool) (Nat.beq (tR ||| tB) 0)
        (forceNat ((1 <<< vCur) - 1) fun rowBits =>
         forceNat (tR &&& rowBits) fun rmR =>
         forceNat (tB &&& rowBits) fun rmB =>
         forceNat (tR >>> vCur) fun tR' =>
         forceNat (tB >>> vCur) fun tB' =>
         forceNat (vCur + 1) fun v1 =>
         forceNat (ppV >>> 5) fun ppV' =>
         @Bool.casesOn (fun _ => Bool) (Nat.beq (rmR ||| rmB) 0)
           (forceNat (ppV &&& 31) fun pv =>
            forceNat ((matR >>> (18 * pv)) &&& 0x3ffff) fun sRowR =>
            forceNat ((matB >>> (18 * pv)) &&& 0x3ffff) fun sRowB =>
            @Bool.casesOn (fun _ => Bool) (checkRowJointU sRowR sRowB vCur permPack rmR rmB)
              false
              (ih v1 ppV' tR' tB'))
           (ih v1 ppV' tR' tB'))
        true)
    rem

private lemma checkMasksJoint_aux (matR matB permPack tR0 tB0 : ℕ) :
    ∀ rem v,
      checkMasksJointLoop matR matB permPack rem
        v (permPack >>> (5 * v)) (tR0 >>> choose2Fast v) (tB0 >>> choose2Fast v) = true →
      ∀ u w, u < w → v ≤ w → w < v + rem →
        (tR0.testBit (pairRankOrd u w) = true →
          ((matR >>> (18 * permAt permPack w)) &&& 0x3ffff).testBit (permAt permPack u) = true) ∧
        (tB0.testBit (pairRankOrd u w) = true →
          ((matB >>> (18 * permAt permPack w)) &&& 0x3ffff).testBit (permAt permPack u) = true) := by
  intro rem
  induction rem with
  | zero =>
      intro v _ u w _ hvw hw; omega
  | succ r ih =>
      intro v hok
      set tR := tR0 >>> choose2Fast v
      set tB := tB0 >>> choose2Fast v
      have hexp :
          checkMasksJointLoop matR matB permPack (r + 1) v (permPack >>> (5 * v)) tR tB =
          @Bool.casesOn (fun _ => Bool) (Nat.beq (tR ||| tB) 0)
            (forceNat ((1 <<< v) - 1) fun rowBits =>
             forceNat (tR &&& rowBits) fun rmR =>
             forceNat (tB &&& rowBits) fun rmB =>
             forceNat (tR >>> v) fun tR' =>
             forceNat (tB >>> v) fun tB' =>
             forceNat (v + 1) fun v1 =>
             forceNat ((permPack >>> (5 * v)) >>> 5) fun ppV' =>
             @Bool.casesOn (fun _ => Bool) (Nat.beq (rmR ||| rmB) 0)
               (forceNat ((permPack >>> (5 * v)) &&& 31) fun pv =>
                forceNat ((matR >>> (18 * pv)) &&& 0x3ffff) fun sRowR =>
                forceNat ((matB >>> (18 * pv)) &&& 0x3ffff) fun sRowB =>
                @Bool.casesOn (fun _ => Bool) (checkRowJointU sRowR sRowB v permPack rmR rmB)
                  false
                  (checkMasksJointLoop matR matB permPack r v1 ppV' tR' tB'))
               (checkMasksJointLoop matR matB permPack r v1 ppV' tR' tB'))
            true := rfl
      rw [hexp] at hok
      cases hall0 : Nat.beq (tR ||| tB) 0 with
      | true =>
          have hor0 : tR ||| tB = 0 := Nat.eq_of_beq_eq_true hall0
          intro u w huw hvw _
          have hge : choose2Fast v ≤ pairRankOrd u w := by
            have := choose2Fast_mono hvw
            rw [pairRankOrd_eq]; omega
          have hsh_eq : pairRankOrd u w = choose2Fast v + (pairRankOrd u w - choose2Fast v) := by
            omega
          have h0 : (tR ||| tB).testBit (pairRankOrd u w - choose2Fast v) = false := by
            rw [hor0]; exact Nat.zero_testBit _
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at h0
          have hr_f : tR0.testBit (pairRankOrd u w) = false := by
            have h1 := h0.1
            dsimp [tR] at h1
            rwa [Nat.testBit_shiftRight, ← hsh_eq] at h1
          have hb_f : tB0.testBit (pairRankOrd u w) = false := by
            have h2 := h0.2
            dsimp [tB] at h2
            rwa [Nat.testBit_shiftRight, ← hsh_eq] at h2
          exact ⟨fun h ↦ (by rw [hr_f] at h; cases h), fun h ↦ (by rw [hb_f] at h; cases h)⟩
      | false =>
          rw [hall0] at hok
          dsimp only at hok
          simp only [forceNat_eq] at hok
          have hsh_pp : (permPack >>> (5 * v)) >>> 5 = permPack >>> (5 * (v + 1)) := by
            rw [← Nat.shiftRight_add]; congr 1
          have hsh_tR : tR >>> v = tR0 >>> choose2Fast (v + 1) := by
            dsimp [tR]; rw [← Nat.shiftRight_add, choose2Fast_succ]
          have hsh_tB : tB >>> v = tB0 >>> choose2Fast (v + 1) := by
            dsimp [tB]; rw [← Nat.shiftRight_add, choose2Fast_succ]
          rw [hsh_pp, hsh_tR, hsh_tB] at hok
          set rmR := tR &&& ((1 <<< v) - 1)
          set rmB := tB &&& ((1 <<< v) - 1)
          have hrmR_bit : ∀ u < v, rmR.testBit u = tR0.testBit (pairRankOrd u v) := by
            intro u huv
            dsimp [rmR, tR]
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
              Nat.testBit_mod_two_pow, decide_eq_true huv, Bool.true_and,
              Nat.testBit_shiftRight, pairRankOrd_eq]
          have hrmB_bit : ∀ u < v, rmB.testBit u = tB0.testBit (pairRankOrd u v) := by
            intro u huv
            dsimp [rmB, tB]
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
              Nat.testBit_mod_two_pow, decide_eq_true huv, Bool.true_and,
              Nat.testBit_shiftRight, pairRankOrd_eq]
          cases hrow0 : Nat.beq (rmR ||| rmB) 0 with
          | true =>
              rw [hrow0] at hok
              dsimp only at hok
              have hor0 : rmR ||| rmB = 0 := Nat.eq_of_beq_eq_true hrow0
              have htail := ih (v + 1) hok
              intro u w huw hvw hw
              by_cases heq : w = v
              · subst heq
                have h0 : (rmR ||| rmB).testBit u = false := by rw [hor0]; exact Nat.zero_testBit u
                rw [Nat.testBit_or, Bool.or_eq_false_iff, hrmR_bit u huw, hrmB_bit u huw] at h0
                exact ⟨fun h ↦ (by rw [h0.1] at h; cases h), fun h ↦ (by rw [h0.2] at h; cases h)⟩
              · exact htail u w huw (by omega) (by omega)
          | false =>
              rw [hrow0] at hok
              dsimp only at hok
              have hpv : ((permPack >>> (5 * v)) &&& 31) = permAt permPack v := rfl
              rw [hpv] at hok
              set sRowR := (matR >>> (18 * permAt permPack v)) &&& 0x3ffff
              set sRowB := (matB >>> (18 * permAt permPack v)) &&& 0x3ffff
              cases hrow_ok : checkRowJointU sRowR sRowB v permPack rmR rmB with
              | false => rw [hrow_ok] at hok; cases hok
              | true =>
                  rw [hrow_ok] at hok
                  dsimp only at hok
                  have htail := ih (v + 1) hok
                  have hrow_s :=
                    checkRowJointU_sound (sRowR := sRowR) (sRowB := sRowB) (permPack := permPack)
                      v 0 rmR rmB (by simpa using hrow_ok)
                  intro u w huw hvw hw
                  by_cases heq : w = v
                  · subst heq
                    have hu_s := hrow_s u huw
                    simp only [Nat.zero_add, hrmR_bit u huw, hrmB_bit u huw] at hu_s
                    exact hu_s
                  · exact htail u w huw (by omega) (by omega)

theorem checkSubIsoJoint_sound {N matR matB rMask bMask target sw permPack : ℕ}
    {G : SimpleGraph (Fin N)}
    (hN : N ≤ 18)
    (hG : RespectsMasks rMask bMask G)
    (hmatR : SymMatSound N rMask matR)
    (hmatB : SymMatSound N bMask matB)
    (hok : checkSubIsoJoint N (choose2Fast N) matR matB target sw permPack = true) :
    ∃ G' : SimpleGraph (Fin N),
      RespectsMasks (gRMask18 target) (gBMask18 target) G' ∧
      fpack G' = fpack G ∧
      ((∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ G.Adj (π x) (π y)) ∨
       (∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ Gᶜ.Adj (π x) (π y))) := by
  unfold checkSubIsoJoint at hok
  simp only [forceNat_eq] at hok
  set tR := gRMask18 target
  set tB := gBMask18 target
  cases hpre :
      (Nat.beq (target >>> 306) 0 &&
       Nat.beq (tR >>> choose2Fast N) 0 &&
       Nat.beq (tB >>> choose2Fast N) 0 &&
       checkPermUltra N permPack) with
  | false => rw [hpre] at hok; cases hok
  | true =>
      rw [hpre] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hpre
      obtain ⟨π, hπ⟩ := checkPermUltra_sound hpre.2
      set mR := @Bool.casesOn (fun _ => Nat) (Nat.beq sw 1) matR matB
      set mB := @Bool.casesOn (fun _ => Nat) (Nat.beq sw 1) matB matR
      have hm_pair : ∀ u v : Fin N, u.1 < v.1 →
          (tR.testBit (pairRankOrd u.1 v.1) = true → mR.testBit (18 * (π v).1 + (π u).1) = true) ∧
          (tB.testBit (pairRankOrd u.1 v.1) = true → mB.testBit (18 * (π v).1 + (π u).1) = true) := by
        intro u v huv
        have hN_ge2 : 2 ≤ N := by have := v.2; omega
        have hok1 :
            checkMasksJointLoop mR mB permPack
              (N - 1) 1 (permPack >>> (5 * 1)) (tR >>> choose2Fast 1) (tB >>> choose2Fast 1) = true := by
          simpa [checkMasksJoint, checkMasksJointLoop, choose2Fast] using hok
        have hpair := checkMasksJoint_aux mR mB permPack tR tB (N - 1) 1 hok1
          u.1 v.1 huv (by omega) (by have := v.2; omega)
        rw [← hπ u, ← hπ v] at hpair
        have hpu18 : (π u).1 < 18 := lt_of_lt_of_le (π u).2 hN
        have h18mask : (0x3ffff : ℕ) = 2 ^ 18 - 1 := rfl
        have hexR : ((mR >>> (18 * (π v).1)) &&& 0x3ffff).testBit (π u).1 =
            mR.testBit (18 * (π v).1 + (π u).1) := by
          rw [h18mask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
            decide_eq_true hpu18, Bool.true_and, Nat.testBit_shiftRight]
        have hexB : ((mB >>> (18 * (π v).1)) &&& 0x3ffff).testBit (π u).1 =
            mB.testBit (18 * (π v).1 + (π u).1) := by
          rw [h18mask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
            decide_eq_true hpu18, Bool.true_and, Nat.testBit_shiftRight]
        rw [hexR, hexB] at hpair
        exact hpair
      cases hsw : Nat.beq sw 1 with
      | false =>
          have hmR_eq : mR = matR := by dsimp [mR]; rw [hsw]
          have hmB_eq : mB = matB := by dsimp [mB]; rw [hsw]
          refine ⟨G.comap π, ⟨fun u v huv hr ↦ ?_, fun u v huv hb ↦ ?_⟩,
            fpack_comap_equiv G π, Or.inl ⟨π, fun _ _ ↦ Iff.rfl⟩⟩
          · have hbit := (hm_pair u v huv).1 hr
            rw [hmR_eq] at hbit
            have hrm := (hmatR.2 (π v).1 (π u).1
              (lt_of_lt_of_le (π v).2 hN) (lt_of_lt_of_le (π u).2 hN)).mp hbit
            rw [pairRank_comm] at hrm
            exact hG.adj_of_rMask (π.injective.ne (Fin.ne_of_val_ne (by omega))) hrm.2.2.2
          · have hbit := (hm_pair u v huv).2 hb
            rw [hmB_eq] at hbit
            have hbm := (hmatB.2 (π v).1 (π u).1
              (lt_of_lt_of_le (π v).2 hN) (lt_of_lt_of_le (π u).2 hN)).mp hbit
            rw [pairRank_comm] at hbm
            exact hG.not_adj_of_bMask (π.injective.ne (Fin.ne_of_val_ne (by omega))) hbm.2.2.2
      | true =>
          have hmR_eq : mR = matB := by dsimp [mR]; rw [hsw]
          have hmB_eq : mB = matR := by dsimp [mB]; rw [hsw]
          refine ⟨Gᶜ.comap π, ⟨fun u v huv hr ↦ ?_, fun u v huv hb hcadj ↦ ?_⟩,
            (fpack_comap_equiv Gᶜ π).trans (fpack_compl G), Or.inr ⟨π, fun _ _ ↦ Iff.rfl⟩⟩
          · have hbit := (hm_pair u v huv).1 hr
            rw [hmR_eq] at hbit
            have hbm := (hmatB.2 (π v).1 (π u).1
              (lt_of_lt_of_le (π v).2 hN) (lt_of_lt_of_le (π u).2 hN)).mp hbit
            rw [pairRank_comm] at hbm
            exact hG.compl_adj_of_bMask (π.injective.ne (Fin.ne_of_val_ne (by omega))) hbm.2.2.2
          · have hbit := (hm_pair u v huv).2 hb
            rw [hmB_eq] at hbit
            have hrm := (hmatR.2 (π v).1 (π u).1
              (lt_of_lt_of_le (π v).2 hN) (lt_of_lt_of_le (π u).2 hN)).mp hbit
            rw [pairRank_comm] at hrm
            have hadj := hG.adj_of_rMask (π.injective.ne (Fin.ne_of_val_ne (by omega))) hrm.2.2.2
            exact ((compl_adj G (π u) (π v)).mp hcadj).2 hadj

end SubIsoSoundness

/-! ### 4. `IsInPentagonFamily17` Invariance & `checkPentagon17Word_sound` (`tag = 3`) -/

section Pentagon17Soundness

lemma isInPentagonFamily17_compl {G : SimpleGraph (Fin 17)}
    (h : IsInPentagonFamily17 G) : IsInPentagonFamily17 Gᶜ := by
  rcases h with ⟨part, hp, hmem⟩ | ⟨part, hp, heq⟩
  · left
    refine ⟨fun v ↦ 2 * part v, hp.compl_double, ?_⟩
    have hbm : blobMultiset (fun v ↦ 2 * part v) = blobMultiset part :=
      blobMultiset_perm part doubleEquivFin5
    unfold blobMultiset blobSet at hbm
    rw [hbm]
    exact hmem
  · right
    refine ⟨fun v ↦ 2 * part v, hp.compl_double, ?_⟩
    have hbm : blobMultiset (fun v ↦ 2 * part v) = blobMultiset part :=
      blobMultiset_perm part doubleEquivFin5
    unfold blobMultiset blobSet at hbm
    rw [hbm]
    exact heq

lemma isInPentagonFamily17_of_iso {G₁ G₂ : SimpleGraph (Fin 17)}
    (π : Fin 17 ≃ Fin 17) (hπ : ∀ x y : Fin 17, G₁.Adj x y ↔ G₂.Adj (π x) (π y))
    (h : IsInPentagonFamily17 G₂) : IsInPentagonFamily17 G₁ := by
  have hcard_eq : ∀ (part : Fin 17 → Fin 5) (i : Fin 5),
      (Finset.univ.filter (fun v : Fin 17 ↦ part (π v) = i)).card =
        (Finset.univ.filter (fun w : Fin 17 ↦ part w = i)).card := by
    intro part i
    refine Finset.card_bij (fun v _ ↦ π v)
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun w hw ↦ ⟨π.symm w, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hw).2⟩,
        π.apply_symm_apply w⟩)
  rcases h with ⟨part, hp, hmem⟩ | ⟨part, hp, heq⟩
  · left
    refine ⟨fun v ↦ part (π v), ⟨hp.1.comp π.surjective,
      fun u v h14 ↦ (hπ u v).mpr (hp.2.1 (π u) (π v) h14),
      fun u v h23 hadj ↦ hp.2.2 (π u) (π v) h23 ((hπ u v).mp hadj)⟩, ?_⟩
    simpa [hcard_eq part] using hmem
  · right
    obtain ⟨G₂', hG₂', u₀, v₀, huv₀, hflip⟩ := hp
    refine ⟨fun v ↦ part (π v),
      ⟨G₂'.comap π, ⟨hG₂'.1.comp π.surjective,
        fun u v h14 ↦ hG₂'.2.1 (π u) (π v) h14,
        fun u v h23 hadj ↦ hG₂'.2.2 (π u) (π v) h23 hadj⟩,
       π.symm u₀, π.symm v₀, π.symm.injective.ne huv₀, fun u v ↦ ?_⟩, ?_⟩
    · rcases hflip (π u) (π v) with hiff | hsym
      · exact Or.inl ((hπ u v).trans hiff)
      · right
        rw [Sym2.eq_iff] at hsym ⊢
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨π.injective (by simpa using h1), π.injective (by simpa using h2)⟩
        · right; exact ⟨π.injective (by simpa using h1), π.injective (by simpa using h2)⟩
    · simpa [hcard_eq part] using heq

private lemma perm_insertSortedPure (x : ℕ) (ls : List ℕ) :
    (insertSortedPure x ls).Perm (x :: ls) := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      unfold insertSortedPure
      cases Nat.ble x y
      · exact (ih.cons y).trans (List.Perm.swap x y ys)
      · exact List.Perm.refl _

private lemma perm_sortListPure (ls : List ℕ) : (sortListPure ls).Perm ls := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
      unfold sortListPure
      exact (perm_insertSortedPure x (sortListPure xs)).trans (ih.cons x)

private lemma listNatEq_sound {l₁ l₂ : List ℕ} (h : listNatEq l₁ l₂ = true) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases l₂ with
      | nil => cases h
      | cons y ys =>
          unfold listNatEq at h
          rw [Bool.and_eq_true] at h
          rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

private lemma countPentBlobsLoop_sound (pentPack : ℕ) :
    ∀ rem a0 a1 a2 a3 a4 c0 c1 c2 c3 c4,
      countPentBlobsLoop pentPack rem a0 a1 a2 a3 a4 = some (c0, c1, c2, c3, c4) →
      (∀ v < rem, pentBlobAt pentPack v < 5) ∧
      c0 = a0 + ((Finset.range rem).filter (fun v ↦ pentBlobAt pentPack v = 0)).card ∧
      c1 = a1 + ((Finset.range rem).filter (fun v ↦ pentBlobAt pentPack v = 1)).card ∧
      c2 = a2 + ((Finset.range rem).filter (fun v ↦ pentBlobAt pentPack v = 2)).card ∧
      c3 = a3 + ((Finset.range rem).filter (fun v ↦ pentBlobAt pentPack v = 3)).card ∧
      c4 = a4 + ((Finset.range rem).filter (fun v ↦ pentBlobAt pentPack v = 4)).card := by
  intro rem
  induction rem with
  | zero =>
      intro a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 hok
      unfold countPentBlobsLoop at hok
      injection hok with h1
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
      rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
      simp
  | succ v ih =>
      intro a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 hok
      unfold countPentBlobsLoop at hok
      dsimp only at hok
      set b := pentBlobAt pentPack v
      have hfilt_succ : ∀ t : ℕ,
          ((Finset.range (v + 1)).filter (fun x ↦ pentBlobAt pentPack x = t)).card =
          ((Finset.range v).filter (fun x ↦ pentBlobAt pentPack x = t)).card +
            (if b = t then 1 else 0) := by
        intro t
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hbt
        · rw [Finset.card_insert_of_notMem (by simp)]
        · rw [Nat.add_zero]
      cases hb0 : Nat.beq b 0 with
      | true =>
          rw [hb0] at hok
          have hbeq : b = 0 := Nat.eq_of_beq_eq_true hb0
          obtain ⟨hlt, hc0, hc1, hc2, hc3, hc4⟩ := ih (a0 + 1) a1 a2 a3 a4 c0 c1 c2 c3 c4 hok
          refine ⟨fun x hx ↦ if h : x = v then by subst h; omega else hlt x (by omega),
            ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hfilt_succ, hbeq, hc0, hc1, hc2, hc3, hc4, Nat.add_assoc, Nat.add_comm 1]
      | false =>
          rw [hb0] at hok
          cases hb1 : Nat.beq b 1 with
          | true =>
              rw [hb1] at hok
              have hbeq : b = 1 := Nat.eq_of_beq_eq_true hb1
              obtain ⟨hlt, hc0, hc1, hc2, hc3, hc4⟩ := ih a0 (a1 + 1) a2 a3 a4 c0 c1 c2 c3 c4 hok
              refine ⟨fun x hx ↦ if h : x = v then by subst h; omega else hlt x (by omega),
                ?_, ?_, ?_, ?_, ?_⟩ <;>
                simp [hfilt_succ, hbeq, hc0, hc1, hc2, hc3, hc4, Nat.add_assoc, Nat.add_comm 1]
          | false =>
              rw [hb1] at hok
              cases hb2 : Nat.beq b 2 with
              | true =>
                  rw [hb2] at hok
                  have hbeq : b = 2 := Nat.eq_of_beq_eq_true hb2
                  obtain ⟨hlt, hc0, hc1, hc2, hc3, hc4⟩ := ih a0 a1 (a2 + 1) a3 a4 c0 c1 c2 c3 c4 hok
                  refine ⟨fun x hx ↦ if h : x = v then by subst h; omega else hlt x (by omega),
                    ?_, ?_, ?_, ?_, ?_⟩ <;>
                    simp [hfilt_succ, hbeq, hc0, hc1, hc2, hc3, hc4, Nat.add_assoc, Nat.add_comm 1]
              | false =>
                  rw [hb2] at hok
                  cases hb3 : Nat.beq b 3 with
                  | true =>
                      rw [hb3] at hok
                      have hbeq : b = 3 := Nat.eq_of_beq_eq_true hb3
                      obtain ⟨hlt, hc0, hc1, hc2, hc3, hc4⟩ :=
                        ih a0 a1 a2 (a3 + 1) a4 c0 c1 c2 c3 c4 hok
                      refine ⟨fun x hx ↦ if h : x = v then by subst h; omega else hlt x (by omega),
                        ?_, ?_, ?_, ?_, ?_⟩ <;>
                        simp [hfilt_succ, hbeq, hc0, hc1, hc2, hc3, hc4, Nat.add_assoc, Nat.add_comm 1]
                  | false =>
                      rw [hb3] at hok
                      cases hb4 : Nat.beq b 4 with
                      | false => rw [hb4] at hok; cases hok
                      | true =>
                          rw [hb4] at hok
                          have hbeq : b = 4 := Nat.eq_of_beq_eq_true hb4
                          obtain ⟨hlt, hc0, hc1, hc2, hc3, hc4⟩ :=
                            ih a0 a1 a2 a3 (a4 + 1) c0 c1 c2 c3 c4 hok
                          refine ⟨fun x hx ↦ if h : x = v then by subst h; omega else hlt x (by omega),
                            ?_, ?_, ?_, ?_, ?_⟩ <;>
                            simp [hfilt_succ, hbeq, hc0, hc1, hc2, hc3, hc4, Nat.add_assoc, Nat.add_comm 1]

private lemma fin5_isPentAdj5_14 :
    ∀ x y : Fin 5, (y - x = 1 ∨ y - x = 4) ↔ isPentAdj5 x.1 y.1 = true := by
  decide

private lemma fin5_isPentAdj5_23 :
    ∀ x y : Fin 5, (y - x = 2 ∨ y - x = 3) ↔ (x ≠ y ∧ isPentAdj5 x.1 y.1 = false) := by
  decide

private def pentPairMismatch (G : SimpleGraph (Fin 17)) (pentPack : ℕ) (p : Fin 17 × Fin 17) : Prop :=
  p.1.1 < p.2.1 ∧
  pentBlobAt pentPack p.1.1 ≠ pentBlobAt pentPack p.2.1 ∧
  ¬ (G.Adj p.1 p.2 ↔ isPentAdj5 (pentBlobAt pentPack p.1.1) (pentBlobAt pentPack p.2.1) = true)

open scoped Classical in
private lemma countPentFlipsB_sound {rMask bMask pentPack : ℕ} {G : SimpleGraph (Fin 17)}
    (hG : RespectsMasks rMask bMask G) (a : ℕ) (ha17 : a < 17) :
    ∀ bRem b flips0 flipsOut,
      a < b → b + bRem = 17 →
      countPentFlipsB rMask bMask pentPack a (pentBlobAt pentPack a) bRem b flips0 = some flipsOut →
      flipsOut = flips0 +
        ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
          p.1.1 = a ∧ b ≤ p.2.1 ∧ pentPairMismatch G pentPack p)).card := by
  intro bRem
  induction bRem with
  | zero =>
      intro b flips0 flipsOut _ hb17 hok
      unfold countPentFlipsB at hok
      injection hok with hfl
      subst hfl
      have hemp : ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
          p.1.1 = a ∧ b ≤ p.2.1 ∧ pentPairMismatch G pentPack p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ ⟨_, hbp, _⟩
        have := p.2.2
        omega
      rw [hemp]; simp
  | succ rem ih =>
      intro b flips0 flipsOut hab hb17 hok
      have hb_lt17 : b < 17 := by omega
      unfold countPentFlipsB at hok
      rw [forceNat_eq] at hok
      dsimp only at hok
      let u : Fin 17 := ⟨a, ha17⟩
      let v : Fin 17 := ⟨b, hb_lt17⟩
      have hsplit :
          ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
            p.1.1 = a ∧ b ≤ p.2.1 ∧ pentPairMismatch G pentPack p)).card =
          (if pentPairMismatch G pentPack (u, v) then 1 else 0) +
          ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
            p.1.1 = a ∧ b + 1 ≤ p.2.1 ∧ pentPairMismatch G pentPack p)).card := by
        by_cases hmis : pentPairMismatch G pentPack (u, v)
        · have hEq :
              ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
                p.1.1 = a ∧ b ≤ p.2.1 ∧ pentPairMismatch G pentPack p)) =
              insert (u, v) ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
                p.1.1 = a ∧ b + 1 ≤ p.2.1 ∧ pentPairMismatch G pentPack p)) := by
            ext ⟨x, y⟩
            simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq, Fin.ext_iff]
            constructor
            · rintro ⟨hxa, hby, hm⟩
              by_cases hyb : y.1 = b
              · exact Or.inl ⟨hxa, hyb⟩
              · exact Or.inr ⟨hxa, by omega, hm⟩
            · rintro (⟨rfl, hyb⟩ | ⟨hxa, hb1y, hm⟩)
              · have hy_eq : y = v := Fin.ext hyb
                have hx_eq : x = u := rfl
                subst hy_eq
                exact ⟨rfl, le_rfl, hmis⟩
              · exact ⟨hxa, by omega, hm⟩
          have hnot_mem : (u, v) ∉ ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
              p.1.1 = a ∧ b + 1 ≤ p.2.1 ∧ pentPairMismatch G pentPack p)) := by
            simp [u, v]
          simp only [hmis, ↓reduceIte]
          rw [hEq, Finset.card_insert_of_notMem hnot_mem, Nat.add_comm _ 1]
        · have hEq :
              ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
                p.1.1 = a ∧ b ≤ p.2.1 ∧ pentPairMismatch G pentPack p)) =
              ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
                p.1.1 = a ∧ b + 1 ≤ p.2.1 ∧ pentPairMismatch G pentPack p)) := by
            ext ⟨x, y⟩
            simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hxa, hby, hm⟩
              by_cases hyb : y.1 = b
              · have hx_eq : x = u := Fin.ext hxa
                have hy_eq : y = v := Fin.ext hyb
                subst hx_eq; subst hy_eq
                exact (hmis hm).elim
              · exact ⟨hxa, by omega, hm⟩
            · rintro ⟨hxa, hb1y, hm⟩
              exact ⟨hxa, by omega, hm⟩
          simp only [hmis, ↓reduceIte, Nat.zero_add]
          rw [hEq]
      cases hsame : Nat.beq (pentBlobAt pentPack a) (pentBlobAt pentPack b) with
      | true =>
          rw [hsame] at hok
          dsimp only at hok
          have heq_c : pentBlobAt pentPack a = pentBlobAt pentPack b :=
            Nat.eq_of_beq_eq_true hsame
          have hnot_mis : ¬ pentPairMismatch G pentPack (u, v) := fun hm ↦ hm.2.1 heq_c
          rw [hsplit]
          simp only [hnot_mis, ↓reduceIte, Nat.zero_add]
          exact ih (b + 1) flips0 flipsOut (by omega) (by omega) hok
      | false =>
          rw [hsame] at hok
          dsimp only at hok
          have hne_c : pentBlobAt pentPack a ≠ pentBlobAt pentPack b :=
            natBeq_eq_false_iff.mp hsame
          set prk := pairRankOrd a b
          set isR := Nat.beq ((rMask >>> prk) &&& 1) 1
          set isB := Nat.beq ((bMask >>> prk) &&& 1) 1
          cases hor : (isR || isB) with
          | false => rw [hor] at hok; cases hok
          | true =>
              rw [hor] at hok
              dsimp only at hok
              have hisR_iff : isR = true ↔ G.Adj u v := by
                constructor
                · intro hr
                  exact hG.1 u v hab ((beq_shift_and_one_one_iff rMask prk).mp hr)
                · intro hadj
                  cases hr : isR
                  · rw [hr, Bool.false_or] at hor
                    exact (hG.2 u v hab ((beq_shift_and_one_one_iff bMask prk).mp hor) hadj).elim
                  · rfl
              set wantR := isPentAdj5 (pentBlobAt pentPack a) (pentBlobAt pentPack b)
              let mismatch := match wantR with | true => !isR | false => isR
              change countPentFlipsB rMask bMask pentPack a (pentBlobAt pentPack a) rem (b + 1)
                (match mismatch with | true => flips0 + 1 | false => flips0) = some flipsOut at hok
              have hmis_iff : mismatch = true ↔ pentPairMismatch G pentPack (u, v) := by
                change mismatch = true ↔ (a < b ∧ pentBlobAt pentPack a ≠ pentBlobAt pentPack b ∧
                  ¬ (G.Adj u v ↔ wantR = true))
                rw [← hisR_iff]
                dsimp only [mismatch]
                cases wantR <;> cases isR <;> simp [hab, hne_c]
              rw [hsplit]
              cases hmb : mismatch with
              | false =>
                  rw [hmb] at hok
                  dsimp only at hok
                  have hnot : ¬ pentPairMismatch G pentPack (u, v) := by
                    rw [← hmis_iff, hmb]; decide
                  simp only [hnot, ↓reduceIte, Nat.zero_add]
                  exact ih (b + 1) flips0 flipsOut (by omega) (by omega) hok
              | true =>
                  rw [hmb] at hok
                  dsimp only at hok
                  have hyes : pentPairMismatch G pentPack (u, v) := hmis_iff.mp hmb
                  simp only [hyes, ↓reduceIte]
                  have ht := ih (b + 1) (flips0 + 1) flipsOut (by omega) (by omega) hok
                  omega

open scoped Classical in
private lemma countPentFlipsA_sound {rMask bMask pentPack : ℕ} {G : SimpleGraph (Fin 17)}
    (hG : RespectsMasks rMask bMask G) :
    ∀ aRem a flips0 flipsOut,
      a + aRem = 17 →
      countPentFlipsA rMask bMask pentPack aRem a flips0 = some flipsOut →
      flipsOut = flips0 +
        ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
          a ≤ p.1.1 ∧ pentPairMismatch G pentPack p)).card := by
  intro aRem
  induction aRem with
  | zero =>
      intro a flips0 flipsOut ha17 hok
      unfold countPentFlipsA at hok
      injection hok with hfl
      subst hfl
      have hemp : ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
          a ≤ p.1.1 ∧ pentPairMismatch G pentPack p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ ⟨hap, _⟩
        have := p.1.2
        omega
      rw [hemp]; simp
  | succ rem ih =>
      intro a flips0 flipsOut ha17 hok
      have ha_lt17 : a < 17 := by omega
      unfold countPentFlipsA at hok
      rw [forceNat_eq] at hok
      dsimp only at hok
      cases hb : countPentFlipsB rMask bMask pentPack a (pentBlobAt pentPack a)
          (17 - (a + 1)) (a + 1) flips0 with
      | none => rw [hb] at hok; cases hok
      | some flips1 =>
          rw [hb] at hok
          dsimp only at hok
          have hB := countPentFlipsB_sound hG a ha_lt17 (17 - (a + 1)) (a + 1) flips0 flips1
            (by omega) (by omega) hb
          have hA := ih (a + 1) flips1 flipsOut (by omega) hok
          have hpart :
              ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
                a ≤ p.1.1 ∧ pentPairMismatch G pentPack p)).card =
              ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
                p.1.1 = a ∧ a + 1 ≤ p.2.1 ∧ pentPairMismatch G pentPack p)).card +
              ((Finset.univ : Finset (Fin 17 × Fin 17)).filter (fun p ↦
                a + 1 ≤ p.1.1 ∧ pentPairMismatch G pentPack p)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1
              ext ⟨x, y⟩
              simp only [mem_filter, mem_univ, true_and, mem_union]
              constructor
              · rintro ⟨hax, hm⟩
                by_cases hxa : x.1 = a
                · have hxy : x.1 < y.1 := hm.1
                  exact Or.inl ⟨hxa, by omega, hm⟩
                · exact Or.inr ⟨by omega, hm⟩
              · rintro (⟨hxa, _, hm⟩ | ⟨ha1x, hm⟩)
                · exact ⟨by omega, hm⟩
                · exact ⟨by omega, hm⟩
            · rw [Finset.disjoint_left]
              intro p h1 h2
              rw [mem_filter] at h1 h2
              omega
          omega

theorem checkPentagon17Word_sound {N rMask bMask pentPack : ℕ} {G : SimpleGraph (Fin 17)}
    (hN_eq : N = 17)
    (hG : RespectsMasks rMask bMask G)
    (hok : checkPentagon17Word N rMask bMask pentPack = true) :
    IsInPentagonFamily17 G := by
  classical
  subst hN_eq
  unfold checkPentagon17Word at hok
  cases hhdr : (Nat.beq 17 17 && Nat.beq (pentPack >>> 51) 0) with
  | false => rw [hhdr] at hok; cases hok
  | true =>
      rw [hhdr] at hok
      dsimp only at hok
      cases hblobs : countPentBlobsLoop pentPack 17 0 0 0 0 0 with
      | none => rw [hblobs] at hok; cases hok
      | some tup =>
          rcases tup with ⟨c0, c1, c2, c3, c4⟩
          rw [hblobs] at hok
          dsimp only at hok
          cases hpos : (natBlt 0 c0 && natBlt 0 c1 && natBlt 0 c2 && natBlt 0 c3 && natBlt 0 c4) with
          | false => rw [hpos] at hok; cases hok
          | true =>
              rw [hpos] at hok
              dsimp only at hok
              cases hflips : countPentFlipsA rMask bMask pentPack 17 0 0 with
              | none => rw [hflips] at hok; cases hok
              | some flips =>
                  rw [hflips] at hok
                  dsimp only at hok
                  obtain ⟨hlt5, hc0, hc1, hc2, hc3, hc4⟩ :=
                    countPentBlobsLoop_sound pentPack 17 0 0 0 0 0 c0 c1 c2 c3 c4 hblobs
                  simp only [Nat.zero_add] at hc0 hc1 hc2 hc3 hc4
                  let part : Fin 17 → Fin 5 := fun v ↦ ⟨pentBlobAt pentPack v.1, hlt5 v.1 v.2⟩
                  have hcard_part : ∀ i : Fin 5,
                      (Finset.univ.filter (fun v : Fin 17 ↦ part v = i)).card =
                        ((Finset.range 17).filter (fun x ↦ pentBlobAt pentPack x = i.1)).card := by
                    intro i
                    refine Finset.card_bij (fun v _ ↦ v.1)
                      (fun v hv ↦ mem_filter.mpr ⟨mem_range.mpr v.2,
                        congrArg Fin.val (mem_filter.mp hv).2⟩)
                      (fun _ _ _ _ h ↦ Fin.ext h)
                      (fun x hx ↦ ⟨⟨x, mem_range.mp (mem_filter.mp hx).1⟩,
                        mem_filter.mpr ⟨mem_univ _, Fin.ext (mem_filter.mp hx).2⟩, rfl⟩)
                  have hlist_eq :
                      List.ofFn (fun i : Fin 5 ↦
                        (Finset.univ.filter (fun v : Fin 17 ↦ part v = i)).card) =
                      [c0, c1, c2, c3, c4] := by
                    simp [List.ofFn_succ, hcard_part, hc0, hc1, hc2, hc3, hc4]
                  have hsurj : Function.Surjective part := by
                    simp only [Bool.and_eq_true, natBlt_eq_true_iff] at hpos
                    rcases hpos with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
                    intro i
                    have hpos_i : 0 < (Finset.univ.filter (fun v : Fin 17 ↦ part v = i)).card := by
                      fin_cases i <;> simp [hcard_part, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4,
                        h0, h1, h2, h3, h4]
                    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_i
                    exact ⟨v, (mem_filter.mp hv).2⟩
                  have hms_eq :
                      Multiset.ofList (List.ofFn fun i : Fin 5 ↦
                        (Finset.univ.filter (fun v : Fin 17 ↦ part v = i)).card) =
                      Multiset.ofList (sortListPure [c0, c1, c2, c3, c4]) := by
                    rw [hlist_eq]
                    exact (Multiset.coe_eq_coe.mpr (perm_sortListPure _)).symm
                  have hflips_card := countPentFlipsA_sound hG 17 0 0 flips rfl hflips
                  simp only [Nat.zero_add, Nat.zero_le, true_and] at hflips_card
                  let Mset := (Finset.univ : Finset (Fin 17 × Fin 17)).filter
                    (fun p ↦ pentPairMismatch G pentPack p)
                  have hno_mis_imp : ∀ u v : Fin 17, part u ≠ part v →
                      (u, v) ∉ Mset → (v, u) ∉ Mset →
                      (G.Adj u v ↔ isPentAdj5 (part u).1 (part v).1 = true) := by
                    intro u v hne_p h1 h2
                    have hne_v : u ≠ v := fun h ↦ hne_p (congrArg part h)
                    have hne_blob : pentBlobAt pentPack u.1 ≠ pentBlobAt pentPack v.1 :=
                      Fin.val_ne_of_ne hne_p
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_v) with hlt | hgt
                    · by_contra hnot
                      exact h1 (mem_filter.mpr ⟨mem_univ _, hlt, hne_blob, hnot⟩)
                    · have hsym_adj : isPentAdj5 (part u).1 (part v).1 =
                          isPentAdj5 (part v).1 (part u).1 := by
                        unfold isPentAdj5; grind
                      rw [G.adj_comm, hsym_adj]
                      by_contra hnot
                      exact h2 (mem_filter.mpr ⟨mem_univ _, hgt, hne_blob.symm, hnot⟩)
                  rw [Bool.or_eq_true] at hok
                  rcases hok with hcase0 | hcase1
                  · -- `flips = 0`: exact `IsPentagonBlowup G part`!
                    rw [Bool.and_eq_true] at hcase0
                    have hfl0 : flips = 0 := Nat.eq_of_beq_eq_true hcase0.1
                    have hemp : Mset = ∅ :=
                      Finset.card_eq_zero.mp (by dsimp [Mset]; omega)
                    have hblow : IsPentagonBlowup G part := by
                      refine ⟨hsurj, fun u v h14 ↦ ?_, fun u v h23 ↦ ?_⟩
                      · have hne_p : part u ≠ part v := by
                          intro heq; rw [heq, sub_self] at h14
                          rcases h14 with h | h <;> exact absurd h (by decide)
                        have hiff := hno_mis_imp u v hne_p (by simp [hemp]) (by simp [hemp])
                        exact hiff.mpr ((fin5_isPentAdj5_14 (part u) (part v)).mp h14)
                      · obtain ⟨hne_p, hfalse⟩ := (fin5_isPentAdj5_23 (part u) (part v)).mp h23
                        have hiff := hno_mis_imp u v hne_p (by simp [hemp]) (by simp [hemp])
                        rw [hiff, hfalse]; decide
                    left
                    refine ⟨part, hblow, ?_⟩
                    rw [hms_eq]
                    simp only [Bool.or_eq_true] at hcase0
                    rcases hcase0.2 with (h23444 | h33344) | h33335
                    · rw [listNatEq_sound h23444]; simp
                    · rw [listNatEq_sound h33344]; simp
                    · rw [listNatEq_sound h33335]; simp
                  · -- `flips = 1`: `IsOneFlipPentagonBlowup G part` with `[3, 3, 3, 4, 4]`!
                    rw [Bool.and_eq_true] at hcase1
                    have hfl1 : flips = 1 := Nat.eq_of_beq_eq_true hcase1.1
                    have hcard1 : Mset.card = 1 := by dsimp [Mset]; omega
                    obtain ⟨⟨u₀, v₀⟩, hsing⟩ := Finset.card_eq_one.mp hcard1
                    have hmem₀ : (u₀, v₀) ∈ Mset := by rw [hsing]; exact mem_singleton_self _
                    have hmis₀ : pentPairMismatch G pentPack (u₀, v₀) := (mem_filter.mp hmem₀).2
                    have huv₀_ne : u₀ ≠ v₀ := Fin.ne_of_val_ne (by exact ne_of_lt hmis₀.1)
                    let G' : SimpleGraph (Fin 17) :=
                      { Adj := fun x y ↦ x ≠ y ∧
                          (if s(x, y) = s(u₀, v₀) then ¬ G.Adj x y else G.Adj x y)
                        symm := ⟨fun x y h ↦ ⟨h.1.symm, by
                          have h2 := h.2
                          rw [Sym2.eq_swap]
                          split_ifs at h2 ⊢ with heq
                          · exact fun ha ↦ h2 ha.symm
                          · exact h2.symm⟩⟩
                        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
                    have hblow' : IsPentagonBlowup G' part := by
                      refine ⟨hsurj, fun u v h14 ↦ ?_, fun u v h23 ↦ ?_⟩
                      · have hne_p : part u ≠ part v := by
                          intro heq; rw [heq, sub_self] at h14
                          rcases h14 with h | h <;> exact absurd h (by decide)
                        have hne_uv : u ≠ v := fun h ↦ hne_p (congrArg part h)
                        have hwant : isPentAdj5 (part u).1 (part v).1 = true :=
                          (fin5_isPentAdj5_14 (part u) (part v)).mp h14
                        dsimp [G']
                        refine ⟨hne_uv, ?_⟩
                        split_ifs with hsym
                        · rw [Sym2.eq_iff] at hsym
                          have hnot_G : ¬ G.Adj u₀ v₀ := by
                            have hw₀ : isPentAdj5 (pentBlobAt pentPack u₀.1)
                                (pentBlobAt pentPack v₀.1) = true := by
                              rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · exact hwant
                              · have hs : isPentAdj5 (part u).1 (part v).1 =
                                    isPentAdj5 (part v).1 (part u).1 := by
                                  unfold isPentAdj5; grind
                                exact hs ▸ hwant
                            have hiff₀ := hmis₀.2.2
                            rw [hw₀] at hiff₀
                            simpa using hiff₀
                          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact hnot_G
                          · exact fun ha ↦ hnot_G ha.symm
                        · have h1 : (u, v) ∉ Mset := by
                            rw [hsing, mem_singleton, Prod.mk.injEq]
                            rintro ⟨rfl, rfl⟩; exact hsym rfl
                          have h2 : (v, u) ∉ Mset := by
                            rw [hsing, mem_singleton, Prod.mk.injEq]
                            rintro ⟨rfl, rfl⟩; exact hsym Sym2.eq_swap
                          exact (hno_mis_imp u v hne_p h1 h2).mpr hwant
                      · obtain ⟨hne_p, hfalse⟩ := (fin5_isPentAdj5_23 (part u) (part v)).mp h23
                        dsimp [G']
                        rintro ⟨hne_uv, hadj'⟩
                        split_ifs at hadj' with hsym
                        · rw [Sym2.eq_iff] at hsym
                          have hyes_G : G.Adj u₀ v₀ := by
                            have hw₀ : isPentAdj5 (pentBlobAt pentPack u₀.1)
                                (pentBlobAt pentPack v₀.1) = false := by
                              rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · exact hfalse
                              · have hs : isPentAdj5 (part u).1 (part v).1 =
                                    isPentAdj5 (part v).1 (part u).1 := by
                                  unfold isPentAdj5; grind
                                exact hs ▸ hfalse
                            have hiff₀ := hmis₀.2.2
                            rw [hw₀] at hiff₀
                            by_contra hnot
                            exact hiff₀ ⟨fun h ↦ absurd h hnot, fun h ↦ by cases h⟩
                          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact hadj' hyes_G
                          · exact hadj' hyes_G.symm
                        · have h1 : (u, v) ∉ Mset := by
                            rw [hsing, mem_singleton, Prod.mk.injEq]
                            rintro ⟨rfl, rfl⟩; exact hsym rfl
                          have h2 : (v, u) ∉ Mset := by
                            rw [hsing, mem_singleton, Prod.mk.injEq]
                            rintro ⟨rfl, rfl⟩; exact hsym Sym2.eq_swap
                          have hw := (hno_mis_imp u v hne_p h1 h2).mp hadj'
                          rw [hfalse] at hw; cases hw
                    right
                    refine ⟨part, ⟨G', hblow', u₀, v₀, huv₀_ne, fun u v ↦ ?_⟩, ?_⟩
                    · by_cases hsym : s(u, v) = s(u₀, v₀)
                      · exact Or.inr hsym
                      · left
                        dsimp [G']
                        simp only [hsym, ↓reduceIte]
                        exact ⟨fun h ↦ ⟨G.ne_of_adj h, h⟩, fun h ↦ h.2⟩
                    · rw [hms_eq, listNatEq_sound hcase1.2]

end Pentagon17Soundness

/-! ### 5. Soundness of `checkOneL18Cover` & `L18CoverRangeVerified` ($N = 18$) -/

section L18CoverSoundness

private lemma popcount18Loop_sound :
    ∀ rem k mask acc,
      popcount18Loop rem (mask >>> k) acc =
        acc + ((Finset.range rem).filter (fun j ↦ mask.testBit (k + j) = true)).card := by
  intro rem
  induction rem with
  | zero => simp [popcount18Loop]
  | succ r ih =>
      intro k mask acc
      unfold popcount18Loop
      simp only [forceNat_eq]
      have hsh : (mask >>> k) >>> 1 = mask >>> (k + 1) := by rw [Nat.shiftRight_add]
      rw [hsh, ih (k + 1) mask (acc + ((mask >>> k) &&& 1))]
      have hfilt :
          ((Finset.range (r + 1)).filter (fun j ↦ mask.testBit (k + j) = true)).card =
          (if mask.testBit k = true then 1 else 0) +
          ((Finset.range r).filter (fun j ↦ mask.testBit (k + 1 + j) = true)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk1 : k + (j + 1) = k + 1 + j := by omega
        rw [hk1]
      rw [hfilt]
      have hbit0 : ((mask >>> k) &&& 1) = if mask.testBit k = true then 1 else 0 := by
        have hlt := shift_and_one_lt_two mask k
        rcases (show (mask >>> k) &&& 1 = 0 ∨ (mask >>> k) &&& 1 = 1 by omega) with h0 | h1
        · have hf : mask.testBit k = false :=
            (beq_shift_and_one_zero_iff mask k).mp (by simp [h0])
          simp [h0, hf]
        · have ht : mask.testBit k = true :=
            (beq_shift_and_one_one_iff mask k).mp (by simp [h1])
          simp [h1, ht]
      rw [hbit0]; omega

private lemma intraPairMask18Loop_sound (partMask : ℕ) :
    ∀ rem prk acc out,
      prk + rem = 153 →
      intraPairMask18Loop partMask rem prk acc = some out →
      ∀ k < 153,
        out.testBit k = true ↔
          acc.testBit k = true ∨
          (prk ≤ k ∧ ∃ u v : Fin 18, u.1 < v.1 ∧ pairRankOrd u.1 v.1 = k ∧
            (partMask.testBit u.1 = partMask.testBit v.1)) := by
  intro rem
  induction rem with
  | zero =>
      intro prk acc out hsum hok k hk
      unfold intraPairMask18Loop at hok
      injection hok with heq
      subst heq
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id (fun ⟨hge, _⟩ ↦ by omega)⟩
  | succ r ih =>
      intro prk acc out hsum hok k hk
      have hprk153 : prk < choose2Fast 18 := by change prk < 153; omega
      obtain ⟨pPack, hget, _, huv, hv18, hrk, hbit_p, _⟩ := pairTrie18_entry_spec le_rfl hprk153
      unfold intraPairMask18Loop at hok
      rw [hget] at hok
      dsimp only at hok
      rw [forceNat_eq] at hok
      let u₀ : Fin 18 := ⟨pair18U pPack, by omega⟩
      let v₀ : Fin 18 := ⟨pair18V pPack, hv18⟩
      have hsame_iff :
          Nat.beq ((partMask >>> u₀.1) &&& 1) ((partMask >>> v₀.1) &&& 1) = true ↔
            partMask.testBit u₀.1 = partMask.testBit v₀.1 := by
        have hlt_u := shift_and_one_lt_two partMask u₀.1
        have hlt_v := shift_and_one_lt_two partMask v₀.1
        rcases (show (partMask >>> u₀.1) &&& 1 = 0 ∨ (partMask >>> u₀.1) &&& 1 = 1 by omega) with
            hu0 | hu1 <;>
          rcases (show (partMask >>> v₀.1) &&& 1 = 0 ∨ (partMask >>> v₀.1) &&& 1 = 1 by omega) with
            hv0 | hv1
        · have htu := (beq_shift_and_one_zero_iff partMask u₀.1).mp (by simp [hu0])
          have htv := (beq_shift_and_one_zero_iff partMask v₀.1).mp (by simp [hv0])
          simp [hu0, hv0, htu, htv]
        · have htu := (beq_shift_and_one_zero_iff partMask u₀.1).mp (by simp [hu0])
          have htv := (beq_shift_and_one_one_iff partMask v₀.1).mp (by simp [hv1])
          simp [hu0, hv1, htu, htv]
        · have htu := (beq_shift_and_one_one_iff partMask u₀.1).mp (by simp [hu1])
          have htv := (beq_shift_and_one_zero_iff partMask v₀.1).mp (by simp [hv0])
          simp [hu1, hv0, htu, htv]
        · have htu := (beq_shift_and_one_one_iff partMask u₀.1).mp (by simp [hu1])
          have htv := (beq_shift_and_one_one_iff partMask v₀.1).mp (by simp [hv1])
          simp [hu1, hv1, htu, htv]
      cases hsb : Nat.beq ((partMask >>> u₀.1) &&& 1) ((partMask >>> v₀.1) &&& 1) with
      | true =>
          rw [hsb] at hok
          dsimp only at hok
          rw [forceNat_eq] at hok
          have htb_eq : partMask.testBit u₀.1 = partMask.testBit v₀.1 := hsame_iff.mp hsb
          have htail := ih (prk + 1) (acc ||| pair18Bit pPack) out (by omega) hok k hk
          rw [htail, hbit_p, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
            decide_eq_true_eq]
          constructor
          · rintro ((ha | hpeq) | ⟨hge1, hwit⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨by omega, u₀, v₀, huv, hrk.trans hpeq, htb_eq⟩
            · exact Or.inr ⟨by omega, hwit⟩
          · rintro (ha | ⟨hge, u, v, hlt, hrk', heq'⟩)
            · exact Or.inl (Or.inl ha)
            · by_cases hk_eq : k = prk
              · exact Or.inl (Or.inr hk_eq.symm)
              · exact Or.inr ⟨by omega, u, v, hlt, hrk', heq'⟩
      | false =>
          rw [hsb] at hok
          dsimp only at hok
          have htb_ne : partMask.testBit u₀.1 ≠ partMask.testBit v₀.1 := by
            intro h; rw [hsame_iff.mpr h] at hsb; cases hsb
          have htail := ih (prk + 1) acc out (by omega) hok k hk
          rw [htail]
          constructor
          · rintro (ha | ⟨hge1, hwit⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨by omega, hwit⟩
          · rintro (ha | ⟨hge, u, v, hlt, hrk', heq'⟩)
            · exact Or.inl ha
            · by_cases hk_eq : k = prk
              · subst hk_eq
                obtain ⟨hu, hv⟩ := pairRankOrd_inj huv hlt (hrk.trans hrk'.symm)
                have hu' : u₀ = u := Fin.ext hu
                have hv' : v₀ = v := Fin.ext hv
                subst hu'; subst hv'
                exact (htb_ne heq').elim
              · exact Or.inr ⟨by omega, u, v, hlt, hrk', heq'⟩

private lemma countOppCommon18Loop_sound (defMask partMask sideU u v exA exB : ℕ) :
    ∀ rem z acc,
      z + rem = 18 →
      countOppCommon18Loop defMask partMask sideU u v exA exB rem z acc =
        acc + ((Finset.univ : Finset (Fin 18)).filter (fun w ↦
          z ≤ w.1 ∧
          ((partMask >>> w.1) &&& 1) ≠ sideU ∧
          w.1 ≠ u ∧ w.1 ≠ v ∧ w.1 ≠ exA ∧ w.1 ≠ exB ∧
          defMask.testBit (pairRank u w.1) = true ∧
          defMask.testBit (pairRank v w.1) = true)).card := by
  intro rem
  induction rem with
  | zero =>
      intro z acc hz18
      unfold countOppCommon18Loop
      have hemp : ((Finset.univ : Finset (Fin 18)).filter (fun w ↦
          z ≤ w.1 ∧
          ((partMask >>> w.1) &&& 1) ≠ sideU ∧
          w.1 ≠ u ∧ w.1 ≠ v ∧ w.1 ≠ exA ∧ w.1 ≠ exB ∧
          defMask.testBit (pairRank u w.1) = true ∧
          defMask.testBit (pairRank v w.1) = true)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hw; have := w.2; omega
      rw [hemp]; simp
  | succ r ih =>
      intro z acc hz18
      have hz_lt18 : z < 18 := by omega
      unfold countOppCommon18Loop
      rw [forceNat_eq]
      let w₀ : Fin 18 := ⟨z, hz_lt18⟩
      set condB :=
        (!Nat.beq ((partMask >>> z) &&& 1) sideU && !Nat.beq z u && !Nat.beq z v &&
         !Nat.beq z exA && !Nat.beq z exB &&
         Nat.beq ((defMask >>> pairRank u z) &&& 1) 1 &&
         Nat.beq ((defMask >>> pairRank v z) &&& 1) 1)
      let pred (w : Fin 18) : Prop :=
        ((partMask >>> w.1) &&& 1) ≠ sideU ∧
        w.1 ≠ u ∧ w.1 ≠ v ∧ w.1 ≠ exA ∧ w.1 ≠ exB ∧
        defMask.testBit (pairRank u w.1) = true ∧
        defMask.testBit (pairRank v w.1) = true
      have hcond_iff : condB = true ↔ pred w₀ := by
        dsimp [condB, pred, w₀]
        simp only [Bool.and_eq_true, Bool.not_eq_true', natBeq_eq_false_iff,
          beq_shift_and_one_one_iff, and_assoc]
      have hsplit :
          ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z ≤ w.1 ∧ pred w)).card =
          (if condB = true then 1 else 0) +
          ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z + 1 ≤ w.1 ∧ pred w)).card := by
        by_cases hc : condB = true
        · have hp₀ : pred w₀ := hcond_iff.mp hc
          have hEq :
              ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z ≤ w.1 ∧ pred w)) =
              insert w₀ ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z + 1 ≤ w.1 ∧ pred w)) := by
            ext w
            simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨hzw, hpw⟩
              by_cases hwz : w.1 = z
              · exact Or.inl hwz
              · exact Or.inr ⟨by omega, hpw⟩
            · rintro (hwz | ⟨hz1w, hpw⟩)
              · have hw_eq : w = w₀ := Fin.ext hwz
                subst hw_eq; exact ⟨le_rfl, hp₀⟩
              · exact ⟨by omega, hpw⟩
          have hnot_mem : w₀ ∉ ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z + 1 ≤ w.1 ∧ pred w)) := by
            simp [w₀]
          simp only [hc, ↓reduceIte]
          rw [hEq, Finset.card_insert_of_notMem hnot_mem, Nat.add_comm _ 1]
        · have hnp₀ : ¬ pred w₀ := fun h ↦ hc (hcond_iff.mpr h)
          have hEq :
              ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z ≤ w.1 ∧ pred w)) =
              ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z + 1 ≤ w.1 ∧ pred w)) := by
            ext w
            simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hzw, hpw⟩
              by_cases hwz : w.1 = z
              · have hw_eq : w = w₀ := Fin.ext hwz
                subst hw_eq; exact (hnp₀ hpw).elim
              · exact ⟨by omega, hpw⟩
            · rintro ⟨hz1w, hpw⟩; exact ⟨by omega, hpw⟩
          rw [hEq]
          simp [hc]
      change (match condB with
        | true => forceNat (acc + 1) fun acc' =>
            countOppCommon18Loop defMask partMask sideU u v exA exB r (z + 1) acc'
        | false => countOppCommon18Loop defMask partMask sideU u v exA exB r (z + 1) acc) =
        acc + ((Finset.univ : Finset (Fin 18)).filter (fun w ↦ z ≤ w.1 ∧ pred w)).card
      rw [hsplit]
      cases hc : condB with
      | true =>
          dsimp only
          rw [forceNat_eq, ih (z + 1) (acc + 1) (by omega)]
          dsimp only [pred]
          simp only [↓reduceIte]
          omega
      | false =>
          dsimp only
          rw [ih (z + 1) acc (by omega)]
          dsimp only [pred]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem checkOneL18Cover_sound {gPack wit : ℕ} {G : SimpleGraph (Fin 18)}
    (hG : RespectsMasks (gRMask18 gPack) (gBMask18 gPack) G)
    (hok : checkOneL18Cover gPack wit = true) :
    (∃ X₁ : Finset (Fin 18), @HasCoverKProperty (Fin 18) _ _ G (Classical.decRel _) X₁) ∨
    (∃ X₁ : Finset (Fin 18), @HasCoverKProperty (Fin 18) _ _ Gᶜ (Classical.decRel _) X₁) := by
  classical
  unfold checkOneL18Cover at hok
  dsimp only at hok
  set rM := gRMask18 gPack
  set bM := gBMask18 gPack
  cases hhdr : (Nat.beq (gPack >>> 306) 0 &&
                Nat.beq (rM ||| bM) mask153 &&
                Nat.beq (rM &&& bM) 0) with
  | false => rw [hhdr] at hok; cases hok
  | true =>
      rw [hhdr] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hhdr
      have hor153 : rM ||| bM = 2 ^ 153 - 1 := Nat.eq_of_beq_eq_true hhdr.1.2
      have hand0 : rM &&& bM = 0 := Nat.eq_of_beq_eq_true hhdr.2
      have hcomplete_r : ∀ x y : Fin 18, x ≠ y → (G.Adj x y ↔ rM.testBit (pairRank x.1 y.1) = true) := by
        intro x y hxy
        have hrk153 : pairRank x.1 y.1 < 153 := pairRank_lt (Fin.val_ne_of_ne hxy) x.2 y.2
        refine ⟨fun hadj ↦ ?_, fun hr ↦ hG.adj_of_rMask hxy hr⟩
        cases htb : rM.testBit (pairRank x.1 y.1)
        · have hor_b : (rM ||| bM).testBit (pairRank x.1 y.1) = true := by
            rw [hor153]; exact testBit_two_pow_sub_one_of_lt hrk153
          rw [Nat.testBit_or, htb, Bool.false_or] at hor_b
          exact (hG.not_adj_of_bMask hxy hor_b hadj).elim
        · rfl
      have hcomplete_b : ∀ x y : Fin 18, x ≠ y →
          (Gᶜ.Adj x y ↔ bM.testBit (pairRank x.1 y.1) = true) := by
        intro x y hxy
        have hrk153 : pairRank x.1 y.1 < 153 := pairRank_lt (Fin.val_ne_of_ne hxy) x.2 y.2
        refine ⟨fun hcadj ↦ ?_, fun hb ↦ hG.compl_adj_of_bMask hxy hb⟩
        cases htb : bM.testBit (pairRank x.1 y.1)
        · have hor_b : (rM ||| bM).testBit (pairRank x.1 y.1) = true := by
            rw [hor153]; exact testBit_two_pow_sub_one_of_lt hrk153
          rw [Nat.testBit_or, htb, Bool.or_false] at hor_b
          exact (((compl_adj G x y).mp hcadj).2 (hG.adj_of_rMask hxy hor_b)).elim
        · rfl
      set ub := wit &&& 1
      set partMask := (wit >>> 1) &&& 0x3ffff
      set k := (wit >>> 19) &&& 3
      set u0 := (wit >>> 21) &&& 31
      set v0 := (wit >>> 26) &&& 31
      set u1 := (wit >>> 31) &&& 31
      set v1 := (wit >>> 36) &&& 31
      set c1 := popcount18Loop 18 partMask 0
      cases hsz : (Nat.beq (wit >>> 41) 0 && Nat.ble 9 c1 && Nat.ble c1 11) with
      | false => rw [hsz] at hok; cases hok
      | true =>
          rw [hsz] at hok
          dsimp only at hok
          simp only [Bool.and_eq_true] at hsz
          have hc9 : 9 ≤ c1 := natBle_eq_true_iff.mp hsz.1.2
          have hc11 : c1 ≤ 11 := natBle_eq_true_iff.mp hsz.2
          let X₁ : Finset (Fin 18) := Finset.univ.filter (fun w ↦ partMask.testBit w.1 = true)
          have hcard_X₁ : X₁.card = c1 := by
            have hpop := popcount18Loop_sound 18 0 partMask 0
            simp only [Nat.shiftRight_zero, Nat.zero_add] at hpop
            dsimp [c1]
            rw [hpop]
            refine Finset.card_bij (fun w _ ↦ w.1)
              (fun w hw ↦ mem_filter.mpr ⟨mem_range.mpr w.2, (mem_filter.mp hw).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun j hj ↦ ⟨⟨j, mem_range.mp (mem_filter.mp hj).1⟩,
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩)
          have hcard_X₂ : (Finset.univ \ X₁).card = 18 - c1 := by
            have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X₁)
            rw [hcard_X₁, Finset.card_univ, Fintype.card_fin] at hadd
            omega
          have h7 : 7 ≤ (Finset.univ \ X₁).card := by omega
          have hle_X : (Finset.univ \ X₁).card ≤ X₁.card := by omega
          set defMask := match Nat.beq ub 1 with | true => bM | false => rM
          obtain ⟨H, hH_or, hH_def⟩ :
              ∃ H : SimpleGraph (Fin 18), (H = G ∨ H = Gᶜ) ∧
                (∀ x y : Fin 18, x ≠ y →
                  (Hᶜ.Adj x y ↔ defMask.testBit (pairRank x.1 y.1) = true)) := by
            cases hub : Nat.beq ub 1
            · refine ⟨Gᶜ, Or.inr rfl, fun x y hxy ↦ ?_⟩
              dsimp [defMask]; rw [hub, compl_compl]
              exact hcomplete_r x y hxy
            · refine ⟨G, Or.inl rfl, fun x y hxy ↦ ?_⟩
              dsimp [defMask]; rw [hub]
              exact hcomplete_b x y hxy
          cases hintra : intraPairMask18Loop partMask 153 0 0 with
          | none => rw [hintra] at hok; cases hok
          | some intraMask =>
              rw [hintra] at hok
              dsimp only at hok
              rw [forceNat_eq] at hok
              let badMask := defMask &&& intraMask
              let X₂ := Finset.univ \ X₁
              let B := graphEdgesIn Hᶜ X₁ ∪ graphEdgesIn Hᶜ X₂
              have hintra_spec := intraPairMask18Loop_sound partMask 153 0 0 intraMask rfl hintra
              have hmem_B_iff : ∀ e ∈ offDiagSym2 (Fin 18),
                  e ∈ B ↔ badMask.testBit (sym2Rank e) = true := by
                intro e he_off
                have hrk153 : sym2Rank e < 153 := sym2Rank_lt he_off
                induction e using Sym2.ind with
                | _ x y =>
                  have hxy : x ≠ y := by
                    simpa [mem_offDiagSym2_iff, Sym2.mk_isDiag_iff] using he_off
                  dsimp [B, badMask, graphEdgesIn]
                  rw [Nat.testBit_and, Bool.and_eq_true, mem_union, mem_inter, mem_inter,
                    mem_edgeFinset, mem_intraEdges_iff, mem_intraEdges_iff]
                  have hadj_iff := hH_def x y hxy
                  have hsame_part :
                      (x ∈ X₁ ∧ y ∈ X₁) ∨ (x ∈ X₂ ∧ y ∈ X₂) ↔
                        partMask.testBit x.1 = partMask.testBit y.1 := by
                    dsimp [X₂, X₁]
                    simp only [mem_sdiff, mem_univ, true_and, mem_filter]
                    cases hx : partMask.testBit x.1 <;> cases hy : partMask.testBit y.1 <;> simp
                  have hintra_xy :
                      intraMask.testBit (pairRank x.1 y.1) = true ↔
                        partMask.testBit x.1 = partMask.testBit y.1 := by
                    rw [hintra_spec (pairRank x.1 y.1) hrk153]
                    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.zero_le, true_and]
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
                    · constructor
                      · rintro ⟨u, v, huv, hrk, htb⟩
                        rw [pairRank_eq_ord hlt] at hrk
                        obtain ⟨hu, hv⟩ := pairRankOrd_inj huv hlt hrk
                        rwa [← hu, ← hv]
                      · intro htb
                        exact ⟨x, y, hlt, (pairRank_eq_ord hlt).symm, htb⟩
                    · constructor
                      · rintro ⟨u, v, huv, hrk, htb⟩
                        rw [pairRank_comm, pairRank_eq_ord hgt] at hrk
                        obtain ⟨hu, hv⟩ := pairRankOrd_inj huv hgt hrk
                        rw [hu, hv] at htb
                        exact htb.symm
                      · intro htb
                        exact ⟨y, x, hgt,
                          (pairRank_comm x.1 y.1).trans (pairRank_eq_ord hgt) |>.symm, htb.symm⟩
                  change ((s(x, y) ∈ Hᶜ.edgeSet ∧ x ≠ y ∧ x ∈ X₁ ∧ y ∈ X₁) ∨
                          (s(x, y) ∈ Hᶜ.edgeSet ∧ x ≠ y ∧ x ∈ X₂ ∧ y ∈ X₂)) ↔
                    defMask.testBit (pairRank x.1 y.1) = true ∧
                      intraMask.testBit (pairRank x.1 y.1) = true
                  rw [SimpleGraph.mem_edgeSet, ← hadj_iff, hintra_xy, ← hsame_part]
                  tauto
              have hB_off : ∀ e ∈ B, e ∈ offDiagSym2 (Fin 18) := by
                intro e he
                dsimp [B, graphEdgesIn] at he
                induction e using Sym2.ind with
                | _ x y =>
                  rcases mem_union.mp he with h1 | h2
                  · exact mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr
                      (Hᶜ.ne_of_adj (mem_edgeFinset.mp (mem_inter.mp h1).1)))
                  · exact mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr
                      (Hᶜ.ne_of_adj (mem_edgeFinset.mp (mem_inter.mp h2).1)))
              have hopp_mem : ∀ (u_v : Fin 18) (w : Fin 18),
                  ((partMask >>> w.1) &&& 1) ≠ ((partMask >>> u_v.1) &&& 1) →
                  w ∈ (if u_v ∈ X₁ then X₂ else X₁) := by
                intro u_v w hne_s
                dsimp [X₂, X₁]
                simp only [mem_filter, mem_univ, true_and]
                have hlu := shift_and_one_lt_two partMask u_v.1
                have hlw := shift_and_one_lt_two partMask w.1
                rcases (show (partMask >>> u_v.1) &&& 1 = 0 ∨ (partMask >>> u_v.1) &&& 1 = 1 by omega)
                    with hu0 | hu1
                · have htu := (beq_shift_and_one_zero_iff partMask u_v.1).mp (by simp [hu0])
                  have htw : partMask.testBit w.1 = true :=
                    (beq_shift_and_one_one_iff partMask w.1).mp (by
                      have : (partMask >>> w.1) &&& 1 = 1 := by omega
                      simp [this])
                  simp [htu, htw]
                · have htu := (beq_shift_and_one_one_iff partMask u_v.1).mp (by simp [hu1])
                  have htw : partMask.testBit w.1 = false :=
                    (beq_shift_and_one_zero_iff partMask w.1).mp (by
                      have : (partMask >>> w.1) &&& 1 = 0 := by omega
                      simp [this])
                  simp [htu, htw]
              -- Establish `HasCoverKProperty H X₁` across `k = 0, 1, 2`
              have hcovH : HasCoverKProperty H X₁ := by
                refine hasCoverKProperty_of_witness H X₁ h7 hle_X ?_
                cases hk0 : Nat.beq k 0 with
                | true =>
                    rw [hk0] at hok
                    have hbm0 : badMask = 0 := Nat.eq_of_beq_eq_true hok
                    left
                    ext e
                    simp only [Finset.notMem_empty, iff_false]
                    intro he
                    have htb := (hmem_B_iff e (hB_off e he)).mp he
                    rw [hbm0, Nat.zero_testBit] at htb
                    cases htb
                | false =>
                    rw [hk0] at hok
                    cases hk1 : Nat.beq k 1 with
                    | true =>
                        rw [hk1] at hok
                        cases hord0 : (natBlt u0 v0 && natBlt v0 18) with
                        | false => rw [hord0] at hok; cases hok
                        | true =>
                            rw [hord0] at hok
                            dsimp only at hok
                            rw [Bool.and_eq_true] at hord0 hok
                            have hu0v0 : u0 < v0 := natBlt_eq_true_iff.mp hord0.1
                            have hv0_18 : v0 < 18 := natBlt_eq_true_iff.mp hord0.2
                            have hbm1 : badMask = 1 <<< pairRankOrd u0 v0 :=
                              Nat.eq_of_beq_eq_true hok.1
                            have hcn0 : 3 ≤ countOppCommon18Loop defMask partMask
                                ((partMask >>> u0) &&& 1) u0 v0 99 99 18 0 0 :=
                              natBle_eq_true_iff.mp hok.2
                            let x₀ : Fin 18 := ⟨u0, by omega⟩
                            let y₀ : Fin 18 := ⟨v0, hv0_18⟩
                            have hxy₀ : x₀ ≠ y₀ := Fin.ne_of_val_ne (by dsimp [x₀, y₀]; omega)
                            have he₀_off : s(x₀, y₀) ∈ offDiagSym2 (Fin 18) :=
                              mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hxy₀)
                            have hrk₀ : sym2Rank s(x₀, y₀) = pairRankOrd u0 v0 :=
                              pairRank_eq_ord hu0v0
                            right; left
                            refine ⟨x₀, y₀, hxy₀, ?_, ?_⟩
                            · ext e
                              rw [Finset.mem_singleton]
                              constructor
                              · intro he
                                have he_off := hB_off e he
                                have htb := (hmem_B_iff e he_off).mp he
                                rw [hbm1, testBit_one_shiftLeft, decide_eq_true_eq] at htb
                                exact sym2Rank_injOn_offDiag 18 he_off he₀_off
                                  (htb.symm.trans hrk₀.symm)
                              · rintro rfl
                                rw [hmem_B_iff _ he₀_off, hbm1, hrk₀, testBit_one_shiftLeft]
                                simp
                            · rw [countOppCommon18Loop_sound defMask partMask
                                ((partMask >>> u0) &&& 1) u0 v0 99 99 18 0 0 rfl,
                                Nat.zero_add] at hcn0
                              refine hcn0.trans (Finset.card_le_card fun w hw ↦ ?_)
                              obtain ⟨_, hside, hwu, hwv, _, _, hdu, hdv⟩ := (mem_filter.mp hw).2
                              refine mem_filter.mpr ⟨hopp_mem x₀ w hside, ?_, ?_⟩
                              · exact (hH_def x₀ w (Fin.ne_of_val_ne (Ne.symm hwu))).mpr hdu
                              · exact (hH_def y₀ w (Fin.ne_of_val_ne (Ne.symm hwv))).mpr hdv
                    | false =>
                        rw [hk1] at hok
                        cases hord12 : (Nat.beq k 2 &&
                                        natBlt u0 v0 && natBlt v0 18 &&
                                        natBlt u1 v1 && natBlt v1 18) with
                        | false => rw [hord12] at hok; cases hok
                        | true =>
                            rw [hord12] at hok
                            dsimp only at hok
                            simp only [Bool.and_eq_true] at hord12
                            have hu0v0 : u0 < v0 := natBlt_eq_true_iff.mp hord12.1.1.1.2
                            have hv0_18 : v0 < 18 := natBlt_eq_true_iff.mp hord12.1.1.2
                            have hu1v1 : u1 < v1 := natBlt_eq_true_iff.mp hord12.1.2
                            have hv1_18 : v1 < 18 := natBlt_eq_true_iff.mp hord12.2
                            let prk0 := pairRankOrd u0 v0
                            let prk1 := pairRankOrd u1 v1
                            change (match (!Nat.beq prk0 prk1 &&
                                     Nat.beq badMask ((1 <<< prk0) ||| (1 <<< prk1))) with
                              | false => false
                              | true =>
                                Nat.ble 3 (countOppCommon18Loop defMask partMask
                                  ((partMask >>> u0) &&& 1) u0 v0 u1 v1 18 0 0) &&
                                Nat.ble 4 (countOppCommon18Loop defMask partMask
                                  ((partMask >>> u1) &&& 1) u1 v1 u0 v0 18 0 0)) = true at hok
                            cases hbm_chk :
                                (!Nat.beq prk0 prk1 &&
                                 Nat.beq badMask ((1 <<< prk0) ||| (1 <<< prk1))) with
                            | false => rw [hbm_chk] at hok; cases hok
                            | true =>
                                rw [hbm_chk] at hok
                                dsimp only at hok
                                rw [Bool.and_eq_true] at hbm_chk hok
                                rw [Bool.not_eq_true'] at hbm_chk
                                have hprk_ne : prk0 ≠ prk1 := natBeq_eq_false_iff.mp hbm_chk.1
                                have hbm2 : badMask = (1 <<< prk0) ||| (1 <<< prk1) :=
                                  Nat.eq_of_beq_eq_true hbm_chk.2
                                have hcn0 : 3 ≤ countOppCommon18Loop defMask partMask
                                    ((partMask >>> u0) &&& 1) u0 v0 u1 v1 18 0 0 :=
                                  natBle_eq_true_iff.mp hok.1
                                have hcn1 : 4 ≤ countOppCommon18Loop defMask partMask
                                    ((partMask >>> u1) &&& 1) u1 v1 u0 v0 18 0 0 :=
                                  natBle_eq_true_iff.mp hok.2
                                let x₀ : Fin 18 := ⟨u0, by omega⟩
                                let y₀ : Fin 18 := ⟨v0, hv0_18⟩
                                let x₁ : Fin 18 := ⟨u1, by omega⟩
                                let y₁ : Fin 18 := ⟨v1, hv1_18⟩
                                have hxy₀ : x₀ ≠ y₀ := Fin.ne_of_val_ne (by dsimp [x₀, y₀]; omega)
                                have hxy₁ : x₁ ≠ y₁ := Fin.ne_of_val_ne (by dsimp [x₁, y₁]; omega)
                                have he₀_off : s(x₀, y₀) ∈ offDiagSym2 (Fin 18) :=
                                  mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hxy₀)
                                have he₁_off : s(x₁, y₁) ∈ offDiagSym2 (Fin 18) :=
                                  mem_offDiagSym2_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hxy₁)
                                have hrk₀ : sym2Rank s(x₀, y₀) = prk0 := pairRank_eq_ord hu0v0
                                have hrk₁ : sym2Rank s(x₁, y₁) = prk1 := pairRank_eq_ord hu1v1
                                have he_ne : s(x₀, y₀) ≠ s(x₁, y₁) := fun h ↦
                                  hprk_ne (hrk₀.symm.trans ((congrArg sym2Rank h).trans hrk₁))
                                right; right
                                refine ⟨x₀, y₀, x₁, y₁, hxy₀, hxy₁, he_ne, ?_, ?_, ?_⟩
                                · ext e
                                  simp only [Finset.mem_insert, Finset.mem_singleton]
                                  constructor
                                  · intro he
                                    have he_off := hB_off e he
                                    have htb := (hmem_B_iff e he_off).mp he
                                    rw [hbm2, Nat.testBit_or, testBit_one_shiftLeft,
                                      testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq,
                                      decide_eq_true_eq] at htb
                                    rcases htb with h0 | h1
                                    · exact Or.inl (sym2Rank_injOn_offDiag 18 he_off he₀_off
                                        (h0.symm.trans hrk₀.symm))
                                    · exact Or.inr (sym2Rank_injOn_offDiag 18 he_off he₁_off
                                        (h1.symm.trans hrk₁.symm))
                                  · rintro (rfl | rfl)
                                    · rw [hmem_B_iff _ he₀_off, hbm2, hrk₀, Nat.testBit_or,
                                        testBit_one_shiftLeft]
                                      simp
                                    · rw [hmem_B_iff _ he₁_off, hbm2, hrk₁, Nat.testBit_or,
                                        testBit_one_shiftLeft, testBit_one_shiftLeft]
                                      simp
                                · rw [countOppCommon18Loop_sound defMask partMask
                                    ((partMask >>> u0) &&& 1) u0 v0 u1 v1 18 0 0 rfl,
                                    Nat.zero_add] at hcn0
                                  refine hcn0.trans (Finset.card_le_card fun w hw ↦ ?_)
                                  obtain ⟨_, hside, hwu0, hwv0, hwu1, hwv1, hdu, hdv⟩ :=
                                    (mem_filter.mp hw).2
                                  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hopp_mem x₀ w hside,
                                    (hH_def x₀ w (Fin.ne_of_val_ne (Ne.symm hwu0))).mpr hdu,
                                    (hH_def y₀ w (Fin.ne_of_val_ne (Ne.symm hwv0))).mpr hdv⟩, ?_⟩
                                  simp only [mem_insert, mem_singleton, not_or]
                                  exact ⟨Fin.ne_of_val_ne hwu1, Fin.ne_of_val_ne hwv1⟩
                                · rw [countOppCommon18Loop_sound defMask partMask
                                    ((partMask >>> u1) &&& 1) u1 v1 u0 v0 18 0 0 rfl,
                                    Nat.zero_add] at hcn1
                                  refine hcn1.trans (Finset.card_le_card fun w hw ↦ ?_)
                                  obtain ⟨_, hside, hwu1, hwv1, hwu0, hwv0, hdu, hdv⟩ :=
                                    (mem_filter.mp hw).2
                                  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hopp_mem x₁ w hside,
                                    (hH_def x₁ w (Fin.ne_of_val_ne (Ne.symm hwu1))).mpr hdu,
                                    (hH_def y₁ w (Fin.ne_of_val_ne (Ne.symm hwv1))).mpr hdv⟩, ?_⟩
                                  simp only [mem_insert, mem_singleton, not_or]
                                  exact ⟨Fin.ne_of_val_ne hwu0, Fin.ne_of_val_ne hwv0⟩
              rcases hH_or with rfl | rfl
              · exact Or.inl ⟨X₁, hcovH⟩
              · exact Or.inr ⟨X₁, hcovH⟩

/-- Soundness of `L18CoverRangeVerified` combined with subtemplate isomorphism/complement-isomorphism:
if `G` (or `Gᶜ`) embeds into an `18`-vertex template `idx < count` of `layer18`, then either `G` or
`Gᶜ` admits a `HasCoverKProperty` bipartition! -/
theorem l18CoverRangeVerified_sound {layer18 : NatTrie} {count idx target : ℕ}
    {G G' : SimpleGraph (Fin 18)}
    (hcov : L18CoverRangeVerified layer18 0 count)
    (hidx : idx < count)
    (hget : trieGet layer18 idx = some target)
    (hG' : RespectsMasks (gRMask18 target) (gBMask18 target) G')
    (hiso : (∃ π : Fin 18 ≃ Fin 18, ∀ x y : Fin 18, G'.Adj x y ↔ G.Adj (π x) (π y)) ∨
            (∃ π : Fin 18 ≃ Fin 18, ∀ x y : Fin 18, G'.Adj x y ↔ Gᶜ.Adj (π x) (π y))) :
    (∃ X₁ : Finset (Fin 18), @HasCoverKProperty (Fin 18) _ _ G (Classical.decRel _) X₁) ∨
    (∃ X₁ : Finset (Fin 18), @HasCoverKProperty (Fin 18) _ _ Gᶜ (Classical.decRel _) X₁) := by
  obtain ⟨gp, wit, hget', hwit⟩ := hcov idx (Nat.zero_le _) (by omega)
  rw [hget] at hget'
  injection hget' with hgp
  subst hgp
  have hcovG' := checkOneL18Cover_sound hG' hwit
  have hiso_lift : ∀ {A B : SimpleGraph (Fin 18)} (π : Fin 18 ≃ Fin 18),
      (∀ x y, A.Adj x y ↔ B.Adj (π x) (π y)) →
      ((∃ X, @HasCoverKProperty (Fin 18) _ _ A (Classical.decRel _) X) ∨
       (∃ X, @HasCoverKProperty (Fin 18) _ _ Aᶜ (Classical.decRel _) X)) →
      (∃ X, @HasCoverKProperty (Fin 18) _ _ B (Classical.decRel _) X) ∨
      (∃ X, @HasCoverKProperty (Fin 18) _ _ Bᶜ (Classical.decRel _) X) := by
    intro A B π hπ hAB
    have hsymm : ∀ x y : Fin 18, B.Adj x y ↔ A.Adj (π.symm x) (π.symm y) := by
      intro x y
      rw [hπ (π.symm x) (π.symm y), π.apply_symm_apply, π.apply_symm_apply]
    have hsymm_c : ∀ x y : Fin 18, Bᶜ.Adj x y ↔ Aᶜ.Adj (π.symm x) (π.symm y) := by
      intro x y
      simp only [compl_adj, ne_eq, π.symm.injective.eq_iff, hsymm x y]
    rcases hAB with ⟨X, hX⟩ | ⟨X, hXc⟩
    · exact Or.inl ⟨_, @hasCoverKProperty_of_iso _ _ _ _ _ _ B (Classical.decRel _)
        A (Classical.decRel _) π.symm hsymm X hX⟩
    · exact Or.inr ⟨_, @hasCoverKProperty_of_iso _ _ _ _ _ _ Bᶜ (Classical.decRel _)
        Aᶜ (Classical.decRel _) π.symm hsymm_c X hXc⟩
  rcases hiso with ⟨π, hπ⟩ | ⟨π, hπc⟩
  · exact hiso_lift π hπ hcovG'
  · rcases hiso_lift π hπc hcovG' with ⟨X, hGc⟩ | ⟨X, hGcc⟩
    · exact Or.inr ⟨X, hGc⟩
    · left
      refine ⟨X, ?_⟩
      convert hGcc using 2
      exact (compl_compl G).symm

end L18CoverSoundness

end Erdos76
