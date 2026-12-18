module

public import Erdos76.Lemma1SoundnessLP

/-!
# Soundness of `Lemma1Checker` Part II: Shared Active Missing-Edge Transition DAG

Proves (`0` `sorry`s, `0` `native_decide`, standard axioms only):
1. Soundness of `checkPermBijection`, `checkTargetEdgesMappedPack`, and `verifyOneCandidateStep`.
2. Soundness of candidate enumeration (`loopInternalV`, `loopInternalU`, `loopOneIsoCandidates`,
   `verifyAllCandidatesOfParent`) and inactive-vertex automorphisms.
3. Inductive missing-edge canonicalization (`exists_canonical_iso_of_missing_edges`): every graph
   `G : SimpleGraph (Fin n)` ($n \le 13$) with $m \le 13$ missing edges whose active-vertex count
   and co-degree lie within the unpruned DAG thresholds is isomorphic via an explicit
   `Equiv.Perm (Fin n)` to a canonical graph in `layers m`.
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker
open scoped NNReal BigOperators

namespace Erdos76

section ActiveAndPermHelpers

/-- Number of active vertices (incident to at least one missing edge) of `H`. -/
def activeCard {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg H u)).card

lemma codeg_eq_of_perm_iso {n : ℕ}
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : Fin n ≃ Fin n) (hφ : ∀ x y : Fin n, G.Adj x y ↔ H.Adj (φ x) (φ y))
    (u : Fin n) :
    codeg G u = codeg H (φ u) := by
  unfold codeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hImg : Hᶜ.neighborFinset (φ u) = (Gᶜ.neighborFinset u).image φ := by
    ext y
    simp only [mem_neighborFinset, compl_adj, Finset.mem_image]
    constructor
    · rintro ⟨hne, hnadj⟩
      refine ⟨φ.symm y, ⟨?_, ?_⟩, φ.apply_symm_apply y⟩
      · intro h; apply hne; rw [h, φ.apply_symm_apply]
      · rw [hφ, φ.apply_symm_apply]; exact hnadj
    · rintro ⟨z, ⟨hne, hnadj⟩, rfl⟩
      exact ⟨φ.injective.ne hne, by rwa [← hφ]⟩
  rw [hImg, Finset.card_image_of_injective _ φ.injective]

lemma activeCard_eq_of_perm_iso {n : ℕ}
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : Fin n ≃ Fin n) (hφ : ∀ x y : Fin n, G.Adj x y ↔ H.Adj (φ x) (φ y)) :
    activeCard G = activeCard H := by
  unfold activeCard
  have hImg : (Finset.univ : Finset (Fin n)).filter (fun v ↦ 0 < codeg H v) =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)).image φ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hpos
      refine ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩
      rw [codeg_eq_of_perm_iso φ hφ, φ.apply_symm_apply]
      exact hpos
    · rintro ⟨u, hpos, rfl⟩
      rwa [← codeg_eq_of_perm_iso φ hφ]
  rw [hImg, Finset.card_image_of_injective _ φ.injective]

lemma card_filter_val_lt {n k : ℕ} (hkn : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k)).card = k := by
  let emb : Fin k → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
  have hEq : (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k) =
      (Finset.univ : Finset (Fin k)).image emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
  rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- When `gK parent = activeCard (packedToSimpleGraph n parent)`, a vertex `u : Fin n` has
`0 < codeg` iff `u.1 < gK parent`. -/
lemma packedToSimpleGraph_codeg_pos_iff {n r parent : ℕ}
    (hn13 : n ≤ 13) (hkn : gK parent ≤ n) (hwf : checkPackedGraphWF r parent = true)
    (hact : gK parent = activeCard (packedToSimpleGraph n parent)) (u : Fin n) :
    0 < codeg (packedToSimpleGraph n parent) u ↔ u.1 < gK parent := by
  obtain ⟨_, _, hzero⟩ := packedToSimpleGraph_missing_and_codeg hn13 hkn hwf
  set H := packedToSimpleGraph n parent
  have hsub : (Finset.univ : Finset (Fin n)).filter (fun x ↦ 0 < codeg H x) ⊆
      (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.1 < gK parent) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hge
    have h0 := hzero x (by omega)
    exact Nat.ne_of_gt hx h0
  have hEq : (Finset.univ : Finset (Fin n)).filter (fun x ↦ 0 < codeg H x) =
      (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.1 < gK parent) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_filter_val_lt hkn]
    exact hact.le
  have := Finset.ext_iff.mp hEq u
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this

/-- Any permutation of `Fin n` that fixes `{z | z.1 < gK parent}` pointwise is an automorphism of
`packedToSimpleGraph n parent`. -/
lemma perm_fixing_lt_iso {n r parent : ℕ}
    (hn13 : n ≤ 13) (hkn : gK parent ≤ n) (hwf : checkPackedGraphWF r parent = true)
    (τ : Fin n ≃ Fin n) (hfix : ∀ z : Fin n, z.1 < gK parent → τ z = z)
    (a b : Fin n) :
    (packedToSimpleGraph n parent).Adj a b ↔
      (packedToSimpleGraph n parent).Adj (τ a) (τ b) := by
  obtain ⟨_, _, hzero⟩ := packedToSimpleGraph_missing_and_codeg hn13 hkn hwf
  set H := packedToSimpleGraph n parent
  have hfull : ∀ x y : Fin n, gK parent ≤ x.1 → x ≠ y → H.Adj x y := by
    intro x y hkx hne
    have h0 : codeg H x = 0 := hzero x hkx
    by_contra hnadj
    have hmem : y ∈ Hᶜ.neighborFinset x := by
      rw [mem_neighborFinset, compl_adj]
      exact ⟨hne, hnadj⟩
    have hpos : 0 < codeg H x := by
      unfold codeg
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, hmem⟩
    omega
  have hge_map : ∀ z : Fin n, gK parent ≤ z.1 → gK parent ≤ (τ z).1 := by
    intro z hge
    by_contra hlt
    have hlt' : (τ z).1 < gK parent := by omega
    have := τ.injective (hfix (τ z) hlt')
    rw [this] at hlt'
    omega
  by_cases hab : a = b
  · subst hab; simp
  · have hτab : τ a ≠ τ b := τ.injective.ne hab
    by_cases ha : a.1 < gK parent
    · by_cases hb : b.1 < gK parent
      · rw [hfix a ha, hfix b hb]
      · have hgb : gK parent ≤ b.1 := by omega
        exact ⟨fun _ ↦ (hfull (τ b) (τ a) (hge_map b hgb) (Ne.symm hτab)).symm,
          fun _ ↦ (hfull b a hgb (Ne.symm hab)).symm⟩
    · have hga : gK parent ≤ a.1 := by omega
      exact ⟨fun _ ↦ hfull (τ a) (τ b) (hge_map a hga) hτab,
        fun _ ↦ hfull a b hga hab⟩

lemma codeg_deleteEdges_pair {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {u₀ v₀ : Fin n} (hadj : H.Adj u₀ v₀) (z : Fin n) :
    codeg (H.deleteEdges {s(u₀, v₀)}) z =
      codeg H z + (if z = u₀ then 1 else 0) + (if z = v₀ then 1 else 0) := by
  have huv : u₀ ≠ v₀ := H.ne_of_adj hadj
  unfold codeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hzu : z = u₀
  · subst hzu
    have hzv : z ≠ v₀ := huv
    have hnot : v₀ ∉ Hᶜ.neighborFinset z := by
      rw [mem_neighborFinset, compl_adj]; intro h; exact h.2 hadj
    have hEq : (H.deleteEdges {s(z, v₀)})ᶜ.neighborFinset z =
        insert v₀ (Hᶜ.neighborFinset z) := by
      ext w
      simp only [mem_neighborFinset, compl_adj, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Finset.mem_insert, Sym2.eq_iff]
      by_cases hwv : w = v₀
      · subst hwv; simp [huv]
      · by_cases hwz : w = z
        · subst hwz; simp [hwv]
        · tauto
    rw [hEq, Finset.card_insert_of_notMem hnot]
    simp [hzv]
  · by_cases hzv : z = v₀
    · subst hzv
      have hnot : u₀ ∉ Hᶜ.neighborFinset z := by
        rw [mem_neighborFinset, compl_adj]; intro h; exact h.2 hadj.symm
      have hEq : (H.deleteEdges {s(u₀, z)})ᶜ.neighborFinset z =
          insert u₀ (Hᶜ.neighborFinset z) := by
        ext w
        simp only [mem_neighborFinset, compl_adj, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Finset.mem_insert, Sym2.eq_iff]
        by_cases hwu : w = u₀
        · subst hwu; simp [huv.symm]
        · by_cases hwz : w = z
          · subst hwz; simp [hwu]
          · tauto
      rw [hEq, Finset.card_insert_of_notMem hnot]
      simp [hzu]
    · have hEq : (H.deleteEdges {s(u₀, v₀)})ᶜ.neighborFinset z = Hᶜ.neighborFinset z := by
        ext w
        simp only [mem_neighborFinset, compl_adj, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        tauto
      rw [hEq]
      simp [hzu, hzv]

private lemma maxDegAfterAddLoop_zero (gPack eu ev best : ℕ) :
    maxDegAfterAddLoop gPack eu ev 0 best = best := rfl

private lemma maxDegAfterAddLoop_succ (gPack eu ev z best : ℕ) :
    maxDegAfterAddLoop gPack eu ev (z + 1) best =
      forceNat (natMax best (gDegAt gPack z +
        (match Nat.beq z eu with | true => 1 | false => 0) +
        (match Nat.beq z ev with | true => 1 | false => 0)))
        (fun best' => maxDegAfterAddLoop gPack eu ev z best') := rfl

lemma maxDegAfterAdd_le_of_codeg_le {n r parent newK eu ev bound : ℕ}
    (hn13 : n ≤ 13) (hnewK_n : newK ≤ n) (hk_le : gK parent ≤ newK)
    (hwf : checkPackedGraphWF r parent = true)
    (heuv : eu < ev) (hevK : ev < newK)
    (hadj : (packedToSimpleGraph n parent).Adj ⟨eu, by omega⟩ ⟨ev, by omega⟩)
    (hdeg : ∀ x : Fin n,
      codeg ((packedToSimpleGraph n parent).deleteEdges
        {s((⟨eu, by omega⟩ : Fin n), ⟨ev, by omega⟩)}) x ≤ bound) :
    maxDegAfterAdd parent newK eu ev ≤ bound := by
  obtain ⟨_, hcodegP, _⟩ :=
    packedToSimpleGraph_missing_and_codeg hn13 (hk_le.trans hnewK_n) hwf
  unfold maxDegAfterAdd
  suffices hloop : ∀ rem best, rem ≤ newK → best ≤ bound →
      maxDegAfterAddLoop parent eu ev rem best ≤ bound by
    exact hloop newK 0 le_rfl (Nat.zero_le _)
  intro rem
  induction rem with
  | zero =>
    intro best _ hbest
    rw [maxDegAfterAddLoop_zero]
    exact hbest
  | succ z ih =>
    intro best hz hbest
    rw [maxDegAfterAddLoop_succ]
    rw [forceNat_eq, natMax_eq_max]
    refine ih _ (by omega) (max_le hbest ?_)
    let zf : Fin n := ⟨z, by omega⟩
    let uf : Fin n := ⟨eu, by omega⟩
    let vf : Fin n := ⟨ev, by omega⟩
    have hcz := codeg_deleteEdges_pair (packedToSimpleGraph n parent) hadj zf
    rw [hcodegP zf] at hcz
    dsimp only [zf] at hcz
    have h1 : (match Nat.beq z eu with | true => 1 | false => 0) =
        (if zf = uf then 1 else 0) := by
      by_cases h : z = eu
      · subst h; simp [zf, uf, Nat.beq_refl]
      · have hne : zf ≠ uf := fun hc ↦ h (congrArg Fin.val hc)
        have hb : Nat.beq z eu = false := natBeq_eq_false_iff.mpr h
        simp [hb, hne]
    have h2 : (match Nat.beq z ev with | true => 1 | false => 0) =
        (if zf = vf then 1 else 0) := by
      by_cases h : z = ev
      · subst h; simp [zf, vf, Nat.beq_refl]
      · have hne : zf ≠ vf := fun hc ↦ h (congrArg Fin.val hc)
        have hb : Nat.beq z ev = false := natBeq_eq_false_iff.mpr h
        simp [hb, hne]
    change (gDegAt parent z + (match Nat.beq z eu with | true => 1 | false => 0)) +
      (match Nat.beq z ev with | true => 1 | false => 0) ≤ bound
    rw [h1, h2, ← hcz]
    exact hdeg zf

end ActiveAndPermHelpers

/-! ### 2. `checkPermBijection`, `checkTargetEdgesMappedPack` & `verifyOneCandidateStep` Soundness -/

section CandidateStepSoundness

private lemma checkPermBijectionLoop_zero (newK permPack seen : ℕ) :
    checkPermBijectionLoop newK permPack 0 seen = Nat.beq seen ((1 <<< newK) - 1) := rfl

private lemma checkPermBijectionLoop_succ (newK permPack i seen : ℕ) :
    checkPermBijectionLoop newK permPack (i + 1) seen =
      (forceNat (permAt permPack i) fun pi =>
       match natBlt pi newK with
       | true =>
           forceNat (seen ||| (1 <<< pi)) fun seen' =>
           checkPermBijectionLoop newK permPack i seen'
       | false => false) := rfl

lemma checkPermBijectionLoop_spec {newK permPack rem seen : ℕ}
    (hok : checkPermBijectionLoop newK permPack rem seen = true) :
    (∀ i < rem, permAt permPack i < newK) ∧
    (∀ j < newK, seen.testBit j = true ∨ ∃ i < rem, permAt permPack i = j) := by
  induction rem generalizing seen with
  | zero =>
    rw [checkPermBijectionLoop_zero] at hok
    have hseen : seen = (1 <<< newK) - 1 := Nat.eq_of_beq_eq_true hok
    refine ⟨fun _ h ↦ by omega, fun j hj ↦ Or.inl ?_⟩
    rw [hseen, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  | succ i ih =>
    rw [checkPermBijectionLoop_succ] at hok
    rw [forceNat_eq] at hok
    set pi := permAt permPack i
    cases hlt_b : natBlt pi newK with
    | false => rw [hlt_b] at hok; cases hok
    | true =>
      rw [hlt_b] at hok
      dsimp only at hok
      rw [forceNat_eq] at hok
      have hlt : pi < newK := natBlt_eq_true_iff.mp hlt_b
      obtain ⟨hall_lt, hcov⟩ := ih hok
      refine ⟨fun m hm ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hmi : m = i
        · subst hmi; exact hlt
        · exact hall_lt m (by omega)
      · rcases hcov j hj with htb | ⟨m, hm, hpm⟩
        · rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at htb
          rcases htb with htb0 | rfl
          · exact Or.inl htb0
          · exact Or.inr ⟨i, Nat.lt_succ_self i, rfl⟩
        · exact Or.inr ⟨m, by omega, hpm⟩

/-- Construct an explicit bijection `π : Fin n ≃ Fin n` from `checkPermBijection newK permPack = true`
($\mathrm{newK} \le n$). -/
theorem checkPermBijection_sound {n newK permPack : ℕ}
    (hkn : newK ≤ n) (hok : checkPermBijection newK permPack = true) :
    ∃ π : Fin n ≃ Fin n,
      ∀ (i : ℕ) (hi : i < newK),
        (π ⟨i, lt_of_lt_of_le hi hkn⟩).1 = permAt permPack i := by
  unfold checkPermBijection at hok
  obtain ⟨hall_lt, hcov⟩ := checkPermBijectionLoop_spec hok
  let f : Fin n → Fin n := fun x ↦
    if hx : x.1 < newK then ⟨permAt permPack x.1, lt_of_lt_of_le (hall_lt x.1 hx) hkn⟩ else x
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : y.1 < newK
    · rcases hcov y.1 hy with htb0 | ⟨i, hi, hpi⟩
      · rw [Nat.zero_testBit] at htb0; cases htb0
      · refine ⟨⟨i, lt_of_lt_of_le hi hkn⟩, ?_⟩
        dsimp [f]; simp only [hi, ↓reduceDIte]; exact Fin.ext hpi
    · refine ⟨y, ?_⟩
      dsimp [f]; simp only [hy, ↓reduceDIte]
  let π := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
  refine ⟨π, fun i hi ↦ ?_⟩
  change (f ⟨i, lt_of_lt_of_le hi hkn⟩).1 = permAt permPack i
  dsimp [f]; simp only [hi, ↓reduceDIte]

private lemma checkTargetEdgesMappedPack_succ (origPlusMask permPack rem ep : ℕ) :
    checkTargetEdgesMappedPack origPlusMask permPack (rem + 1) ep =
      (forceNat (permAt permPack (ep &&& 15)) fun pi =>
       forceNat (permAt permPack ((ep >>> 4) &&& 15)) fun pj =>
       match Nat.beq ((origPlusMask >>> pairRank pi pj) &&& 1) 1 with
       | true =>
           forceNat (ep >>> 8) fun ep' =>
           checkTargetEdgesMappedPack origPlusMask permPack rem ep'
       | false => false) := rfl

lemma checkTargetEdgesMappedPack_sound {origPlusMask permPack rem ep : ℕ}
    (hok : checkTargetEdgesMappedPack origPlusMask permPack rem ep = true) :
    ∀ p ∈ unpackEdgeList rem ep,
      origPlusMask.testBit (pairRank (permAt permPack p.1) (permAt permPack p.2)) = true := by
  induction rem generalizing ep with
  | zero =>
    intro p hp; simp [unpackEdgeList] at hp
  | succ r ih =>
    rw [checkTargetEdgesMappedPack_succ] at hok
    simp only [forceNat_eq] at hok
    cases hbit : Nat.beq
        ((origPlusMask >>> pairRank (permAt permPack (ep &&& 15))
          (permAt permPack ((ep >>> 4) &&& 15))) &&& 1) 1 with
    | false => rw [hbit] at hok; cases hok
    | true =>
      rw [hbit] at hok
      dsimp only at hok
      intro p hp
      simp only [unpackEdgeList, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact (beq_shift_and_one_one_iff origPlusMask _).mp hbit
      · exact ih hok p hp'

/-- Soundness of `verifyOneCandidateStep`: when `newK ≤ maxKNext` and `codeg H' ≤ maxDegNext`,
`w = 0` is impossible, and the verified permutation maps `H'` isomorphically to `target`. -/
theorem verifyOneCandidateStep_sound
    {n r maxKNext maxDegNext nextCount parent newK eu ev : ℕ}
    {nextLayer : NatTrie} {cs cs1 : List ℕ}
    (hn13 : n ≤ 13) (hnewK_n : newK ≤ n) (hk_le : gK parent ≤ newK)
    (hwfP : checkPackedGraphWF r parent = true)
    (hnextWF : LayerRangeWF (r + 1) nextLayer 0 nextCount)
    (hnextSupp : checkTrieSupportLt nextLayer 0 1 nextCount = true)
    (heuv : eu < ev) (hevK : ev < newK)
    (hnewK_max : newK ≤ maxKNext)
    (hdeg_max : ∀ x : Fin n,
      codeg ((packedToSimpleGraph n parent).deleteEdges
        {s((⟨eu, by omega⟩ : Fin n), ⟨ev, by omega⟩)}) x ≤ maxDegNext)
    (hok : verifyOneCandidateStep maxKNext maxDegNext nextLayer parent newK eu ev cs = some cs1) :
    ∃ tIdx < nextCount, ∃ target,
      nextLayer.get? tIdx = some target ∧
      gK target = newK ∧
      ∃ ψ : Fin n ≃ Fin n,
        ∀ x y : Fin n,
          ((packedToSimpleGraph n parent).deleteEdges
            {s((⟨eu, by omega⟩ : Fin n), ⟨ev, by omega⟩)}).Adj x y ↔
            (packedToSimpleGraph n target).Adj (ψ x) (ψ y) := by
  cases cs with
  | nil => unfold verifyOneCandidateStep at hok; cases hok
  | cons w cs_rest =>
    unfold verifyOneCandidateStep at hok
    cases hpre : ((!(natBlt eu ev && natBlt ev newK)) || gIsMissingOrd parent eu ev) with
    | true => rw [hpre] at hok; cases hok
    | false =>
      rw [hpre] at hok
      dsimp only at hok
      rw [Bool.or_eq_false_iff] at hpre
      have hnot_miss : gIsMissingOrd parent eu ev = false := hpre.2
      let uf : Fin n := ⟨eu, by omega⟩
      let vf : Fin n := ⟨ev, by omega⟩
      have hadj_uv : (packedToSimpleGraph n parent).Adj uf vf := by
        refine ⟨Fin.ne_of_val_ne (by dsimp [uf, vf]; omega), ?_⟩
        rw [← gIsMissingOrd_eq_gIsMissing heuv]; exact hnot_miss
      have hmd_le : maxDegAfterAdd parent newK eu ev ≤ maxDegNext :=
        maxDegAfterAdd_le_of_codeg_le hn13 hnewK_n hk_le hwfP heuv hevK hadj_uv hdeg_max
      cases hw0 : Nat.beq w 0 with
      | true =>
        rw [hw0] at hok
        dsimp only at hok
        rw [forceNat_eq] at hok
        cases hpr : (natBlt maxKNext newK || natBlt maxDegNext (maxDegAfterAdd parent newK eu ev)) with
        | false => rw [hpr] at hok; cases hok
        | true =>
          rw [Bool.or_eq_true] at hpr
          rcases hpr with hk_gt | hd_gt
          · have := natBlt_eq_true_iff.mp hk_gt; omega
          · have := natBlt_eq_true_iff.mp hd_gt; omega
      | false =>
        rw [hw0] at hok
        dsimp only at hok
        cases htag : Nat.beq (w &&& 1) 1 with
        | false => rw [htag] at hok; cases hok
        | true =>
          rw [htag] at hok
          dsimp only at hok
          simp only [forceNat_eq] at hok
          set tIdx := (w >>> 1) &&& 0x7fffff
          set permPack := w >>> 24
          cases hgetT : nextLayer.get? tIdx with
          | none => rw [hgetT] at hok; cases hok
          | some target =>
            rw [hgetT] at hok
            dsimp only at hok
            set origPlusMask := gEdgeMask parent ||| (1 <<< pairRankOrd eu ev)
            cases hall : (Nat.beq (gK target) newK &&
                  Nat.beq (gNumEdges target) (gNumEdges parent + 1) &&
                  checkPermBijection newK permPack &&
                  checkTargetEdgesMappedPack origPlusMask permPack
                    (gNumEdges target) (gEdgesPack target)) with
            | false => rw [hall] at hok; cases hok
            | true =>
              simp only [Bool.and_eq_true] at hall
              rcases hall with ⟨⟨⟨hgkT_b, htne_b⟩, hperm_b⟩, hmap_b⟩
              have hgkT : gK target = newK := Nat.eq_of_beq_eq_true hgkT_b
              have htIdx_lt : tIdx < nextCount := checkTrieSupportLt_sound hnextSupp hgetT
              obtain ⟨tp1, hget1, hwfT⟩ := hnextWF tIdx (Nat.zero_le _) (by omega)
              rw [hgetT] at hget1; injection hget1 with htp1; subst htp1
              obtain ⟨_, hneP, _, _, _, _, _, _, _, _, _⟩ := checkPackedGraphWF_sound hwfP
              obtain ⟨_, hneT, _, ST, hST_card, hST_ord, hST_list, hST_mask, _, _, _⟩ :=
                checkPackedGraphWF_sound hwfT
              obtain ⟨π, hπ_lt⟩ := checkPermBijection_sound hnewK_n hperm_b
              have hmapped := checkTargetEdgesMappedPack_sound hmap_b
              rw [hneT] at hmapped
              set H := packedToSimpleGraph n parent
              set H' := H.deleteEdges {s(uf, vf)}
              set T := packedToSimpleGraph n target
              -- Characterize H'ᶜ.Adj via origPlusMask.testBit
              have hH'compl : ∀ x y : Fin n,
                  H'ᶜ.Adj x y ↔ x ≠ y ∧ origPlusMask.testBit (pairRank x.1 y.1) = true := by
                intro x y
                simp only [H', H, compl_adj, SimpleGraph.deleteEdges_adj,
                  Set.mem_singleton_iff, packedToSimpleGraph_adj, origPlusMask,
                  Nat.testBit_or, testBit_one_shiftLeft]
                by_cases hxy : x = y
                · subst hxy; simp
                · have hrk78 : pairRank x.1 y.1 < 78 :=
                    (pairRank_lt (Fin.val_ne_of_ne hxy) x.2 y.2).trans_le (choose2Fast_mono hn13)
                  rw [gIsMissing_eq_testBit_gEdgeMask hrk78]
                  have heq_iff : pairRankOrd eu ev = pairRank x.1 y.1 ↔ s(x, y) = s(uf, vf) := by
                    constructor
                    · intro hrk_eq
                      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h1 | h1
                      · rw [pairRank_eq_ord h1] at hrk_eq
                        obtain ⟨ha, hb⟩ := pairRankOrd_inj heuv h1 hrk_eq
                        rw [show x = uf from Fin.ext ha.symm, show y = vf from Fin.ext hb.symm]
                      · rw [pairRank_comm, pairRank_eq_ord h1] at hrk_eq
                        obtain ⟨ha, hb⟩ := pairRankOrd_inj heuv h1 hrk_eq
                        rw [show y = uf from Fin.ext ha.symm, show x = vf from Fin.ext hb.symm,
                          Sym2.eq_swap]
                    · intro hsym
                      rw [Sym2.eq_iff] at hsym
                      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact (pairRank_eq_ord heuv).symm
                      · rw [pairRank_comm]; exact (pairRank_eq_ord heuv).symm
                  simp only [Bool.or_eq_true, decide_eq_true_eq, heq_iff]
                  cases htb : (gEdgeMask parent).testBit (pairRank x.1 y.1) <;>
                    by_cases hs : s(x, y) = s(uf, vf) <;> simp [hxy, hs]
              -- Show Sym2.map π maps Tᶜ.edgeFinset into H'ᶜ.edgeFinset
              have hSub : Tᶜ.edgeFinset.image (Sym2.map π) ⊆ H'ᶜ.edgeFinset := by
                intro e' he'
                obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
                induction e using Sym2.ind with
                | _ x y =>
                  have hT_compl : Tᶜ.Adj x y ↔ x ≠ y ∧ gIsMissing target x.1 y.1 = true :=
                    packedToSimpleGraph_compl_adj
                  rw [mem_edgeFinset, mem_edgeSet, hT_compl] at he
                  rcases he with ⟨hxy, hmissT⟩
                  have hrk78 : pairRank x.1 y.1 < 78 :=
                    (pairRank_lt (Fin.val_ne_of_ne hxy) x.2 y.2).trans_le (choose2Fast_mono hn13)
                  rw [gIsMissing_eq_testBit_gEdgeMask hrk78, hST_mask] at hmissT
                  obtain ⟨p, hpST, hprk⟩ := hmissT
                  obtain ⟨hp12, hp2k⟩ := hST_ord p hpST
                  rw [hgkT] at hp2k
                  have hp_list : p ∈ unpackEdgeList (r + 1) (gEdgesPack target) :=
                    (hST_list p).mp hpST
                  have hbit_map := hmapped p hp_list
                  let px : Fin n := ⟨p.1, by omega⟩
                  let py : Fin n := ⟨p.2, by omega⟩
                  have hπpx : (π px).1 = permAt permPack p.1 := hπ_lt p.1 (by omega)
                  have hπpy : (π py).1 = permAt permPack p.2 := hπ_lt p.2 hp2k
                  rw [← hπpx, ← hπpy] at hbit_map
                  have hsym_eq : s(x, y) = s(px, py) := by
                    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h1 | h1
                    · rw [pairRank_eq_ord h1] at hprk
                      obtain ⟨ha, hb⟩ := pairRankOrd_inj hp12 h1 hprk
                      rw [show x = px from Fin.ext ha.symm, show y = py from Fin.ext hb.symm]
                    · rw [pairRank_comm, pairRank_eq_ord h1] at hprk
                      obtain ⟨ha, hb⟩ := pairRankOrd_inj hp12 h1 hprk
                      rw [show y = px from Fin.ext ha.symm, show x = py from Fin.ext hb.symm,
                        Sym2.eq_swap]
                  have hmap_eq : Sym2.map π s(x, y) = s(π px, π py) := by rw [hsym_eq]; rfl
                  rw [hmap_eq, mem_edgeFinset, mem_edgeSet, hH'compl]
                  exact ⟨π.injective.ne (Fin.ne_of_val_ne (by dsimp [px, py]; omega)), hbit_map⟩
              -- Compare cardinalities: both equal r + 1!
              obtain ⟨hnumT, _, _⟩ :=
                packedToSimpleGraph_missing_and_codeg hn13 (hgkT ▸ hnewK_n) hwfT
              obtain ⟨hnumP, _, _⟩ :=
                packedToSimpleGraph_missing_and_codeg hn13 (hk_le.trans hnewK_n) hwfP
              have hnumH' : H'ᶜ.edgeFinset.card = r + 1 := by
                change numMissingEdges H' = r + 1
                rw [numMissingEdges_deleteEdges_singleton H
                  (mem_edgeFinset.mpr hadj_uv), hnumP]
              have hCardImg : (Tᶜ.edgeFinset.image (Sym2.map π)).card = r + 1 := by
                rw [Finset.card_image_of_injective _ (Sym2.map.injective π.injective)]
                exact hnumT
              have hEqFinset : Tᶜ.edgeFinset.image (Sym2.map π) = H'ᶜ.edgeFinset :=
                Finset.eq_of_subset_of_card_le hSub (by omega)
              refine ⟨tIdx, htIdx_lt, target, hgetT, hgkT, π.symm, fun x y ↦ ?_⟩
              by_cases hxy : x = y
              · subst hxy; simp
              · have hcompl_iff : H'ᶜ.Adj x y ↔ Tᶜ.Adj (π.symm x) (π.symm y) := by
                  rw [← mem_edgeSet, ← mem_edgeFinset, ← hEqFinset,
                    ← mem_edgeSet, ← mem_edgeFinset]
                  simp only [Finset.mem_image]
                  constructor
                  · rintro ⟨e, he, hmap⟩
                    have : e = s(π.symm x, π.symm y) := by
                      apply Sym2.map.injective π.injective
                      simpa using hmap
                    rwa [← this]
                  · intro he
                    exact ⟨s(π.symm x, π.symm y), he, by simp⟩
                have hH'c : H'ᶜ.Adj x y ↔ x ≠ y ∧ ¬ H'.Adj x y := compl_adj H' x y
                have hTc : Tᶜ.Adj (π.symm x) (π.symm y) ↔
                    π.symm x ≠ π.symm y ∧ ¬ T.Adj (π.symm x) (π.symm y) :=
                  compl_adj T (π.symm x) (π.symm y)
                have hπxy : π.symm x ≠ π.symm y := π.symm.injective.ne hxy
                rw [hH'c, hTc] at hcompl_iff
                constructor
                · intro h
                  by_contra hnT
                  exact (hcompl_iff.mpr ⟨hπxy, hnT⟩).2 h
                · intro h
                  by_contra hnH
                  exact (hcompl_iff.mp ⟨hxy, hnH⟩).2 h

end CandidateStepSoundness

/-! ### 3. Candidate Extraction from `verifyAllCandidatesOfParent` -/

section CandidateLoopExtraction

private lemma loopInternalV_succ (maxK maxD : ℕ) (nextLayer : NatTrie)
    (parent k u vRem v : ℕ) (s : List ℕ) :
    loopInternalV maxK maxD nextLayer parent k u (vRem + 1) v s =
      (forceNat (v + 1) fun v1 =>
       match gIsMissingOrd parent u v with
       | true => loopInternalV maxK maxD nextLayer parent k u vRem v1 s
       | false =>
           match verifyOneCandidateStep maxK maxD nextLayer parent k u v s with
           | none => none
           | some s' => loopInternalV maxK maxD nextLayer parent k u vRem v1 s') := rfl

private lemma loopInternalU_succ (maxK maxD : ℕ) (nextLayer : NatTrie)
    (parent k uRem u : ℕ) (s : List ℕ) :
    loopInternalU maxK maxD nextLayer parent k (uRem + 1) u s =
      (forceNat (u + 1) fun u1 =>
       forceNat (k - u1) fun vf =>
       match loopInternalV maxK maxD nextLayer parent k u vf u1 s with
       | none => none
       | some s' => loopInternalU maxK maxD nextLayer parent k uRem u1 s') := rfl

private lemma loopOneIsoCandidates_succ (maxK maxD : ℕ) (nextLayer : NatTrie)
    (parent k k1 uRem u : ℕ) (s : List ℕ) :
    loopOneIsoCandidates maxK maxD nextLayer parent k k1 (uRem + 1) u s =
      (match verifyOneCandidateStep maxK maxD nextLayer parent k1 u k s with
       | none => none
       | some s' =>
           forceNat (u + 1) fun u1 =>
           loopOneIsoCandidates maxK maxD nextLayer parent k k1 uRem u1 s') := rfl

lemma loopInternalV_extract {maxK maxD parent k u vFuel vStart ev : ℕ}
    {nextLayer : NatTrie} {s s' : List ℕ}
    (hlo : vStart ≤ ev) (hhi : ev < vStart + vFuel)
    (hnot_miss : gIsMissingOrd parent u ev = false)
    (hok : loopInternalV maxK maxD nextLayer parent k u vFuel vStart s = some s') :
    ∃ c1 c2 : List ℕ,
      verifyOneCandidateStep maxK maxD nextLayer parent k u ev c1 = some c2 := by
  induction vFuel generalizing vStart s with
  | zero => omega
  | succ vRem ih =>
    rw [loopInternalV_succ] at hok
    rw [forceNat_eq] at hok
    by_cases heq : vStart = ev
    · subst heq
      rw [hnot_miss] at hok
      dsimp only at hok
      cases hstep : verifyOneCandidateStep maxK maxD nextLayer parent k u vStart s with
      | none => rw [hstep] at hok; cases hok
      | some s1 => exact ⟨s, s1, hstep⟩
    · cases hm : gIsMissingOrd parent u vStart with
      | true =>
        rw [hm] at hok
        exact ih (by omega) (by omega) hok
      | false =>
        rw [hm] at hok
        dsimp only at hok
        cases hstep : verifyOneCandidateStep maxK maxD nextLayer parent k u vStart s with
        | none => rw [hstep] at hok; cases hok
        | some s1 =>
          rw [hstep] at hok
          exact ih (by omega) (by omega) hok

lemma loopInternalU_extract {maxK maxD parent k uFuel uStart eu ev : ℕ}
    {nextLayer : NatTrie} {s s' : List ℕ}
    (hk_sum : uStart + uFuel = k)
    (hlo : uStart ≤ eu) (heuv : eu < ev) (hevK : ev < k)
    (hnot_miss : gIsMissingOrd parent eu ev = false)
    (hok : loopInternalU maxK maxD nextLayer parent k uFuel uStart s = some s') :
    ∃ c1 c2 : List ℕ,
      verifyOneCandidateStep maxK maxD nextLayer parent k eu ev c1 = some c2 := by
  induction uFuel generalizing uStart s with
  | zero => omega
  | succ uRem ih =>
    rw [loopInternalU_succ] at hok
    simp only [forceNat_eq] at hok
    cases hV : loopInternalV maxK maxD nextLayer parent k uStart
        (k - (uStart + 1)) (uStart + 1) s with
    | none => rw [hV] at hok; cases hok
    | some s1 =>
      rw [hV] at hok
      by_cases heq : uStart = eu
      · subst heq
        exact loopInternalV_extract (by omega) (by omega) hnot_miss hV
      · exact ih (by omega) (by omega) hok

lemma loopOneIsoCandidates_extract {maxK maxD parent k k1 uFuel uStart eu : ℕ}
    {nextLayer : NatTrie} {s s' : List ℕ}
    (hlo : uStart ≤ eu) (hhi : eu < uStart + uFuel)
    (hok : loopOneIsoCandidates maxK maxD nextLayer parent k k1 uFuel uStart s = some s') :
    ∃ c1 c2 : List ℕ,
      verifyOneCandidateStep maxK maxD nextLayer parent k1 eu k c1 = some c2 := by
  induction uFuel generalizing uStart s with
  | zero => omega
  | succ uRem ih =>
    rw [loopOneIsoCandidates_succ] at hok
    cases hstep : verifyOneCandidateStep maxK maxD nextLayer parent k1 uStart k s with
    | none => rw [hstep] at hok; cases hok
    | some s1 =>
      rw [hstep] at hok
      dsimp only at hok
      rw [forceNat_eq] at hok
      by_cases heq : uStart = eu
      · subst heq; exact ⟨s, s1, hstep⟩
      · exact ih (by omega) (by omega) hok

/-- Complete single-step DAG transition theorem (`dagStep_sound`). -/
theorem dagStep_sound
    {n r maxKNext maxDegNext countR countNext idx parent : ℕ}
    {layerR nextLayer : NatTrie}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn13 : n ≤ 13)
    (hlwfR : LayerRangeWF r layerR 0 countR)
    (hlwfNext : LayerRangeWF (r + 1) nextLayer 0 countNext)
    (hnextSupp : checkTrieSupportLt nextLayer 0 1 countNext = true)
    (hdag : DAGRangeVerified r maxKNext maxDegNext layerR nextLayer 0 countR)
    (hidx : idx < countR)
    (hget : layerR.get? idx = some parent)
    (φ : Fin n ≃ Fin n)
    (hφ : ∀ x y : Fin n, G.Adj x y ↔ (packedToSimpleGraph n parent).Adj (φ x) (φ y))
    (hactG : gK parent = activeCard G)
    (hr12 : r = 12 → gK parent ≤ 9)
    {x₀ y₀ : Fin n} (hadjG : G.Adj x₀ y₀)
    (hactNext : activeCard (G.deleteEdges {s(x₀, y₀)}) ≤ maxKNext)
    (hdegNext : ∀ u : Fin n, codeg (G.deleteEdges {s(x₀, y₀)}) u ≤ maxDegNext) :
    ∃ idx' < countNext, ∃ target,
      nextLayer.get? idx' = some target ∧
      gK target = activeCard (G.deleteEdges {s(x₀, y₀)}) ∧
      ∃ ψ : Fin n ≃ Fin n,
        ∀ x y : Fin n,
          (G.deleteEdges {s(x₀, y₀)}).Adj x y ↔
            (packedToSimpleGraph n target).Adj (ψ x) (ψ y) := by
  obtain ⟨gp1, hget1, hwfP⟩ := hlwfR idx (Nat.zero_le _) (by omega)
  rw [hget] at hget1; injection hget1 with hgp1; subst hgp1
  obtain ⟨gp2, hget2, ⟨_, cs, cs', hcand⟩⟩ := hdag idx (Nat.zero_le _) (by omega)
  rw [hget] at hget2; injection hget2 with hgp2; subst hgp2
  set k := gK parent
  set H := packedToSimpleGraph n parent
  have hkn : k ≤ n := by
    rw [hactG]; unfold activeCard
    exact (Finset.card_le_univ _).trans (by simp)
  have hactH : k = activeCard H := hactG.trans (activeCard_eq_of_perm_iso φ hφ)
  -- Unfold verifyAllCandidatesOfParent and rule out the r = 12 && 9 < k skip!
  unfold verifyAllCandidatesOfParent at hcand
  rw [forceNat_eq] at hcand
  have hskip_false : (Nat.beq r 12 && natBlt 9 k) = false := by
    by_cases hr : r = 12
    · have hk9 := hr12 hr
      cases hb : natBlt 9 k
      · simp
      · have := natBlt_eq_true_iff.mp hb; omega
    · rw [natBeq_eq_false_iff.mpr hr, Bool.false_and]
  change (match Nat.beq r 12 && natBlt 9 k with | true => _ | false => _) = some cs' at hcand
  rw [hskip_false] at hcand
  dsimp only at hcand
  cases hU : loopInternalU maxKNext maxDegNext nextLayer parent k k 0 cs with
  | none => rw [hU] at hcand; cases hcand
  | some cs1 =>
    rw [hU] at hcand
    dsimp only at hcand
    rw [forceNat_eq] at hcand
    -- Reduce to finding τ : H ≃ H mapping {φ x₀, φ y₀} to {uf, vf} with (newK, eu, ev) verified!
    let x' := φ x₀
    let y' := φ y₀
    have hadjH : H.Adj x' y' := (hφ x₀ y₀).mp hadjG
    have hx'y' : x' ≠ y' := H.ne_of_adj hadjH
    suffices hcanon : ∃ (newK eu ev : ℕ) (hnewK_n : newK ≤ n)
        (_hk_le : k ≤ newK) (heuv : eu < ev) (hevK : ev < newK),
        (∀ a : ℕ, (a < k ∨ a = eu ∨ a = ev) ↔ a < newK) ∧
        (∃ τ : Fin n ≃ Fin n,
          (∀ z : Fin n, z.1 < k → τ z = z) ∧
          s(τ x', τ y') = s((⟨eu, lt_trans heuv (lt_of_lt_of_le hevK hnewK_n)⟩ : Fin n),
            ⟨ev, lt_of_lt_of_le hevK hnewK_n⟩)) ∧
        (∃ c1 c2 : List ℕ,
          verifyOneCandidateStep maxKNext maxDegNext nextLayer parent newK eu ev c1 = some c2) by
      obtain ⟨newK, eu, ev, hnewK_n, hk_le, heuv, hevK, hiff_lt, ⟨τ, hfix, hsym_map⟩,
        ⟨c1, c2, hstep⟩⟩ := hcanon
      set uf : Fin n := ⟨eu, lt_trans heuv (lt_of_lt_of_le hevK hnewK_n)⟩
      set vf : Fin n := ⟨ev, lt_of_lt_of_le hevK hnewK_n⟩
      have hadj_uv : H.Adj uf vf := by
        have hτH : H.Adj (τ x') (τ y') := (perm_fixing_lt_iso hn13 hkn hwfP τ hfix x' y').mp hadjH
        rw [Sym2.eq_iff] at hsym_map
        rcases hsym_map with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [← h1, ← h2]
        · rw [h1, h2] at hτH; exact hτH.symm
      -- φ.trans τ is an isomorphism from G.deleteEdges {s(x₀, y₀)} to H.deleteEdges {s(uf, vf)}
      let φ₁ := φ.trans τ
      have hφ₁ : ∀ x y : Fin n,
          (G.deleteEdges {s(x₀, y₀)}).Adj x y ↔ (H.deleteEdges {s(uf, vf)}).Adj (φ₁ x) (φ₁ y) := by
        intro x y
        simp only [φ₁, Equiv.trans_apply, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        have hadj_iff : G.Adj x y ↔ H.Adj (τ (φ x)) (τ (φ y)) :=
          (hφ x y).trans (perm_fixing_lt_iso hn13 hkn hwfP τ hfix (φ x) (φ y))
        have hsym_iff : s(x, y) = s(x₀, y₀) ↔ s(τ (φ x), τ (φ y)) = s(uf, vf) := by
          rw [← hsym_map]
          change s(x, y) = s(x₀, y₀) ↔ Sym2.map φ₁ s(x, y) = Sym2.map φ₁ s(x₀, y₀)
          exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Sym2.map.injective φ₁.injective h⟩
        rw [hadj_iff, hsym_iff]
      -- Compute activeCard (H.deleteEdges {s(uf, vf)}) = newK
      have hactH' : activeCard (H.deleteEdges {s(uf, vf)}) = newK := by
        unfold activeCard
        have hEqSet : (Finset.univ : Finset (Fin n)).filter
            (fun z ↦ 0 < codeg (H.deleteEdges {s(uf, vf)}) z) =
            (Finset.univ : Finset (Fin n)).filter (fun z ↦ z.1 < newK) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            codeg_deleteEdges_pair H hadj_uv z]
          have hpos_iff : 0 < codeg H z ↔ z.1 < k :=
            packedToSimpleGraph_codeg_pos_iff hn13 hkn hwfP hactH z
          have hzu : z = uf ↔ z.1 = eu := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
          have hzv : z = vf ↔ z.1 = ev := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
          rw [← hiff_lt z.1, ← hpos_iff, ← hzu, ← hzv]
          constructor
          · intro hpos
            by_cases h1 : z = uf
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : z = vf
              · exact Or.inr (Or.inr h2)
              · simp only [h1, h2, ↓reduceIte, Nat.add_zero] at hpos
                exact Or.inl hpos
          · rintro (hc | h1 | h2)
            · omega
            · simp [h1]
            · simp [h2]
        rw [hEqSet, card_filter_val_lt hnewK_n]
      have hactG' : activeCard (G.deleteEdges {s(x₀, y₀)}) = newK :=
        (activeCard_eq_of_perm_iso φ₁ hφ₁).trans hactH'
      have hnewK_max : newK ≤ maxKNext := hactG' ▸ hactNext
      have hdegH' : ∀ z : Fin n, codeg (H.deleteEdges {s(uf, vf)}) z ≤ maxDegNext := by
        intro z
        have := codeg_eq_of_perm_iso φ₁ hφ₁ (φ₁.symm z)
        rw [φ₁.apply_symm_apply] at this
        rw [← this]
        exact hdegNext (φ₁.symm z)
      obtain ⟨tIdx, htIdx, target, hgetT, hgkT, ψ, hψ⟩ :=
        verifyOneCandidateStep_sound hn13 hnewK_n hk_le hwfP hlwfNext hnextSupp
          heuv hevK hnewK_max hdegH' hstep
      refine ⟨tIdx, htIdx, target, hgetT, hgkT.trans hactG'.symm, φ₁.trans ψ, fun x y ↦ ?_⟩
      exact (hφ₁ x y).trans (hψ (φ₁ x) (φ₁ y))
    -- Case split on whether x'.1 < k and y'.1 < k!
    by_cases hx : x'.1 < k
    · by_cases hy : y'.1 < k
      · -- Case 1: Both active (x'.1 < k, y'.1 < k) -> newK = k
        let eu := min x'.1 y'.1
        let ev := max x'.1 y'.1
        have heuv : eu < ev := by
          have := Fin.val_ne_of_ne hx'y'
          dsimp [eu, ev]; omega
        have hevK : ev < k := max_lt hx hy
        have hnot_miss : gIsMissingOrd parent eu ev = false := by
          rw [gIsMissingOrd_eq_gIsMissing heuv]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hx'y') with hlt | hgt
          · have h1 : eu = x'.1 := min_eq_left hlt.le
            have h2 : ev = y'.1 := max_eq_right hlt.le
            rw [h1, h2]; exact hadjH.2
          · have h1 : eu = y'.1 := min_eq_right hgt.le
            have h2 : ev = x'.1 := max_eq_left hgt.le
            rw [h1, h2]; exact hadjH.symm.2
        obtain ⟨c1, c2, hstep⟩ :=
          loopInternalU_extract (Nat.zero_add k) (Nat.zero_le eu) heuv hevK hnot_miss hU
        refine ⟨k, eu, ev, hkn, le_rfl, heuv, hevK, fun a ↦ by omega,
          ⟨Equiv.refl _, fun _ _ ↦ rfl, ?_⟩, ⟨c1, c2, hstep⟩⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hx'y') with hlt | hgt
        · have h1 : (⟨eu, by omega⟩ : Fin n) = x' := Fin.ext (min_eq_left hlt.le)
          have h2 : (⟨ev, by omega⟩ : Fin n) = y' := Fin.ext (max_eq_right hlt.le)
          simp [h1, h2]
        · have h1 : (⟨eu, by omega⟩ : Fin n) = y' := Fin.ext (min_eq_right hgt.le)
          have h2 : (⟨ev, by omega⟩ : Fin n) = x' := Fin.ext (max_eq_left hgt.le)
          simp [h1, h2, Sym2.eq_swap]
      · -- Case 2a: x'.1 < k, k ≤ y'.1 < n -> newK = k + 1, eu = x'.1, ev = k
        have hgy : k ≤ y'.1 := by omega
        have hk1_n : k + 1 ≤ n := by have := y'.2; omega
        have hble13 : Nat.ble (k + 1) 13 = true := natBle_eq_true_iff.mpr (by omega)
        rw [hble13] at hcand
        dsimp only at hcand
        cases h1 : loopOneIsoCandidates maxKNext maxDegNext nextLayer parent k (k + 1) k 0 cs1 with
        | none => rw [h1] at hcand; cases hcand
        | some cs2 =>
          obtain ⟨c1, c2, hstep⟩ :=
            loopOneIsoCandidates_extract (Nat.zero_le x'.1) (by omega) h1
          let kf : Fin n := ⟨k, by omega⟩
          let τ : Fin n ≃ Fin n := Equiv.swap y' kf
          have hfix : ∀ z : Fin n, z.1 < k → τ z = z := by
            intro z hz
            exact Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by omega))
              (Fin.ne_of_val_ne (by dsimp [kf]; omega))
          refine ⟨k + 1, x'.1, k, hk1_n, by omega, hx, by omega, fun a ↦ by omega,
            ⟨τ, hfix, ?_⟩, ⟨c1, c2, hstep⟩⟩
          rw [hfix x' hx, Equiv.swap_apply_left]
    · by_cases hy : y'.1 < k
      · -- Case 2b: k ≤ x'.1 < n, y'.1 < k -> newK = k + 1, eu = y'.1, ev = k
        have hgx : k ≤ x'.1 := by omega
        have hk1_n : k + 1 ≤ n := by have := x'.2; omega
        have hble13 : Nat.ble (k + 1) 13 = true := natBle_eq_true_iff.mpr (by omega)
        rw [hble13] at hcand
        dsimp only at hcand
        cases h1 : loopOneIsoCandidates maxKNext maxDegNext nextLayer parent k (k + 1) k 0 cs1 with
        | none => rw [h1] at hcand; cases hcand
        | some cs2 =>
          obtain ⟨c1, c2, hstep⟩ :=
            loopOneIsoCandidates_extract (Nat.zero_le y'.1) (by omega) h1
          let kf : Fin n := ⟨k, by omega⟩
          let τ : Fin n ≃ Fin n := Equiv.swap x' kf
          have hfix : ∀ z : Fin n, z.1 < k → τ z = z := by
            intro z hz
            exact Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by omega))
              (Fin.ne_of_val_ne (by dsimp [kf]; omega))
          refine ⟨k + 1, y'.1, k, hk1_n, by omega, hy, by omega, fun a ↦ by omega,
            ⟨τ, hfix, ?_⟩, ⟨c1, c2, hstep⟩⟩
          rw [hfix y' hy, Equiv.swap_apply_left, Sym2.eq_swap]
      · -- Case 3: Both inactive (k ≤ x'.1 < n, k ≤ y'.1 < n, x' ≠ y') -> newK = k + 2, (k, k+1)
        have hgx : k ≤ x'.1 := by omega
        have hgy : k ≤ y'.1 := by omega
        have hk2_n : k + 2 ≤ n := by
          have hsub : ({x', y'} : Finset (Fin n)) ⊆
              (Finset.univ : Finset (Fin n)) \
                (Finset.univ : Finset (Fin n)).filter (fun z ↦ z.1 < k) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
            rcases hz with rfl | rfl <;> omega
          have hcard := (Finset.card_pair hx'y').symm.trans_le (Finset.card_le_card hsub)
          have hsub_filter : (Finset.univ : Finset (Fin n)).filter (fun z ↦ z.1 < k) ⊆
              Finset.univ := Finset.subset_univ _
          have hadd := Finset.card_sdiff_add_card_eq_card hsub_filter
          rw [Finset.card_univ, Fintype.card_fin, card_filter_val_lt hkn] at hadd
          omega
        have hble1 : Nat.ble (k + 1) 13 = true := natBle_eq_true_iff.mpr (by omega)
        have hble2 : Nat.ble (k + 2) 13 = true := natBle_eq_true_iff.mpr (by omega)
        rw [hble1] at hcand
        dsimp only at hcand
        cases h1 : loopOneIsoCandidates maxKNext maxDegNext nextLayer parent k (k + 1) k 0 cs1 with
        | none => rw [h1] at hcand; cases hcand
        | some cs2 =>
          rw [h1] at hcand
          dsimp only at hcand
          rw [forceNat_eq, hble2] at hcand
          dsimp only at hcand
          let kf : Fin n := ⟨k, by omega⟩
          let k1f : Fin n := ⟨k + 1, by omega⟩
          let τ₁ : Fin n ≃ Fin n := Equiv.swap x' kf
          have hfix₁ : ∀ z : Fin n, z.1 < k → τ₁ z = z := by
            intro z hz
            exact Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by omega))
              (Fin.ne_of_val_ne (by dsimp [kf]; omega))
          have hy1_ge : k + 1 ≤ (τ₁ y').1 := by
            have hne_kf : τ₁ y' ≠ kf := by
              rw [← Equiv.swap_apply_left x' kf]
              exact τ₁.injective.ne hx'y'.symm
            have hne_val : (τ₁ y').1 ≠ k := Fin.val_ne_of_ne hne_kf
            have hnot_lt : ¬ ((τ₁ y').1 < k) := by
              intro hlt
              have := τ₁.injective (hfix₁ (τ₁ y') hlt)
              rw [this] at hlt; omega
            omega
          let τ₂ : Fin n ≃ Fin n := Equiv.swap (τ₁ y') k1f
          have hfix₂ : ∀ z : Fin n, z.1 ≤ k → τ₂ z = z := by
            intro z hz
            exact Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (by omega))
              (Fin.ne_of_val_ne (by dsimp [k1f]; omega))
          let τ := τ₁.trans τ₂
          have hfix : ∀ z : Fin n, z.1 < k → τ z = z := by
            intro z hz
            simp only [τ, Equiv.trans_apply, hfix₁ z hz]
            exact hfix₂ z hz.le
          refine ⟨k + 2, k, k + 1, hk2_n, by omega, by omega, by omega, fun a ↦ by omega,
            ⟨τ, hfix, ?_⟩, ⟨cs2, cs', hcand⟩⟩
          have hx_map : τ x' = kf := by
            simp only [τ, Equiv.trans_apply, τ₁, Equiv.swap_apply_left]
            exact hfix₂ kf le_rfl
          have hy_map : τ y' = k1f := by
            simp only [τ, Equiv.trans_apply, τ₂, Equiv.swap_apply_left]
          rw [hx_map, hy_map]

end CandidateLoopExtraction

/-! ### 4. Missing-Edge Chain Induction (`exists_canonical_iso_of_missing_edges`) -/

section MissingEdgeInduction

/-- Add a single missing edge `s(x₀, y₀)` back to `H`. -/
def addOneEdge {n : ℕ} (H : SimpleGraph (Fin n)) (x₀ y₀ : Fin n) (hne : x₀ ≠ y₀) :
    SimpleGraph (Fin n) where
  Adj u v := H.Adj u v ∨ s(u, v) = s(x₀, y₀)
  symm := ⟨by
    intro u v h
    rcases h with hadj | heq
    · exact Or.inl hadj.symm
    · exact Or.inr (by rw [Sym2.eq_swap]; exact heq)⟩
  loopless := ⟨by
    intro u h
    rcases h with hadj | heq
    · exact H.loopless.irrefl u hadj
    · have hdiag : s(x₀, y₀).IsDiag := heq ▸ Sym2.mk_isDiag_iff.mpr rfl
      exact hne (Sym2.mk_isDiag_iff.mp hdiag)⟩

instance instDecidableRelAddOneEdge {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (x₀ y₀ : Fin n) (hne : x₀ ≠ y₀) :
    DecidableRel (addOneEdge H x₀ y₀ hne).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (H.Adj u v ∨ s(u, v) = s(x₀, y₀)))

lemma addOneEdge_deleteEdges_eq {n : ℕ} (H : SimpleGraph (Fin n))
    {x₀ y₀ : Fin n} (hne : x₀ ≠ y₀) (hnadj : ¬ H.Adj x₀ y₀) :
    (addOneEdge H x₀ y₀ hne).deleteEdges {s(x₀, y₀)} = H := by
  ext u v
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, addOneEdge]
  constructor
  · rintro ⟨hadj | heq, hnot⟩
    · exact hadj
    · exact (hnot heq).elim
  · intro hadj
    refine ⟨Or.inl hadj, ?_⟩
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnadj hadj
    · exact hnadj hadj.symm

lemma addOneEdge_adj_self {n : ℕ} (H : SimpleGraph (Fin n))
    {x₀ y₀ : Fin n} (hne : x₀ ≠ y₀) :
    (addOneEdge H x₀ y₀ hne).Adj x₀ y₀ :=
  Or.inr rfl

lemma graph_metrics_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [i₁ : DecidableRel G₁.Adj] [i₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    numMissingEdges G₁ = numMissingEdges G₂ ∧
    activeCard G₁ = activeCard G₂ ∧
    (∀ u : Fin n, codeg G₁ u = codeg G₂ u) := by
  subst h
  cases Subsingleton.elim i₁ i₂
  exact ⟨rfl, rfl, fun _ ↦ rfl⟩

lemma numMissingEdges_addOneEdge {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {x₀ y₀ : Fin n} (hne : x₀ ≠ y₀) (hnadj : ¬ H.Adj x₀ y₀) :
    numMissingEdges (addOneEdge H x₀ y₀ hne) + 1 = numMissingEdges H := by
  have hadj := addOneEdge_adj_self H hne
  have hmem : s(x₀, y₀) ∈ (addOneEdge H x₀ y₀ hne).edgeFinset := mem_edgeFinset.mpr hadj
  have h := numMissingEdges_deleteEdges_singleton (addOneEdge H x₀ y₀ hne) hmem
  rw [(graph_metrics_eq_of_eq (addOneEdge_deleteEdges_eq H hne hnadj)).1] at h
  exact h.symm

lemma codeg_addOneEdge_le {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {x₀ y₀ : Fin n} (hne : x₀ ≠ y₀) (u : Fin n) :
    codeg (addOneEdge H x₀ y₀ hne) u ≤ codeg H u := by
  unfold codeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [mem_neighborFinset, compl_adj] at hv ⊢
  exact ⟨hv.1, fun hadj ↦ hv.2 (Or.inl hadj)⟩

lemma activeCard_addOneEdge_le {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {x₀ y₀ : Fin n} (hne : x₀ ≠ y₀) :
    activeCard (addOneEdge H x₀ y₀ hne) ≤ activeCard H := by
  unfold activeCard
  refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact lt_of_lt_of_le hu (codeg_addOneEdge_le H hne u)

/-- Bundled certificate table specification for all 14 canonical layers `0 .. 13`. -/
structure DAGLayerBundle where
  layers : ℕ → NatTrie
  counts : ℕ → ℕ
  maxK   : ℕ → ℕ
  maxD   : ℕ → ℕ
  h0_pos : 0 < counts 0
  h0_get : (layers 0).get? 0 = some 0
  hwf    : ∀ r ≤ 13, LayerRangeWF r (layers r) 0 (counts r)
  hsupp  : ∀ r ≤ 13, checkTrieSupportLt (layers r) 0 1 (counts r) = true
  hdag   : ∀ r < 13, DAGRangeVerified r (maxK r) (maxD r) (layers r) (layers (r + 1)) 0 (counts r)

/-- **Master Missing-Edge Canonicalization Theorem**:
For any `G : SimpleGraph (Fin n)` ($n \le 13$) with `numMissingEdges G = m` ($m \le 13$),
`activeCard G ≤ bK`, and `∀ u, codeg G u ≤ bD` satisfying `bK ≤ maxK r` and `bD ≤ maxD r`
for all $r < m$ (and `bK ≤ 9` if $m = 13$), `G` is explicitly permutation-isomorphic to a
canonical graph `gPack` in `B.layers m` with `gK gPack = activeCard G`. -/
theorem exists_canonical_iso_of_missing_edges
    (B : DAGLayerBundle)
    {n m bK bD : ℕ} (hn13 : n ≤ 13) (hm13 : m ≤ 13)
    (hbK : ∀ r < m, bK ≤ B.maxK r)
    (hbD : ∀ r < m, bD ≤ B.maxD r)
    (hb12 : 12 < m → bK ≤ 9) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      numMissingEdges G = m →
      activeCard G ≤ bK →
      (∀ u : Fin n, codeg G u ≤ bD) →
      ∃ idx < B.counts m, ∃ gPack,
        (B.layers m).get? idx = some gPack ∧
        gK gPack = activeCard G ∧
        ∃ φ : Fin n ≃ Fin n,
          ∀ x y : Fin n, G.Adj x y ↔ (packedToSimpleGraph n gPack).Adj (φ x) (φ y) := by
  induction m with
  | zero =>
    intro G _ hmiss0 _ _
    have hG_top : ∀ x y : Fin n, G.Adj x y ↔ (packedToSimpleGraph n 0).Adj x y := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp
      · have h0_adj : (packedToSimpleGraph n 0).Adj x y := by
          refine ⟨hxy, ?_⟩
          unfold gIsMissing
          rw [Nat.zero_shiftRight]
          rfl
        refine ⟨fun _ ↦ h0_adj, fun _ ↦ ?_⟩
        by_contra hnadj
        have hmem : s(x, y) ∈ Gᶜ.edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet, compl_adj]
          exact ⟨hxy, hnadj⟩
        have hpos : 0 < numMissingEdges G := Finset.card_pos.mpr ⟨s(x, y), hmem⟩
        omega
    have hact0 : activeCard G = 0 := by
      unfold activeCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _
      have h0 : codeg G u = 0 := by
        have hsum := sum_codeg_eq_two_mul_numMissingEdges G
        rw [hmiss0, Nat.mul_zero, Finset.sum_eq_zero_iff] at hsum
        exact hsum u (Finset.mem_univ u)
      omega
    exact ⟨0, B.h0_pos, 0, B.h0_get, hact0.symm, Equiv.refl _, hG_top⟩
  | succ r ih =>
    intro G _ hmiss hactG hdegG
    have hpos_miss : 0 < Gᶜ.edgeFinset.card := by
      change 0 < numMissingEdges G; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos_miss
    induction e using Sym2.ind with
    | _ x₀ y₀ =>
      rw [mem_edgeFinset, mem_edgeSet, compl_adj] at he
      rcases he with ⟨hne, hnadj⟩
      let G₀ := addOneEdge G x₀ y₀ hne
      have hmiss₀ : numMissingEdges G₀ = r := by
        have h1 := numMissingEdges_addOneEdge G hne hnadj
        change numMissingEdges G₀ + 1 = numMissingEdges G at h1
        omega
      have hact₀ : activeCard G₀ ≤ bK := (activeCard_addOneEdge_le G hne).trans hactG
      have hdeg₀ : ∀ u : Fin n, codeg G₀ u ≤ bD :=
        fun u ↦ (codeg_addOneEdge_le G hne u).trans (hdegG u)
      obtain ⟨idx₀, hidx₀, parent, hget₀, hgk₀, φ₀, hφ₀⟩ :=
        ih (by omega)
          (fun j hj ↦ hbK j (by omega))
          (fun j hj ↦ hbD j (by omega))
          (fun h ↦ by omega)
          G₀ hmiss₀ hact₀ hdeg₀
      have hdel : G₀.deleteEdges {s(x₀, y₀)} = G := addOneEdge_deleteEdges_eq G hne hnadj
      obtain ⟨_, hact_del, hdeg_del⟩ := graph_metrics_eq_of_eq hdel
      have hadj₀ : G₀.Adj x₀ y₀ := addOneEdge_adj_self G hne
      have hr12 : r = 12 → gK parent ≤ 9 := by
        intro hr
        rw [hgk₀]
        exact hact₀.trans (hb12 (by omega))
      obtain ⟨idx₁, hidx₁, target, hget₁, hgk₁, ψ, hψ⟩ :=
        dagStep_sound hn13
          (B.hwf r (by omega))
          (B.hwf (r + 1) hm13)
          (B.hsupp (r + 1) hm13)
          (B.hdag r (by omega))
          hidx₀ hget₀ φ₀ hφ₀ hgk₀ hr12 hadj₀
          (by rw [hact_del]; exact hactG.trans (hbK r (Nat.lt_succ_self r)))
          (fun u ↦ by rw [hdeg_del u]; exact (hdegG u).trans (hbD r (Nat.lt_succ_self r)))
      rw [hact_del] at hgk₁
      have hψ' : ∀ x y : Fin n, G.Adj x y ↔ (packedToSimpleGraph n target).Adj (ψ x) (ψ y) := by
        intro x y; rw [← hdel]; exact hψ x y
      exact ⟨idx₁, hidx₁, target, hget₁, hgk₁, ψ, hψ'⟩

end MissingEdgeInduction

end Erdos76
