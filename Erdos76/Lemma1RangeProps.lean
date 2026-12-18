module

public import Erdos76.Lemma1Checker

/-!
# Range-Verification Propositions & Zero-Mathlib Aggregation Combinators for Lemma 1

Provides erase-literal range propositions (`LayerRangeWF`, `DAGRangeVerified`, `LPRangeVerified`)
and `O(1)` `.join` combinators so each certificate shard module exports a compact propositional
theorem (with zero certificate `List Nat` literals in its type!) and `All.lean` aggregates all
shards in `< 1 second`.
-/

@[expose] public section

namespace Erdos76.Lemma1Checker

open Erdos76.CertStream

theorem natBlt_eq_true_iff {x y : Nat} : natBlt x y = true ↔ x < y := by
  unfold natBlt
  cases h : Nat.ble y x
  · simp only [Bool.not_false, true_iff]
    have hnot : ¬ (y ≤ x) := by rw [← Nat.ble_eq]; simp [h]
    omega
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    have hle : y ≤ x := by rw [← Nat.ble_eq]; exact h
    omega

/-! ### 1. Static `triTrie13` Specification Checker (`n ≤ 13`, `rk < choose3Fast n`) -/

noncomputable def checkOneTriEntry (n rk : Nat) : Bool :=
  match triTrie13.get? rk with
  | none => false
  | some tPack =>
      let a := triA tPack
      let b := triB tPack
      let c := triC tPack
      let e0 := pairRankOrd a b
      let e1 := pairRankOrd a c
      let e2 := pairRankOrd b c
      let expMask := (1 <<< e0) ||| (1 <<< e1) ||| (1 <<< e2)
      let expLoad := (1 <<< (16 * e0)) + (1 <<< (16 * e1)) + (1 <<< (16 * e2))
      natBlt a b && natBlt b c && natBlt c n &&
      Nat.beq (triEdgeMask tPack) expMask &&
      Nat.beq (triLoadAdd tPack) expLoad

noncomputable def checkTriPrefix (n : Nat) : Nat → Bool
  | 0 => true
  | rk + 1 => checkOneTriEntry n rk && checkTriPrefix n rk

noncomputable def checkAllTriPrefixes : Nat → Bool
  | 0 => checkTriPrefix 0 (choose3Fast 0)
  | n + 1 => checkTriPrefix (n + 1) (choose3Fast (n + 1)) && checkAllTriPrefixes n

kernel_bool_true triTrie13_all_prefixes_true : checkAllTriPrefixes 13

theorem checkTriPrefix_sound {n bound rk : Nat}
    (hok : checkTriPrefix n bound = true) (hrk : rk < bound) :
    checkOneTriEntry n rk = true := by
  induction bound with
  | zero => omega
  | succ b ih =>
      unfold checkTriPrefix at hok
      cases h1 : checkOneTriEntry n b with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : rk = b
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem checkAllTriPrefixes_sound {m n : Nat}
    (hok : checkAllTriPrefixes m = true) (hn : n ≤ m) :
    checkTriPrefix n (choose3Fast n) = true := by
  induction m with
  | zero =>
      have : n = 0 := by omega
      subst this
      exact hok
  | succ m' ih =>
      unfold checkAllTriPrefixes at hok
      cases h1 : checkTriPrefix (m' + 1) (choose3Fast (m' + 1)) with
      | false => rw [h1] at hok; cases hok
      | true =>
          rw [h1, Bool.true_and] at hok
          by_cases heq : n = m' + 1
          · subst heq; exact h1
          · exact ih hok (by omega)

theorem triTrie13_entry_spec {n rk : Nat} (hn : n ≤ 13) (hrk : rk < choose3Fast n) :
    ∃ tPack : Nat,
      triTrie13.get? rk = some tPack ∧
      triA tPack < triB tPack ∧
      triB tPack < triC tPack ∧
      triC tPack < n ∧
      triEdgeMask tPack =
        ((1 <<< pairRankOrd (triA tPack) (triB tPack)) |||
         (1 <<< pairRankOrd (triA tPack) (triC tPack)) |||
         (1 <<< pairRankOrd (triB tPack) (triC tPack))) ∧
      triLoadAdd tPack =
        ((1 <<< (16 * pairRankOrd (triA tPack) (triB tPack))) +
         (1 <<< (16 * pairRankOrd (triA tPack) (triC tPack))) +
         (1 <<< (16 * pairRankOrd (triB tPack) (triC tPack)))) := by
  have h1 := checkTriPrefix_sound (checkAllTriPrefixes_sound triTrie13_all_prefixes_true hn) hrk
  unfold checkOneTriEntry at h1
  cases hget : triTrie13.get? rk with
  | none => rw [hget] at h1; cases h1
  | some tPack =>
      rw [hget] at h1
      dsimp only at h1
      simp only [Bool.and_eq_true] at h1
      rcases h1 with ⟨⟨⟨⟨hab, hbc⟩, hcn⟩, hem⟩, hla⟩
      exact ⟨tPack, rfl, natBlt_eq_true_iff.mp hab, natBlt_eq_true_iff.mp hbc,
        natBlt_eq_true_iff.mp hcn, Nat.eq_of_beq_eq_true hem, Nat.eq_of_beq_eq_true hla⟩

/-! ### 2. Layer Well-Formedness Range Proposition (`LayerRangeWF`) -/

def LayerRangeWF (r : Nat) (layer : NatTrie) (startIdx count : Nat) : Prop :=
  ∀ idx, startIdx ≤ idx → idx < startIdx + count →
    ∃ gPack, layer.get? idx = some gPack ∧ checkPackedGraphWF r gPack = true

theorem layerRangeWF_of_check {r : Nat} {layer : NatTrie} {count startIdx : Nat}
    (hok : checkLayerRangeWF r layer count startIdx = true) :
    LayerRangeWF r layer startIdx count := by
  induction count generalizing startIdx with
  | zero =>
      intro idx hlo hhi
      omega
  | succ rem ih =>
      dsimp only [checkLayerRangeWF] at hok
      cases hget : layer.get? startIdx with
      | none => rw [hget] at hok; cases hok
      | some gPack =>
          rw [hget] at hok
          dsimp only at hok
          cases hwf : checkPackedGraphWF r gPack with
          | false => rw [hwf] at hok; cases hok
          | true =>
              rw [hwf] at hok
              dsimp only at hok
              rw [forceNat_eq] at hok
              have htail := ih hok
              intro idx hlo hhi
              by_cases heq : idx = startIdx
              · subst heq; exact ⟨gPack, hget, hwf⟩
              · exact htail idx (by omega) (by omega)

theorem LayerRangeWF.join {r : Nat} {layer : NatTrie} {s c1 s2 c2 cTot : Nat}
    (h1 : LayerRangeWF r layer s c1) (h2 : LayerRangeWF r layer s2 c2)
    (hs : s + c1 = s2 := by rfl) (hc : c1 + c2 = cTot := by rfl) :
    LayerRangeWF r layer s cTot := by
  intro idx hlo hhi
  by_cases hlt : idx < s + c1
  · exact h1 idx hlo hlt
  · exact h2 idx (by omega) (by omega)

/-! ### 3. DAG Transition Range Proposition (`DAGRangeVerified`) -/

def ParentDAGVerified (r maxKNext maxDegNext : Nat) (nextLayer : NatTrie) (parent : Nat) : Prop :=
  gNumEdges parent = r ∧
  ∃ cs cs' : List Nat,
    verifyAllCandidatesOfParent r maxKNext maxDegNext nextLayer parent cs = some cs'

def DAGRangeVerified (r maxKNext maxDegNext : Nat) (layerR nextLayer : NatTrie)
    (startIdx count : Nat) : Prop :=
  ∀ idx, startIdx ≤ idx → idx < startIdx + count →
    ∃ parent, layerR.get? idx = some parent ∧
      ParentDAGVerified r maxKNext maxDegNext nextLayer parent

theorem dagRangeVerified_of_go {r maxKNext maxDegNext : Nat} {layerR nextLayer : NatTrie}
    {count startIdx : Nat} {cs : List Nat}
    (hok : verifyDAGWordGo r maxKNext maxDegNext layerR nextLayer count startIdx cs = true) :
    DAGRangeVerified r maxKNext maxDegNext layerR nextLayer startIdx count := by
  induction count generalizing startIdx cs with
  | zero =>
      intro idx hlo hhi
      omega
  | succ rem ih =>
      dsimp only [verifyDAGWordGo] at hok
      cases hget : layerR.get? startIdx with
      | none => rw [hget] at hok; cases hok
      | some parent =>
          rw [hget] at hok
          dsimp only at hok
          cases hne : Nat.beq (gNumEdges parent) r with
          | false => rw [hne] at hok; cases hok
          | true =>
              rw [hne] at hok
              dsimp only at hok
              cases hcand : verifyAllCandidatesOfParent r maxKNext maxDegNext nextLayer parent cs with
              | none => rw [hcand] at hok; cases hok
              | some cs' =>
                  rw [hcand] at hok
                  dsimp only at hok
                  rw [forceNat_eq] at hok
                  have htail := ih hok
                  intro idx hlo hhi
                  by_cases heq : idx = startIdx
                  · subst heq
                    exact ⟨parent, hget, Nat.eq_of_beq_eq_true hne, cs, cs', hcand⟩
                  · exact htail idx (by omega) (by omega)

theorem dagRangeVerified_of_chunk {r maxKNext maxDegNext startIdx count : Nat}
    {layerR nextLayer : NatTrie} {words : List Nat}
    (hok : verifyDAGWordChunk r maxKNext maxDegNext startIdx count layerR nextLayer words = true) :
    DAGRangeVerified r maxKNext maxDegNext layerR nextLayer startIdx count :=
  dagRangeVerified_of_go hok

theorem DAGRangeVerified.join {r maxKNext maxDegNext : Nat} {layerR nextLayer : NatTrie}
    {s c1 s2 c2 cTot : Nat}
    (h1 : DAGRangeVerified r maxKNext maxDegNext layerR nextLayer s c1)
    (h2 : DAGRangeVerified r maxKNext maxDegNext layerR nextLayer s2 c2)
    (hs : s + c1 = s2 := by rfl) (hc : c1 + c2 = cTot := by rfl) :
    DAGRangeVerified r maxKNext maxDegNext layerR nextLayer s cTot := by
  intro idx hlo hhi
  by_cases hlt : idx < s + c1
  · exact h1 idx hlo hlt
  · exact h2 idx (by omega) (by omega)

/-! ### 4. LP Certificate Range Proposition (`LPRangeVerified`) -/

def GraphLPCovered (n a m kCap degCap idx gPack : Nat) : Prop :=
  kCap < gK gPack ∨
  degCap < gMaxDeg gPack ∨
  ∃ cs cs' : List Nat, verifyOneLPCertWord n a m idx gPack cs = some cs'

def LPRangeVerified (n a m kCap degCap : Nat) (layerM : NatTrie)
    (startIdx count : Nat) : Prop :=
  ∀ idx, startIdx ≤ idx → idx < startIdx + count →
    ∃ gPack, layerM.get? idx = some gPack ∧
      GraphLPCovered n a m kCap degCap idx gPack

theorem lpRangeVerified_of_go {n a m kCap degCap : Nat} {layerM : NatTrie}
    {count startIdx : Nat} {cs : List Nat}
    (hok : verifyLPWordGo n a m kCap degCap layerM count startIdx cs = true) :
    LPRangeVerified n a m kCap degCap layerM startIdx count := by
  induction count generalizing startIdx cs with
  | zero =>
      intro idx hlo hhi
      omega
  | succ rem ih =>
      dsimp only [verifyLPWordGo] at hok
      cases hget : layerM.get? startIdx with
      | none => rw [hget] at hok; cases hok
      | some gPack =>
          rw [hget] at hok
          dsimp only at hok
          rw [forceNat_eq] at hok
          cases hskip : (natBlt kCap (gK gPack) || natBlt degCap (gMaxDeg gPack)) with
          | true =>
              rw [hskip] at hok
              have htail := ih hok
              intro idx hlo hhi
              by_cases heq : idx = startIdx
              · subst heq
                refine ⟨gPack, hget, ?_⟩
                rw [Bool.or_eq_true] at hskip
                rcases hskip with hk | hd
                · exact Or.inl (natBlt_eq_true_iff.mp hk)
                · exact Or.inr (Or.inl (natBlt_eq_true_iff.mp hd))
              · exact htail idx (by omega) (by omega)
          | false =>
              rw [hskip] at hok
              dsimp only at hok
              cases hcert : verifyOneLPCertWord n a m startIdx gPack cs with
              | none => rw [hcert] at hok; cases hok
              | some cs' =>
                  rw [hcert] at hok
                  have htail := ih hok
                  intro idx hlo hhi
                  by_cases heq : idx = startIdx
                  · subst heq
                    exact ⟨gPack, hget, Or.inr (Or.inr ⟨cs, cs', hcert⟩)⟩
                  · exact htail idx (by omega) (by omega)

theorem lpRangeVerified_of_chunk {n a m kCap degCap startIdx count : Nat}
    {layerM : NatTrie} {words : List Nat}
    (hok : verifyLPWordChunk n a m kCap degCap startIdx count layerM words = true) :
    LPRangeVerified n a m kCap degCap layerM startIdx count :=
  lpRangeVerified_of_go hok

theorem LPRangeVerified.join {n a m kCap degCap : Nat} {layerM : NatTrie}
    {s c1 s2 c2 cTot : Nat}
    (h1 : LPRangeVerified n a m kCap degCap layerM s c1)
    (h2 : LPRangeVerified n a m kCap degCap layerM s2 c2)
    (hs : s + c1 = s2 := by rfl) (hc : c1 + c2 = cTot := by rfl) :
    LPRangeVerified n a m kCap degCap layerM s cTot := by
  intro idx hlo hhi
  by_cases hlt : idx < s + c1
  · exact h1 idx hlo hlt
  · exact h2 idx (by omega) (by omega)

end Erdos76.Lemma1Checker
