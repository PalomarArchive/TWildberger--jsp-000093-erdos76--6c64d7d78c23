module

public import Erdos76.Lemma2SoundnessTree
public import Erdos76.Certs.Lemma2.All

/-!
# Master Soundness Assembly for Computer Lemma 2 (`lem_computer_proved`)

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Chains the pure-kernel verified certificate shards from `Erdos76.Certs.Lemma2.All` (`lvl_0_verified`
through `lvl_17_verified` plus `l18_cover_verified` on all `658` templates of $L_{18}$) with
`level_step_sound` (`Erdos76/Lemma2SoundnessTree.lean`) and the analytical $18 \to 19 \to 20 \to 21
\to 22$ induction `chain_lift_18_to_22` (`Erdos76/AlmostBipSmallN.lean`) to prove `lem_computer`
(`arXiv:2008.05311` Lemma 2.10) with `0` `sorry`s and `0` `native_decide`.
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker Erdos76.Lemma2Checker
open Erdos76.Certs.Lemma2
open scoped NNReal BigOperators

namespace Erdos76

section Lemma2MasterSoundness

set_option maxRecDepth 200000

private noncomputable def checkLayer0Entry0 : Bool :=
  Nat.beq (match trieGet layer0 0 with | some v => v + 1 | none => 0) 1

kernel_bool_true layer0_get0_true : checkLayer0Entry0

kernel_bool_true supp2_l0  : checkTrieSupportLt layer0  0 1 1
kernel_bool_true supp2_l1  : checkTrieSupportLt layer1  0 1 1
kernel_bool_true supp2_l2  : checkTrieSupportLt layer2  0 1 1
kernel_bool_true supp2_l3  : checkTrieSupportLt layer3  0 1 1
kernel_bool_true supp2_l4  : checkTrieSupportLt layer4  0 1 5
kernel_bool_true supp2_l5  : checkTrieSupportLt layer5  0 1 6
kernel_bool_true supp2_l6  : checkTrieSupportLt layer6  0 1 30
kernel_bool_true supp2_l7  : checkTrieSupportLt layer7  0 1 97
kernel_bool_true supp2_l8  : checkTrieSupportLt layer8  0 1 232
kernel_bool_true supp2_l9  : checkTrieSupportLt layer9  0 1 3416
kernel_bool_true supp2_l10 : checkTrieSupportLt layer10 0 1 1329
kernel_bool_true supp2_l11 : checkTrieSupportLt layer11 0 1 984
kernel_bool_true supp2_l12 : checkTrieSupportLt layer12 0 1 2886
kernel_bool_true supp2_l13 : checkTrieSupportLt layer13 0 1 4270
kernel_bool_true supp2_l14 : checkTrieSupportLt layer14 0 1 3104
kernel_bool_true supp2_l15 : checkTrieSupportLt layer15 0 1 119
kernel_bool_true supp2_l16 : checkTrieSupportLt layer16 0 1 617
kernel_bool_true supp2_l17 : checkTrieSupportLt layer17 0 1 963
kernel_bool_true supp2_l18 : checkTrieSupportLt layer18 0 1 658

private lemma layer0_trieGet_zero : trieGet layer0 0 = some 0 := by
  have h := layer0_get0_true
  unfold checkLayer0Entry0 at h
  cases hg : trieGet layer0 0 with
  | none => rw [hg] at h; cases h
  | some v =>
      rw [hg] at h
      have hv1 : v + 1 = 1 := Nat.eq_of_beq_eq_true h
      have hv0 : v = 0 := by omega
      subst hv0; rfl

/-- Subtemplate embedding of `G : SimpleGraph (Fin N)` (or `Gᶜ`) into `trie`. -/
def LayerEmbeds (N : ℕ) (trie : NatTrie) (G : SimpleGraph (Fin N)) : Prop :=
  ∃ tIdx target,
    trieGet trie tIdx = some target ∧
    ∃ G' : SimpleGraph (Fin N),
      RespectsMasks (gRMask18 target) (gBMask18 target) G' ∧
      ((∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ G.Adj (π x) (π y)) ∨
       (∃ π : Fin N ≃ Fin N, ∀ x y : Fin N, G'.Adj x y ↔ Gᶜ.Adj (π x) (π y)))

private lemma layerEmbeds_of_nodeOutcome_ne17 {N : ℕ} {nextTrie : NatTrie}
    {G : SimpleGraph (Fin N)} (hne : N ≠ 17) (h : NodeOutcome N nextTrie G) :
    LayerEmbeds N nextTrie G :=
  h.elim (fun ⟨h17, _⟩ ↦ (hne h17).elim) id

private lemma step_embed_ne17 {n parCount endSh : ℕ} {parTrie sharedTrie nextTrie : NatTrie}
    {Hn : SimpleGraph (Fin n)} {G : SimpleGraph (Fin (n + 1))} {u : Fin (n + 1)}
    (hn17 : n ≤ 17) (hne17 : n + 1 ≠ 17)
    (hseq : ParentSeqVerified n parTrie sharedTrie nextTrie 0 parCount 0 endSh)
    (hsupp : checkTrieSupportLt parTrie 0 1 parCount = true)
    (hdel_eq : Hn = deleteVertex G u)
    (hfpack : fpack G ≤ (n : ℝ) * ((n : ℝ) + 1) / 4)
    (hemb : LayerEmbeds n parTrie Hn) :
    LayerEmbeds (n + 1) nextTrie G := by
  subst hdel_eq
  exact layerEmbeds_of_nodeOutcome_ne17 hne17
    (level_step_sound hn17 hseq hsupp hfpack hemb)

private lemma nuStar_eq_zero_of_lt_three {j : ℕ} (hj : j < 3) (H : SimpleGraph (Fin j)) :
    nuStar H = 0 := by
  refine le_antisymm ?_ (nuStar_nonneg H)
  refine csSup_le (fractionalPackingWeights_nonempty H) ?_
  rintro x ⟨w, hw, rfl⟩
  have hw0 : ∀ T : Finset (Fin j), w T = 0 := by
    intro T
    by_contra hne
    have hcard3 : T.card = 3 := (hw.1 T hne).card_eq
    have hle : T.card ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_le_univ T
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  unfold fractionalWeight
  simp [hw0]

private lemma fpack_eq_zero_of_lt_three {j : ℕ} (hj : j < 3) (G : SimpleGraph (Fin j)) :
    fpack G = 0 := by
  unfold fpack
  rw [nuStar_eq_zero_of_lt_three hj G, nuStar_eq_zero_of_lt_three hj Gᶜ]
  norm_num

/-- **Lemma 2.10 of Gruslys–Letzter (`lem:computer`, `arXiv:2008.05311` Section 3)**:
Proved unconditionally (`0` `sorry`s, `0` `native_decide`) by chaining `lvl_0_verified` through
`lvl_17_verified`, `l18_cover_verified`, and `chain_lift_18_to_22`. -/
theorem lem_computer_proved :
    ∀ (seq : (j : ℕ) → SimpleGraph (Fin j)),
      (∀ j : ℕ, 2 ≤ j → j < 22 → ∃ u : Fin (j + 1), seq j = deleteVertex (seq (j + 1)) u) →
      (∀ j : ℕ, 2 ≤ j → j ≤ 22 → fpack (seq j) ≤ (j : ℝ) * ((j : ℝ) - 1) / 4) →
        IsInPentagonFamily17 (seq 17) ∨
        (@IsCloseToBipartite (Fin 22) _ _ (seq 22) (Classical.decRel _) 2) ∨
        (@IsCloseToBipartite (Fin 22) _ _ (seq 22)ᶜ (Classical.decRel _) 2) := by
  intro seq hstep hpack
  have hp : ∀ n : ℕ, 1 ≤ n → n ≤ 17 →
      fpack (seq (n + 1)) ≤ (n : ℝ) * ((n : ℝ) + 1) / 4 := by
    intro n hn1 hn17
    have h := hpack (n + 1) (by omega) (by omega)
    push_cast at h
    linarith
  let seq1 : SimpleGraph (Fin 1) := deleteVertex (seq 2) 0
  let seq0 : SimpleGraph (Fin 0) := deleteVertex seq1 0
  have hemb0 : LayerEmbeds 0 layer0 seq0 :=
    ⟨0, 0, layer0_trieGet_zero, seq0, ⟨fun u ↦ u.elim0, fun u ↦ u.elim0⟩,
      Or.inl ⟨Equiv.refl (Fin 0), fun x ↦ x.elim0⟩⟩
  have hfp1 : fpack seq1 ≤ ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) / 4 := by
    rw [fpack_eq_zero_of_lt_three (by decide) seq1]; push_cast; norm_num
  have hemb1 : LayerEmbeds 1 layer1 seq1 :=
    step_embed_ne17 (by decide) (by decide) lvl_0_verified supp2_l0 rfl hfp1 hemb0
  have hemb2 : LayerEmbeds 2 layer2 (seq 2) :=
    step_embed_ne17 (by decide) (by decide) lvl_1_verified supp2_l1 rfl
      (hp 1 le_rfl (by decide)) hemb1
  obtain ⟨u2, hu2⟩ := hstep 2 le_rfl (by decide)
  have hemb3 : LayerEmbeds 3 layer3 (seq 3) :=
    step_embed_ne17 (by decide) (by decide) lvl_2_verified supp2_l2 hu2
      (hp 2 (by decide) (by decide)) hemb2
  obtain ⟨u3, hu3⟩ := hstep 3 (by decide) (by decide)
  have hemb4 : LayerEmbeds 4 layer4 (seq 4) :=
    step_embed_ne17 (by decide) (by decide) lvl_3_verified supp2_l3 hu3
      (hp 3 (by decide) (by decide)) hemb3
  obtain ⟨u4, hu4⟩ := hstep 4 (by decide) (by decide)
  have hemb5 : LayerEmbeds 5 layer5 (seq 5) :=
    step_embed_ne17 (by decide) (by decide) lvl_4_verified supp2_l4 hu4
      (hp 4 (by decide) (by decide)) hemb4
  obtain ⟨u5, hu5⟩ := hstep 5 (by decide) (by decide)
  have hemb6 : LayerEmbeds 6 layer6 (seq 6) :=
    step_embed_ne17 (by decide) (by decide) lvl_5_verified supp2_l5 hu5
      (hp 5 (by decide) (by decide)) hemb5
  obtain ⟨u6, hu6⟩ := hstep 6 (by decide) (by decide)
  have hemb7 : LayerEmbeds 7 layer7 (seq 7) :=
    step_embed_ne17 (by decide) (by decide) lvl_6_verified supp2_l6 hu6
      (hp 6 (by decide) (by decide)) hemb6
  obtain ⟨u7, hu7⟩ := hstep 7 (by decide) (by decide)
  have hemb8 : LayerEmbeds 8 layer8 (seq 8) :=
    step_embed_ne17 (by decide) (by decide) lvl_7_verified supp2_l7 hu7
      (hp 7 (by decide) (by decide)) hemb7
  obtain ⟨u8, hu8⟩ := hstep 8 (by decide) (by decide)
  have hemb9 : LayerEmbeds 9 layer9 (seq 9) :=
    step_embed_ne17 (by decide) (by decide) lvl_8_verified supp2_l8 hu8
      (hp 8 (by decide) (by decide)) hemb8
  obtain ⟨u9, hu9⟩ := hstep 9 (by decide) (by decide)
  have hemb10 : LayerEmbeds 10 layer10 (seq 10) :=
    step_embed_ne17 (by decide) (by decide) lvl_9_verified supp2_l9 hu9
      (hp 9 (by decide) (by decide)) hemb9
  obtain ⟨u10, hu10⟩ := hstep 10 (by decide) (by decide)
  have hemb11 : LayerEmbeds 11 layer11 (seq 11) :=
    step_embed_ne17 (by decide) (by decide) lvl_10_verified supp2_l10 hu10
      (hp 10 (by decide) (by decide)) hemb10
  obtain ⟨u11, hu11⟩ := hstep 11 (by decide) (by decide)
  have hemb12 : LayerEmbeds 12 layer12 (seq 12) :=
    step_embed_ne17 (by decide) (by decide) lvl_11_verified supp2_l11 hu11
      (hp 11 (by decide) (by decide)) hemb11
  obtain ⟨u12, hu12⟩ := hstep 12 (by decide) (by decide)
  have hemb13 : LayerEmbeds 13 layer13 (seq 13) :=
    step_embed_ne17 (by decide) (by decide) lvl_12_verified supp2_l12 hu12
      (hp 12 (by decide) (by decide)) hemb12
  obtain ⟨u13, hu13⟩ := hstep 13 (by decide) (by decide)
  have hemb14 : LayerEmbeds 14 layer14 (seq 14) :=
    step_embed_ne17 (by decide) (by decide) lvl_13_verified supp2_l13 hu13
      (hp 13 (by decide) (by decide)) hemb13
  obtain ⟨u14, hu14⟩ := hstep 14 (by decide) (by decide)
  have hemb15 : LayerEmbeds 15 layer15 (seq 15) :=
    step_embed_ne17 (by decide) (by decide) lvl_14_verified supp2_l14 hu14
      (hp 14 (by decide) (by decide)) hemb14
  obtain ⟨u15, hu15⟩ := hstep 15 (by decide) (by decide)
  have hemb16 : LayerEmbeds 16 layer16 (seq 16) :=
    step_embed_ne17 (by decide) (by decide) lvl_15_verified supp2_l15 hu15
      (hp 15 (by decide) (by decide)) hemb15
  obtain ⟨u16, hu16⟩ := hstep 16 (by decide) (by decide)
  have hdel16 : LayerEmbeds 16 layer16 (deleteVertex (seq 17) u16) := hu16 ▸ hemb16
  have hout17 : NodeOutcome 17 layer17 (seq 17) :=
    level_step_sound (by decide) lvl_16_verified supp2_l16 (hp 16 (by decide) (by decide)) hdel16
  rcases hout17 with ⟨h17_eq, hpent17⟩ | hemb17
  · have hrfl : h17_eq = rfl := rfl
    rw [hrfl] at hpent17
    exact Or.inl hpent17
  · obtain ⟨u17, hu17⟩ := hstep 17 (by decide) (by decide)
    have hemb18 : LayerEmbeds 18 layer18 (seq 18) :=
      step_embed_ne17 le_rfl (by decide) lvl_17_verified supp2_l17 hu17
        (hp 17 (by decide) le_rfl) hemb17
    obtain ⟨tIdx, target, hget18, G', hG', hiso18⟩ := hemb18
    have htIdx_lt : tIdx < 658 :=
      checkTrieSupportLt_sound supp2_l18 ((trieGet_eq_get? layer18 tIdx).symm.trans hget18)
    have hcov18 := l18CoverRangeVerified_sound l18_cover_verified htIdx_lt hget18 hG' hiso18
    exact Or.inr (chain_lift_18_to_22 seq
      (fun j hj18 hj22 ↦ hstep j (by omega) hj22)
      (fun j hj18 hj22 ↦ hpack j (by omega) hj22)
      hcov18)

end Lemma2MasterSoundness

end Erdos76
