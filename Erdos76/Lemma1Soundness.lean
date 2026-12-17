module

public import Erdos76.Lemma1SoundnessDAG
public import Erdos76.Certs.Lemma1.All

/-!
# Soundness Assembly for Computer Lemma 1 (`lem_n_four_compressed_base` & `thm_n_four`)

Instantiates `DAGLayerBundle` and `lpRangeVerified_sound` with the pure-kernel verified certificate
theorems from `Erdos76.Certs.Lemma1.All` (`72,704` integer primal LP certificates + `1,066,419`
Shared Active Missing-Edge DAG steps, `0` `native_decide`, `0` `sorry`s), discharging:
- `lem_n_four_compressed_base : CompressedBaseSpec`,
- `thm_n_four_a_proved` (`arXiv:2008.05313` Theorem 2.1, $\forall n \ge 11, a \le 4$),
- `thm_n_four_proved` (`arXiv:2008.05313` Theorem 1.1 / `arXiv:2008.05311` Theorem 2.8, $\forall n \ge 7$),
- `cor_n_four_frac_proved` (`arXiv:2008.05313` Corollary 1.2, $\forall n \ge 7$).
-/

@[expose] public section

open Finset SimpleGraph Erdos76.CertStream Erdos76.Lemma1Checker Erdos76.Certs.Lemma1
open scoped NNReal BigOperators

namespace Erdos76

section Lemma1BundleAndMain

set_option maxRecDepth 200000

kernel_bool_true supp_r0  : checkTrieSupportLt layer0  0 1 1
kernel_bool_true supp_r1  : checkTrieSupportLt layer1  0 1 1
kernel_bool_true supp_r2  : checkTrieSupportLt layer2  0 1 2
kernel_bool_true supp_r3  : checkTrieSupportLt layer3  0 1 5
kernel_bool_true supp_r4  : checkTrieSupportLt layer4  0 1 11
kernel_bool_true supp_r5  : checkTrieSupportLt layer5  0 1 26
kernel_bool_true supp_r6  : checkTrieSupportLt layer6  0 1 68
kernel_bool_true supp_r7  : checkTrieSupportLt layer7  0 1 175
kernel_bool_true supp_r8  : checkTrieSupportLt layer8  0 1 485
kernel_bool_true supp_r9  : checkTrieSupportLt layer9  0 1 1405
kernel_bool_true supp_r10 : checkTrieSupportLt layer10 0 1 4191
kernel_bool_true supp_r11 : checkTrieSupportLt layer11 0 1 12763
kernel_bool_true supp_r12 : checkTrieSupportLt layer12 0 1 35271
kernel_bool_true supp_r13 : checkTrieSupportLt layer13 0 1 8235

/-- Canonical layer lookup `0 .. 13`. -/
noncomputable def lemma1Layer : ℕ → NatTrie
  | 0 => layer0   | 1 => layer1   | 2 => layer2   | 3 => layer3
  | 4 => layer4   | 5 => layer5   | 6 => layer6   | 7 => layer7
  | 8 => layer8   | 9 => layer9   | 10 => layer10 | 11 => layer11
  | 12 => layer12 | 13 => layer13 | _ => .empty

/-- Canonical layer cardinalities `0 .. 13`. -/
def lemma1Count : ℕ → ℕ
  | 0 => 1     | 1 => 1     | 2 => 2     | 3 => 5
  | 4 => 11    | 5 => 26    | 6 => 68    | 7 => 175
  | 8 => 485   | 9 => 1405  | 10 => 4191 | 11 => 12763
  | 12 => 35271 | 13 => 8235 | _ => 0

/-- DAG `maxKNext` schedule `r = 0 .. 12`. -/
def lemma1MaxK : ℕ → ℕ
  | 12 => 9
  | _  => 12

/-- DAG `maxDegNext` schedule `r = 0 .. 12`. -/
def lemma1MaxD : ℕ → ℕ
  | 9  => 11
  | 10 => 11
  | 11 => 5
  | 12 => 5
  | _  => 12

/-- Verified 14-layer certificate bundle for Computer Lemma 1. -/
noncomputable def lemma1Bundle : DAGLayerBundle where
  layers := lemma1Layer
  counts := lemma1Count
  maxK   := lemma1MaxK
  maxD   := lemma1MaxD
  h0_pos := by decide
  h0_get := layer0_get0
  hwf := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact layer0_wf
    · exact layer1_wf
    · exact layer2_wf
    · exact layer3_wf
    · exact layer4_wf
    · exact layer5_wf
    · exact layer6_wf
    · exact layer7_wf
    · exact layer8_wf
    · exact layer9_wf
    · exact layer10_wf
    · exact layer11_wf
    · exact layer12_wf
    · exact layer13_wf
  hsupp := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact supp_r0
    · exact supp_r1
    · exact supp_r2
    · exact supp_r3
    · exact supp_r4
    · exact supp_r5
    · exact supp_r6
    · exact supp_r7
    · exact supp_r8
    · exact supp_r9
    · exact supp_r10
    · exact supp_r11
    · exact supp_r12
    · exact supp_r13
  hdag := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dag_r0_verified
    · exact dag_r1_verified
    · exact dag_r2_verified
    · exact dag_r3_verified
    · exact dag_r4_verified
    · exact dag_r5_verified
    · exact dag_r6_verified
    · exact dag_r7_verified
    · exact dag_r8_verified
    · exact dag_r9_verified
    · exact dag_r10_verified
    · exact dag_r11_verified
    · exact dag_r12_verified

private lemma solve_single_base_spec {n a m kCap degCap countM : ℕ} {layerM : NatTrie}
    (hn13 : n ≤ 13) (hm13 : m ≤ 13)
    (hm_eq : n - 4 + a = m)
    (hk_eq : compressedKCap n a = kCap)
    (hd_eq : compressedDegCap n a = degCap)
    (hbK : ∀ r < m, min n kCap ≤ lemma1MaxK r)
    (hbD : ∀ r < m, min (n - 1) degCap ≤ lemma1MaxD r)
    (hb12 : 12 < m → min n kCap ≤ 9)
    (hL : lemma1Layer m = layerM)
    (hC : lemma1Count m = countM)
    (hlp : LPRangeVerified n a m kCap degCap layerM 0 countM)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmiss : numMissingEdges G = n - 4 + a)
    (hact : ((Finset.univ : Finset (Fin n)).filter (fun u ↦ 0 < codeg G u)).card ≤
      compressedKCap n a)
    (hdeg : ∀ u : Fin n, codeg G u ≤ compressedDegCap n a) :
    ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w := by
  rw [hm_eq] at hmiss
  rw [hk_eq] at hact
  have hdeg' : ∀ u : Fin n, codeg G u ≤ degCap := fun u ↦ hd_eq ▸ hdeg u
  have hact_n : activeCard G ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hdeg_n1 : ∀ u : Fin n, codeg G u ≤ n - 1 := by
    intro u
    have h := degree_add_codeg G u
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨idx, hidx, gPack, hget, hgk, φ, hφ⟩ :=
    exists_canonical_iso_of_missing_edges lemma1Bundle hn13 hm13 hbK hbD hb12
      G hmiss (le_min hact_n hact) (fun u ↦ le_min (hdeg_n1 u) (hdeg' u))
  have hwfM : LayerRangeWF m layerM 0 countM := by
    have hw := lemma1Bundle.hwf m hm13
    change LayerRangeWF m (lemma1Layer m) 0 (lemma1Count m) at hw
    rwa [hL, hC] at hw
  have hidxM : idx < countM := hC ▸ hidx
  have hgetM : layerM.get? idx = some gPack := hL ▸ hget
  exact lpRangeVerified_sound hn13 hwfM hlp hidxM hgetM φ hφ
    (hgk.trans_le hact_n) (hgk.trans_le hact) hdeg'

/-- **Unconditional Proof of `CompressedBaseSpec`** across all 22 Case-1/Case-2 compressed base-case
families ($7 \le n \le 13$, `0` `sorry`s, `0` `native_decide`). -/
theorem lem_n_four_compressed_base : CompressedBaseSpec := by
  intro n a hfam G _ hmiss hact hdeg
  rcases hfam with ⟨hn7, hn9, rfl⟩ | ⟨rfl, ha3⟩ | ⟨hn11, hn13, ha4⟩
  · rcases (show n = 7 ∨ n = 8 ∨ n = 9 by omega) with rfl | rfl | rfl
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n7_a0_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n8_a0_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n9_a0_verified G hmiss hact hdeg
  · rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n10_a0_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n10_a1_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n10_a2_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n10_a3_verified G hmiss hact hdeg
  · rcases (show n = 11 ∨ n = 12 ∨ n = 13 by omega) with rfl | rfl | rfl <;>
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n11_a0_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n11_a1_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n11_a2_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n11_a3_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n11_a4_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n12_a0_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n12_a1_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n12_a2_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n12_a3_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n12_a4_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n13_a0_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n13_a1_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n13_a2_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n13_a3_verified G hmiss hact hdeg
    · exact solve_single_base_spec (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) rfl rfl lp_n13_a4_verified G hmiss hact hdeg

/-- **Unconditional Theorem 2.1 of `arXiv:2008.05313`** (`0` `sorry`s). -/
theorem thm_n_four_a_proved :
    ∀ {n a : ℕ}, 11 ≤ n → a ≤ 4 →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        numMissingEdges G ≤ n - 4 + a →
        ∃ w : Finset (Fin n) → ℝ≥0, IsBoundedUncoveredPacking G (1 / 2) (a : ℝ) w :=
  thm_n_four_a_of_base lem_n_four_compressed_base

/-- **Unconditional Theorem 1.1 of `arXiv:2008.05313` / Theorem 2.8 of `arXiv:2008.05311`**
(`0` `sorry`s). -/
theorem thm_n_four_proved :
    ∀ {n : ℕ}, 7 ≤ n → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      n.choose 2 - (n - 4) ≤ H.edgeFinset.card →
        3 * nuStar H = (H.edgeFinset.card : ℝ) :=
  thm_n_four_of_base lem_n_four_compressed_base

/-- **Unconditional Corollary 1.2 of `arXiv:2008.05313`** (`0` `sorry`s). -/
theorem cor_n_four_frac_proved :
    ∀ {n : ℕ}, 7 ≤ n →
      ∀ (φ : Sym2 (Fin n) → ℝ),
        (∀ e, e.IsDiag → φ e = 0) →
        (∀ e, 0 ≤ φ e ∧ φ e ≤ 1) →
        (∑ e ∈ offDiagSym2 (Fin n), (1 - φ e)) ≤ ((n - 4 : ℕ) : ℝ) →
        ∃ w : Finset (Fin n) → ℝ≥0, IsWeightedBoundedPacking φ (1 / 2) 0 w :=
  cor_n_four_frac_of_base lem_n_four_compressed_base

end Lemma1BundleAndMain

end Erdos76
