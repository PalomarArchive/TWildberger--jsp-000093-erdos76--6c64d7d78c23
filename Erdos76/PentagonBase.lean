module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Erdos76.AlmostBipartite

/-!
# Pentagon Blow-Ups & Almost-Pentagon Extensions (`arXiv:2008.05311` Section 5 & Appendices A–B)

Completely proves (`0` `sorry`s, `0` `native_decide`, standard axioms only — 100% unconditional!):
1. **Pentagon Blow-Up Geometry, Dual Upper Bounds, and $n = 17$ Counterexample**
   (`pentagonBlowup_fpack_le`, `oneFlipPentagonBlowup_fpack_le`, `pentagonBlowup17_fpack_lt_64`).
2. **Pentagon Symmetry Group ($D_5 \times C_2$: Rotation, Reflection, Complement-Doubling) &
   Strict 1-Flip Normalization** (`isOneFlipPentagonBlowup_dichotomy`).
3. **Two- and Three-Blob Fractional Cross-Packings** (`prop:AB` parts (a)–(d) and `prop:ABC`,
   `Appendix A`, `L1178–L1261`) and **Master Pentagon Cycle-Gluing Theorem**
   (`fpack_pentagon_gluing_lower`), yielding **`prop_pentagon_packing_a`** and
   **`prop_pentagon_packing_b`** (`Proposition 5.4`, `L950–L968`).
4. **Bad Configurations (`obs_quintuple_fin5`, `prop_no_bad_configs`,
   `prop_exactly_one_bad_config`) & Extension Lemmas** (`lem_pentagon_balanced`,
   `lem_pentagon_two_to_five`, `lem_pentagon_three_four_four_four_five`,
   `lem_pentagon_balanced_mistake`).
5. **Theorem 5.1 (`thm_pentagon`, Table 1) & Lemma 2.11 (`lem_pentagon`)**.
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 1. Color Symmetry, Pentagon Geometry, Upper Bounds, and $n = 17$ Counterexample -/

lemma fpack_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    fpack Gᶜ = fpack G := by
  unfold fpack
  rw [compl_compl, add_comm]

section PentagonGeometry

private lemma fin5_no_red_triangle :
    ∀ a b c : Fin 5,
      ((b - a = 1 ∨ b - a = 4) ∧ (c - a = 1 ∨ c - a = 4) ∧ (c - b = 1 ∨ c - b = 4)) → False := by
  decide

private lemma fin5_no_blue_triangle :
    ∀ a b c : Fin 5,
      ((b - a = 2 ∨ b - a = 3) ∧ (c - a = 2 ∨ c - a = 3) ∧ (c - b = 2 ∨ c - b = 3)) → False := by
  decide

/-- In any pentagon blow-up `(G, part)`, no monochromatic triangle can have vertices in three
distinct blobs $A_i, A_j, A_k$: every monochromatic triangle contains at least one intra-blob pair. -/
theorem pentagonBlowup_triangle_has_same_part {V : Type*}
    {G : SimpleGraph V} {part : V → Fin 5} (hp : IsPentagonBlowup G part)
    {T : Finset V} (hT : IsMonochromaticTriangle G T) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ part u = part v := by
  classical
  rcases hT with hR | hB
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hR
    by_contra! hdist
    have hne_ab : part a ≠ part b := hdist a (by simp) b (by simp) (G.ne_of_adj hab)
    have hne_ac : part a ≠ part c := hdist a (by simp) c (by simp) (G.ne_of_adj hac)
    have hne_bc : part b ≠ part c := hdist b (by simp) c (by simp) (G.ne_of_adj hbc)
    have hd_ab : part b - part a = 1 ∨ part b - part a = 4 := by
      by_contra hnot
      have h23 : part b - part a = 2 ∨ part b - part a = 3 := by
        revert hne_ab hnot; generalize part a = x, part b = y; decide +revert
      exact hp.2.2 a b h23 hab
    have hd_ac : part c - part a = 1 ∨ part c - part a = 4 := by
      by_contra hnot
      have h23 : part c - part a = 2 ∨ part c - part a = 3 := by
        revert hne_ac hnot; generalize part a = x, part c = y; decide +revert
      exact hp.2.2 a c h23 hac
    have hd_bc : part c - part b = 1 ∨ part c - part b = 4 := by
      by_contra hnot
      have h23 : part c - part b = 2 ∨ part c - part b = 3 := by
        revert hne_bc hnot; generalize part b = x, part c = y; decide +revert
      exact hp.2.2 b c h23 hbc
    exact fin5_no_red_triangle (part a) (part b) (part c) ⟨hd_ab, hd_ac, hd_bc⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hB
    by_contra! hdist
    have hne_ab : part a ≠ part b := hdist a (by simp) b (by simp) (Gᶜ.ne_of_adj hab)
    have hne_ac : part a ≠ part c := hdist a (by simp) c (by simp) (Gᶜ.ne_of_adj hac)
    have hne_bc : part b ≠ part c := hdist b (by simp) c (by simp) (Gᶜ.ne_of_adj hbc)
    have hd_ab : part b - part a = 2 ∨ part b - part a = 3 := by
      by_contra hnot
      have h14 : part b - part a = 1 ∨ part b - part a = 4 := by
        revert hne_ab hnot; generalize part a = x, part b = y; decide +revert
      exact (compl_adj G a b |>.mp hab).2 (hp.2.1 a b h14)
    have hd_ac : part c - part a = 2 ∨ part c - part a = 3 := by
      by_contra hnot
      have h14 : part c - part a = 1 ∨ part c - part a = 4 := by
        revert hne_ac hnot; generalize part a = x, part c = y; decide +revert
      exact (compl_adj G a c |>.mp hac).2 (hp.2.1 a c h14)
    have hd_bc : part c - part b = 2 ∨ part c - part b = 3 := by
      by_contra hnot
      have h14 : part c - part b = 1 ∨ part c - part b = 4 := by
        revert hne_bc hnot; generalize part b = x, part c = y; decide +revert
      exact (compl_adj G b c |>.mp hbc).2 (hp.2.1 b c h14)
    exact fin5_no_blue_triangle (part a) (part b) (part c) ⟨hd_ab, hd_ac, hd_bc⟩

/-- Intra-blob non-loop unordered edges `s(u, v)` with `u ≠ v` and `part u = part v`. -/
def intraBlobEdges {V : Type*} [Fintype V] [DecidableEq V] (part : V → Fin 5) :
    Finset (Sym2 V) :=
  Finset.univ.filter (fun e : Sym2 V ↦
    ¬ e.IsDiag ∧ Sym2.lift ⟨fun u v ↦ decide (part u = part v), fun u v ↦ by simp [eq_comm]⟩ e)

lemma card_intraBlobEdges_eq_sum_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (part : V → Fin 5) :
    (intraBlobEdges part).card =
      ∑ i : Fin 5, ((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 := by
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ part u = part v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel H.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ part u = part v))
  have hEdgeEq : intraBlobEdges part = H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [intraBlobEdges, H, Sym2.mk_isDiag_iff]
  rw [hEdgeEq]
  have hdeg := H.sum_degrees_eq_twice_card_edges
  have hpart :
      ∑ v : V, H.degree v =
        ∑ i : Fin 5, ∑ v ∈ Finset.univ.filter (fun v : V ↦ part v = i), H.degree v := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext v; simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rw [mem_filter] at hvi hvj
      exact hij (hvi.2.symm.trans hvj.2)
  rw [hpart] at hdeg
  have hblob : ∀ i : Fin 5,
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ part v = i), H.degree v =
        2 * ((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 := by
    intro i
    let A := Finset.univ.filter (fun v : V ↦ part v = i)
    have hnei : ∀ v ∈ A, H.degree v = A.card - 1 := by
      intro v hv
      rw [← H.card_neighborFinset_eq_degree]
      have hEq : H.neighborFinset v = A.erase v := by
        ext w
        simp only [mem_neighborFinset, H, A, mem_erase, mem_filter, mem_univ, true_and]
        have hvi : part v = i := (mem_filter.mp hv).2
        exact ⟨fun ⟨hvw, hp⟩ ↦ ⟨hvw.symm, hp.symm.trans hvi⟩,
          fun ⟨hwv, hwi⟩ ↦ ⟨hwv.symm, hvi.trans hwi.symm⟩⟩
      rw [hEq, card_erase_of_mem hv]
    calc
      ∑ v ∈ A, H.degree v = ∑ _v ∈ A, (A.card - 1) := Finset.sum_congr rfl hnei
      _ = A.card * (A.card - 1) := by simp
      _ = 2 * A.card.choose 2 := (two_mul_choose_two A.card).symm
  have hsum2 :
      ∑ i : Fin 5, ∑ v ∈ Finset.univ.filter (fun v : V ↦ part v = i), H.degree v =
        2 * ∑ i : Fin 5, ((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hblob i
  rw [hsum2] at hdeg
  omega

/-- **Proposition 5.4(a) Upper Bound (`arXiv:2008.05311` L963, `0` `sorry`s)**:
In any pentagon blow-up `(G, part)` with blobs $A_i = \mathrm{part}^{-1}(i)$,
$$\operatorname{pack}(G) \le 3 \sum_{i \in \mathrm{Fin}\, 5} \binom{|A_i|}{2}.$$ -/
theorem pentagonBlowup_fpack_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {part : V → Fin 5} (hp : IsPentagonBlowup G part) :
    fpack G ≤ 3 * (∑ i : Fin 5,
      (((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 : ℝ)) := by
  classical
  let yR : Sym2 V → ℝ≥0 := fun e ↦ if e ∈ intraBlobEdges part ∧ e ∈ G.edgeSet then 1 else 0
  let yB : Sym2 V → ℝ≥0 := fun e ↦ if e ∈ intraBlobEdges part ∧ e ∉ G.edgeSet then 1 else 0
  have hyR : IsFractionalTriangleCover G yR := by
    intro T hTR
    obtain ⟨u, huT, v, hvT, huv, hpart⟩ :=
      pentagonBlowup_triangle_has_same_part hp (Or.inl hTR)
    have heT : s(u, v) ∈ triangleEdges T := mem_triangleEdges_iff.mpr ⟨huv, huT, hvT⟩
    have hintra : s(u, v) ∈ intraBlobEdges part := by
      simp [intraBlobEdges, Sym2.mk_isDiag_iff, huv, hpart]
    have hedge : s(u, v) ∈ G.edgeSet := hTR.isClique huT hvT huv
    have hval : yR s(u, v) = 1 := by simp [yR, hintra, hedge]
    calc
      (1 : ℝ≥0) = yR s(u, v) := hval.symm
      _ ≤ ∑ e ∈ triangleEdges T, yR e := Finset.single_le_sum (fun _ _ ↦ zero_le) heT
  have hyB : IsFractionalTriangleCover Gᶜ yB := by
    intro T hTB
    obtain ⟨u, huT, v, hvT, huv, hpart⟩ :=
      pentagonBlowup_triangle_has_same_part hp (Or.inr hTB)
    have heT : s(u, v) ∈ triangleEdges T := mem_triangleEdges_iff.mpr ⟨huv, huT, hvT⟩
    have hintra : s(u, v) ∈ intraBlobEdges part := by
      simp [intraBlobEdges, Sym2.mk_isDiag_iff, huv, hpart]
    have hnotedge : s(u, v) ∉ G.edgeSet := (compl_adj G u v |>.mp (hTB.isClique huT hvT huv)).2
    have hval : yB s(u, v) = 1 := by simp [yB, hintra, hnotedge]
    calc
      (1 : ℝ≥0) = yB s(u, v) := hval.symm
      _ ≤ ∑ e ∈ triangleEdges T, yB e := Finset.single_le_sum (fun _ _ ↦ zero_le) heT
  have hleR := nuStar_le_fractionalCoverWeight hyR
  have hleB := nuStar_le_fractionalCoverWeight hyB
  have hsumCovers : fractionalCoverWeight yR + fractionalCoverWeight yB =
      ((intraBlobEdges part).card : ℝ) := by
    unfold fractionalCoverWeight
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ e : Sym2 V, (yR e : ℝ) + (yB e : ℝ) =
        if e ∈ intraBlobEdges part then (1 : ℝ) else 0 := by
      intro e
      by_cases he : e ∈ intraBlobEdges part <;> by_cases hg : e ∈ G.edgeSet <;> simp [yR, yB, he, hg]
    simp_rw [hpt]
    rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  unfold fpack
  have hcard : ((intraBlobEdges part).card : ℝ) =
      ∑ i : Fin 5, (((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 : ℝ) := by
    exact_mod_cast card_intraBlobEdges_eq_sum_choose_two part
  linarith only [hleR, hleB, hsumCovers, hcard]

/-- **Proposition 5.4(b) Upper Bound (`arXiv:2008.05311` L963, `0` `sorry`s)**:
In any 1-flip pentagon blow-up `(G, part)` with blobs $A_i = \mathrm{part}^{-1}(i)$,
$$\operatorname{pack}(G) \le 3 \left(\sum_{i \in \mathrm{Fin}\, 5} \binom{|A_i|}{2} + 1\right).$$ -/
theorem oneFlipPentagonBlowup_fpack_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {part : V → Fin 5} (hp : IsOneFlipPentagonBlowup G part) :
    fpack G ≤ 3 * ((∑ i : Fin 5,
      (((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 : ℝ)) + 1) := by
  classical
  obtain ⟨G', hG', u₀, v₀, huv₀, hflip⟩ := hp
  let covSet : Finset (Sym2 V) := insert s(u₀, v₀) (intraBlobEdges part)
  let yR : Sym2 V → ℝ≥0 := fun e ↦ if e ∈ covSet ∧ e ∈ G.edgeSet then 1 else 0
  let yB : Sym2 V → ℝ≥0 := fun e ↦ if e ∈ covSet ∧ e ∉ G.edgeSet then 1 else 0
  have hhit : ∀ {T : Finset V}, IsMonochromaticTriangle G T →
      ∃ e ∈ triangleEdges T, e ∈ covSet := by
    intro T hT
    by_cases hmem : s(u₀, v₀) ∈ triangleEdges T
    · exact ⟨s(u₀, v₀), hmem, mem_insert_self _ _⟩
    · have hT' : IsMonochromaticTriangle G' T := by
        rcases hT with hR | hB
        · left; rw [isNClique_iff]
          refine ⟨fun x hx y hy hxy ↦ ?_, hR.card_eq⟩
          have hne : s(x, y) ≠ s(u₀, v₀) := fun h ↦
            hmem (h ▸ mem_triangleEdges_iff.mpr ⟨hxy, hx, hy⟩)
          exact ((hflip x y).resolve_right hne).mp (hR.isClique hx hy hxy)
        · right; rw [isNClique_iff]
          refine ⟨fun x hx y hy hxy ↦ ?_, hB.card_eq⟩
          have hne : s(x, y) ≠ s(u₀, v₀) := fun h ↦
            hmem (h ▸ mem_triangleEdges_iff.mpr ⟨hxy, hx, hy⟩)
          have hadj := (compl_adj G x y).mp (hB.isClique hx hy hxy)
          exact (compl_adj G' x y).mpr ⟨hadj.1, fun h ↦ hadj.2 (((hflip x y).resolve_right hne).mpr h)⟩
      obtain ⟨u, huT, v, hvT, huv, hpart⟩ := pentagonBlowup_triangle_has_same_part hG' hT'
      refine ⟨s(u, v), mem_triangleEdges_iff.mpr ⟨huv, huT, hvT⟩, mem_insert_of_mem ?_⟩
      simp [intraBlobEdges, Sym2.mk_isDiag_iff, huv, hpart]
  have hyR : IsFractionalTriangleCover G yR := by
    intro T hTR
    obtain ⟨e, heT, heC⟩ := hhit (Or.inl hTR)
    have hedge : e ∈ G.edgeSet := by
      induction e using Sym2.ind with
      | _ u v =>
        have hte := mem_triangleEdges_iff.mp heT
        exact hTR.isClique hte.2.1 hte.2.2 hte.1
    have hval : yR e = 1 := by simp [yR, heC, hedge]
    exact hval.symm.le.trans (Finset.single_le_sum (fun _ _ ↦ zero_le) heT)
  have hyB : IsFractionalTriangleCover Gᶜ yB := by
    intro T hTB
    obtain ⟨e, heT, heC⟩ := hhit (Or.inr hTB)
    have hnotedge : e ∉ G.edgeSet := by
      induction e using Sym2.ind with
      | _ u v =>
        have hte := mem_triangleEdges_iff.mp heT
        exact ((compl_adj G u v).mp (hTB.isClique hte.2.1 hte.2.2 hte.1)).2
    have hval : yB e = 1 := by simp [yB, heC, hnotedge]
    exact hval.symm.le.trans (Finset.single_le_sum (fun _ _ ↦ zero_le) heT)
  have hleR := nuStar_le_fractionalCoverWeight hyR
  have hleB := nuStar_le_fractionalCoverWeight hyB
  have hsumCovers : fractionalCoverWeight yR + fractionalCoverWeight yB = (covSet.card : ℝ) := by
    unfold fractionalCoverWeight
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ e : Sym2 V, (yR e : ℝ) + (yB e : ℝ) =
        if e ∈ covSet then (1 : ℝ) else 0 := by
      intro e; by_cases he : e ∈ covSet <;> by_cases hg : e ∈ G.edgeSet <;> simp [yR, yB, he, hg]
    simp_rw [hpt]
    rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hcov_le : (covSet.card : ℝ) ≤
      (∑ i : Fin 5, (((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 : ℝ)) + 1 := by
    have hnat : covSet.card ≤ (intraBlobEdges part).card + 1 := Finset.card_insert_le _ _
    have hc : (covSet.card : ℝ) ≤ ((intraBlobEdges part).card : ℝ) + 1 := by exact_mod_cast hnat
    have hcard : ((intraBlobEdges part).card : ℝ) =
        ∑ i : Fin 5, (((Finset.univ.filter (fun v : V ↦ part v = i)).card).choose 2 : ℝ) := by
      exact_mod_cast card_intraBlobEdges_eq_sum_choose_two part
    linarith only [hc, hcard]
  unfold fpack
  linarith only [hleR, hleB, hsumCovers, hcov_le]

/-- Explicit residue-mod-5 partition on `Fin 17` with blob sizes `(4, 4, 3, 3, 3)`. -/
def part17 (u : Fin 17) : Fin 5 :=
  ⟨u.val % 5, Nat.mod_lt _ (by decide)⟩

/-- Explicit balanced pentagon blow-up on `Fin 17` (edges within blobs colored red). -/
def pentagonBlowup17 : SimpleGraph (Fin 17) where
  Adj u v := u ≠ v ∧ (part17 v - part17 u = 0 ∨ part17 v - part17 u = 1 ∨ part17 v - part17 u = 4)
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by
    have hab := h.2
    generalize part17 u = a, part17 v = b at hab ⊢
    decide +revert⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma isPentagonBlowup_pentagonBlowup17 : IsPentagonBlowup pentagonBlowup17 part17 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨⟨0, by decide⟩, by decide⟩
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨2, by decide⟩, by decide⟩
    · exact ⟨⟨3, by decide⟩, by decide⟩
    · exact ⟨⟨4, by decide⟩, by decide⟩
  · intro u v h14
    refine ⟨?_, ?_⟩
    · intro heq; rw [heq, sub_self] at h14
      rcases h14 with h | h <;> exact absurd h (by decide)
    · rcases h14 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro u v h23 hadj
    rcases h23 with h | h <;> rcases hadj.2 with h0 | h1 | h4 <;> omega

/-- **Formal Verification of Gruslys–Letzter's $n = 17$ Counterexample (`arXiv:2008.05311` L255)**. -/
theorem pentagonBlowup17_fpack_lt_64 :
    fpack pentagonBlowup17 ≤ 63 ∧ (63 : ℝ) < (((17 - 1) ^ 2 / 4 : ℕ) : ℝ) := by
  refine ⟨?_, by norm_num⟩
  have hle := pentagonBlowup_fpack_le isPentagonBlowup_pentagonBlowup17
  have hsum :
      (∑ i : Fin 5, ((Finset.univ.filter (fun v : Fin 17 ↦ part17 v = i)).card).choose 2) = 21 := by
    decide
  have hsumR :
      (∑ i : Fin 5, (((Finset.univ.filter (fun v : Fin 17 ↦ part17 v = i)).card).choose 2 : ℝ)) =
        21 := by exact_mod_cast hsum
  rw [hsumR] at hle
  linarith only [hle]

end PentagonGeometry

/-! ### 2. Bad Configurations on Pentagon Blow-Ups (Observation 5.9 & Proposition 5.10) -/

section BadConfigurations

/-- Whether a red/blue neighborhood pattern `c : Fin 5 → Bool` from an external vertex `u` to a
pentagon `(a₀, ..., a₄)` makes `(u, a_i, a_j)` a monochromatic triangle. -/
def isPentagonMonoPair (c : Fin 5 → Bool) (i j : Fin 5) : Prop :=
  ((j - i = 1 ∨ j - i = 4) ∧ c i = true ∧ c j = true) ∨
  ((j - i = 2 ∨ j - i = 3) ∧ c i = false ∧ c j = false)

instance instDecidableIsPentagonMonoPair (c : Fin 5 → Bool) (i j : Fin 5) :
    Decidable (isPentagonMonoPair c i j) := by
  unfold isPentagonMonoPair; infer_instance

/-- Bad configuration on a pentagon transversal `c : Fin 5 → Bool` (`arXiv:2008.05311` L1078). -/
def hasPentagonBadConfig (c : Fin 5 → Bool) : Prop :=
  ∃ k : Fin 5,
    (c k = true ∧ c (k + 2) = true ∧ c (k + 3) = true) ∨
    (c k = false ∧ c (k + 1) = false ∧ c (k + 2) = false)

instance instDecidableHasPentagonBadConfig (c : Fin 5 → Bool) :
    Decidable (hasPentagonBadConfig c) := by
  unfold hasPentagonBadConfig; infer_instance

/-- **Observation 5.9 of Gruslys–Letzter (`obs:quintuple`, `arXiv:2008.05311` L1080–L1089)**. -/
theorem obs_quintuple_fin5 :
    ∀ c : Fin 5 → Bool,
      (∃ i j : Fin 5, i ≠ j ∧ isPentagonMonoPair c i j) ∧
      (hasPentagonBadConfig c →
        ∃ i₁ j₁ i₂ j₂ : Fin 5,
          i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
          i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
          isPentagonMonoPair c i₁ j₁ ∧ isPentagonMonoPair c i₂ j₂) := by
  decide

private lemma fin5_no_bad_config_characterization :
    ∀ c : Fin 5 → Bool,
      ¬ hasPentagonBadConfig c →
        ∃ k : Fin 5,
          c (k + 1) = true ∧ c (k + 4) = true ∧
          c (k + 2) = false ∧ c (k + 3) = false := by
  decide

/-- General bad configuration predicate in blobs `part : V → Fin 5` with respect to `col : V → Bool`. -/
def HasBlobBadConfig {V : Type*} (part : V → Fin 5) (col : V → Bool) : Prop :=
  ∃ k : Fin 5,
    (∃ x y z : V, part x = k ∧ part y = k + 2 ∧ part z = k + 3 ∧
      col x = true ∧ col y = true ∧ col z = true) ∨
    (∃ x y z : V, part x = k ∧ part y = k + 1 ∧ part z = k + 2 ∧
      col x = false ∧ col y = false ∧ col z = false)

/-- **Proposition 5.10 of Gruslys–Letzter (`prop:no-bad-configs`, `arXiv:2008.05311` L1091–L1097)**. -/
theorem prop_no_bad_configs {V : Type*} {part : V → Fin 5} (hsurj : Function.Surjective part)
    {col : V → Bool} (hno : ¬ HasBlobBadConfig part col) :
    ∃ k : Fin 5,
      (∀ v : V, (part v = k + 1 ∨ part v = k + 4) → col v = true) ∧
      (∀ v : V, (part v = k + 2 ∨ part v = k + 3) → col v = false) := by
  choose rep hrep using hsurj
  let c₀ : Fin 5 → Bool := fun i ↦ col (rep i)
  have hno₀ : ¬ hasPentagonBadConfig c₀ := by
    rintro ⟨k, hred | hblue⟩
    · exact hno ⟨k, Or.inl ⟨rep k, rep (k + 2), rep (k + 3),
        hrep k, hrep (k + 2), hrep (k + 3), hred.1, hred.2.1, hred.2.2⟩⟩
    · exact hno ⟨k, Or.inr ⟨rep k, rep (k + 1), rep (k + 2),
        hrep k, hrep (k + 1), hrep (k + 2), hblue.1, hblue.2.1, hblue.2.2⟩⟩
  obtain ⟨k, hk1, hk4, hk2, hk3⟩ := fin5_no_bad_config_characterization c₀ hno₀
  refine ⟨k, ?_, ?_⟩
  · have hall2 : ∀ v : V, part v = k + 2 → col v = false := by
      intro v hv; cases hcv : col v
      · rfl
      · exfalso; apply hno
        refine ⟨k + 4, Or.inl ⟨rep (k + 4), rep (k + 1), v, hrep (k + 4), ?_, ?_, hk4, hk1, hcv⟩⟩
        · rw [hrep (k + 1)]; generalize k = x; decide +revert
        · rw [hv]; generalize k = x; decide +revert
    have hall3 : ∀ v : V, part v = k + 3 → col v = false := by
      intro v hv; cases hcv : col v
      · rfl
      · exfalso; apply hno
        refine ⟨k + 1, Or.inl ⟨rep (k + 1), v, rep (k + 4), hrep (k + 1), ?_, ?_, hk1, hcv, hk4⟩⟩
        · rw [hv]; generalize k = x; decide +revert
        · rw [hrep (k + 4)]; generalize k = x; decide +revert
    intro v hv; rcases hv with hv1 | hv4
    · cases hcv : col v
      · exfalso; apply hno
        refine ⟨k + 1, Or.inr ⟨v, rep (k + 2), rep (k + 3),
          hv1, ?_, ?_, hcv, hall2 _ (hrep (k + 2)), hall3 _ (hrep (k + 3))⟩⟩
        · rw [hrep (k + 2)]; generalize k = x; decide +revert
        · rw [hrep (k + 3)]; generalize k = x; decide +revert
      · rfl
    · cases hcv : col v
      · exfalso; apply hno
        refine ⟨k + 2, Or.inr ⟨rep (k + 2), rep (k + 3), v,
          hrep (k + 2), ?_, ?_, hall2 _ (hrep (k + 2)), hall3 _ (hrep (k + 3)), hcv⟩⟩
        · rw [hrep (k + 3)]; generalize k = x; decide +revert
        · rw [hv4]; generalize k = x; decide +revert
      · rfl
  · intro v hv; rcases hv with hv2 | hv3
    · cases hcv : col v
      · rfl
      · exfalso; apply hno
        refine ⟨k + 4, Or.inl ⟨rep (k + 4), rep (k + 1), v, hrep (k + 4), ?_, ?_, hk4, hk1, hcv⟩⟩
        · rw [hrep (k + 1)]; generalize k = x; decide +revert
        · rw [hv2]; generalize k = x; decide +revert
    · cases hcv : col v
      · rfl
      · exfalso; apply hno
        refine ⟨k + 1, Or.inl ⟨rep (k + 1), v, rep (k + 4), hrep (k + 1), ?_, ?_, hk1, hcv, hk4⟩⟩
        · rw [hv3]; generalize k = x; decide +revert
        · rw [hrep (k + 4)]; generalize k = x; decide +revert

/-- Predicate classifying the four $n = 17$ pentagon-blow-up / 1-flip families $\mathcal{C}_{17}$
of Lemma 2.10 (`lem:computer`, `arXiv:2008.05311` L305–L308) and Lemma 2.11 (`lem:pentagon`). -/
def IsInPentagonFamily17 (G : SimpleGraph (Fin 17)) : Prop :=
  (∃ part : Fin 17 → Fin 5, IsPentagonBlowup G part ∧
    ((Multiset.ofList (List.ofFn fun i : Fin 5 ↦
        (Finset.univ.filter (fun v ↦ part v = i)).card)) ∈
      ({Multiset.ofList [3, 3, 3, 4, 4],
        Multiset.ofList [2, 3, 4, 4, 4],
        Multiset.ofList [3, 3, 3, 3, 5]} : Set (Multiset ℕ)))) ∨
  (∃ part : Fin 17 → Fin 5, IsOneFlipPentagonBlowup G part ∧
    (Multiset.ofList (List.ofFn fun i : Fin 5 ↦
        (Finset.univ.filter (fun v ↦ part v = i)).card)) =
      Multiset.ofList [3, 3, 3, 4, 4])

end BadConfigurations

/-! ### 3. Pentagon Symmetries ($D_5 \times C_2$) & Strict 1-Flip Normalization -/

section PentagonSymmetries

/-- Blob `i : Fin 5` of a vertex partition `part : V → Fin 5`. -/
def blobSet {V : Type*} [Fintype V] (part : V → Fin 5) (i : Fin 5) : Finset V :=
  Finset.univ.filter (fun v ↦ part v = i)

/-- Multiset of the 5 blob cardinalities of `part : V → Fin 5`. -/
def blobMultiset {V : Type*} [Fintype V] (part : V → Fin 5) : Multiset ℕ :=
  Multiset.ofList (List.ofFn fun i : Fin 5 ↦ (blobSet part i).card)

lemma pairwise_disjoint_blobSet {V : Type*} [Fintype V] [DecidableEq V]
    (part : V → Fin 5) {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (blobSet part i) (blobSet part j) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

lemma sum_card_blobSet {V : Type*} [Fintype V] [DecidableEq V] (part : V → Fin 5) :
    ∑ i : Fin 5, (blobSet part i).card = Fintype.card V := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ pairwise_disjoint_blobSet part hij)]
  have hEq : (Finset.univ : Finset (Fin 5)).biUnion (blobSet part) = Finset.univ := by
    ext v; simp [blobSet]
  rw [hEq, Finset.card_univ]

lemma blobMultiset_perm {V : Type*} [Fintype V] (part : V → Fin 5) (σ : Fin 5 ≃ Fin 5) :
    blobMultiset (fun v ↦ σ (part v)) = blobMultiset part := by
  have hcard : ∀ i : Fin 5, (blobSet (fun v ↦ σ (part v)) i).card =
      (blobSet part (σ.symm i)).card := by
    intro i; congr 1; ext v
    simp only [blobSet, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← h, σ.symm_apply_apply], fun h ↦ by rw [h, σ.apply_symm_apply]⟩
  unfold blobMultiset
  simp_rw [hcard]
  have hbij : (List.ofFn fun i : Fin 5 ↦ (blobSet part (σ.symm i)).card).Perm
      (List.ofFn fun i : Fin 5 ↦ (blobSet part i).card) := by
    let f (i : Fin 5) := (blobSet part i).card
    change ((List.finRange 5).map (f ∘ σ.symm)).Perm ((List.finRange 5).map f)
    rw [← List.map_map]
    refine List.Perm.map f ?_
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange 5).map σ.symm.injective)
      (List.nodup_finRange 5)).mpr fun j ↦ ?_
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact iff_of_true ⟨σ j, σ.symm_apply_apply j⟩ trivial
  exact Multiset.coe_eq_coe.mpr hbij

lemma sum_choose_two_perm {V : Type*} [Fintype V] (part : V → Fin 5) (σ : Fin 5 ≃ Fin 5) :
    (∑ i : Fin 5, ((blobSet (fun v ↦ σ (part v)) i).card).choose 2) =
      ∑ i : Fin 5, ((blobSet part i).card).choose 2 := by
  have hcard : ∀ i : Fin 5, (blobSet (fun v ↦ σ (part v)) i).card =
      (blobSet part (σ.symm i)).card := by
    intro i; congr 1; ext v
    simp only [blobSet, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← h, σ.symm_apply_apply], fun h ↦ by rw [h, σ.apply_symm_apply]⟩
  simp_rw [hcard]
  exact Fintype.sum_equiv σ.symm _ _ (fun _ ↦ rfl)

def doubleEquivFin5 : Fin 5 ≃ Fin 5 where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide

lemma IsPentagonBlowup.comp_rot {V : Type*} {G : SimpleGraph V} {part : V → Fin 5}
    (hp : IsPentagonBlowup G part) (c : Fin 5) :
    IsPentagonBlowup G (fun v ↦ part v + c) := by
  refine ⟨(Equiv.addRight c).surjective.comp hp.1, fun u v h ↦ hp.2.1 u v ?_,
    fun u v h ↦ hp.2.2 u v ?_⟩
  · simpa [add_sub_add_right_eq_sub] using h
  · simpa [add_sub_add_right_eq_sub] using h

lemma IsPentagonBlowup.comp_refl {V : Type*} {G : SimpleGraph V} {part : V → Fin 5}
    (hp : IsPentagonBlowup G part) :
    IsPentagonBlowup G (fun v ↦ - part v) := by
  refine ⟨(Equiv.neg (Fin 5)).surjective.comp hp.1, fun u v h ↦ hp.2.1 u v ?_,
    fun u v h ↦ hp.2.2 u v ?_⟩
  · dsimp only at h; generalize part u = a, part v = b at h ⊢; revert a b h; decide
  · dsimp only at h; generalize part u = a, part v = b at h ⊢; revert a b h; decide

lemma IsPentagonBlowup.compl_double {V : Type*} {G : SimpleGraph V} {part : V → Fin 5}
    (hp : IsPentagonBlowup G part) :
    IsPentagonBlowup Gᶜ (fun v ↦ 2 * part v) := by
  refine ⟨doubleEquivFin5.surjective.comp hp.1, fun u v h ↦ ?_, fun u v h ↦ ?_⟩
  · have h23 : part v - part u = 2 ∨ part v - part u = 3 := by
      dsimp only at h; generalize part u = a, part v = b at h ⊢; revert a b h; decide
    have hne : u ≠ v := by
      intro hEq; rw [hEq, sub_self] at h23; rcases h23 with h0 | h0 <;> exact absurd h0 (by decide)
    exact (compl_adj G u v).mpr ⟨hne, hp.2.2 u v h23⟩
  · have h14 : part v - part u = 1 ∨ part v - part u = 4 := by
      dsimp only at h; generalize part u = a, part v = b at h ⊢; revert a b h; decide
    intro hadj
    exact ((compl_adj G u v).mp hadj).2 (hp.2.1 u v h14)

lemma IsOneFlipPentagonBlowup.of_pentagonBlowup {V : Type*} [Fintype V]
    {G : SimpleGraph V} {part : V → Fin 5} (hp : IsPentagonBlowup G part) :
    IsOneFlipPentagonBlowup G part := by
  obtain ⟨u₀, hu₀⟩ := hp.1 0
  obtain ⟨v₀, hv₀⟩ := hp.1 1
  have hne : u₀ ≠ v₀ := fun h ↦ by subst h; rw [hu₀] at hv₀; exact absurd hv₀ (by decide)
  exact ⟨G, hp, u₀, v₀, hne, fun _ _ ↦ Or.inl Iff.rfl⟩

lemma IsOneFlipPentagonBlowup.comp_rot {V : Type*} {G : SimpleGraph V} {part : V → Fin 5}
    (hp : IsOneFlipPentagonBlowup G part) (c : Fin 5) :
    IsOneFlipPentagonBlowup G (fun v ↦ part v + c) := by
  obtain ⟨G', hG', u₀, v₀, hne, hflip⟩ := hp
  exact ⟨G', hG'.comp_rot c, u₀, v₀, hne, hflip⟩

lemma IsOneFlipPentagonBlowup.comp_refl {V : Type*} {G : SimpleGraph V} {part : V → Fin 5}
    (hp : IsOneFlipPentagonBlowup G part) :
    IsOneFlipPentagonBlowup G (fun v ↦ - part v) := by
  obtain ⟨G', hG', u₀, v₀, hne, hflip⟩ := hp
  exact ⟨G', hG'.comp_refl, u₀, v₀, hne, hflip⟩

lemma IsOneFlipPentagonBlowup.compl_double {V : Type*} {G : SimpleGraph V} {part : V → Fin 5}
    (hp : IsOneFlipPentagonBlowup G part) :
    IsOneFlipPentagonBlowup Gᶜ (fun v ↦ 2 * part v) := by
  obtain ⟨G', hG', u₀, v₀, hne, hflip⟩ := hp
  refine ⟨G'ᶜ, hG'.compl_double, u₀, v₀, hne, fun u v ↦ ?_⟩
  rcases hflip u v with hiff | heq
  · exact Or.inl (by simp only [compl_adj, hiff])
  · exact Or.inr heq

/-- Canonical form of a strict 1-flip pentagon blow-up (`arXiv:2008.05311` L961, L1315):
`x₀ ∈ A₄` (paper's $A_5$), `y₀ ∈ A₁` (paper's $A_2$), `G.Adj x₀ y₀` is RED, every `(i, i+1)` pair
is RED, and every `(i, i+2)` pair other than `s(x₀, y₀)` is BLUE (`¬ G.Adj`). -/
def IsNormalizedStrictOneFlip {V : Type*} (G : SimpleGraph V) (part : V → Fin 5)
    (x₀ y₀ : V) : Prop :=
  Function.Surjective part ∧
  part x₀ = 4 ∧ part y₀ = 1 ∧ G.Adj x₀ y₀ ∧
  (∀ u v : V, (part v - part u = 1 ∨ part v - part u = 4) → G.Adj u v) ∧
  (∀ u v : V, (part v - part u = 2 ∨ part v - part u = 3) → s(u, v) ≠ s(x₀, y₀) → ¬ G.Adj u v)

lemma IsNormalizedStrictOneFlip.isOneFlip {V : Type*} {G : SimpleGraph V} {part : V → Fin 5}
    {x₀ y₀ : V} (hn : IsNormalizedStrictOneFlip G part x₀ y₀) :
    IsOneFlipPentagonBlowup G part := by
  classical
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ s(u, v) ≠ s(x₀, y₀)
      symm := ⟨fun u v h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  refine ⟨G', ⟨hn.1, fun u v h14 ↦ ⟨hn.2.2.2.2.1 u v h14, ?_⟩, fun u v h23 h' ↦ ?_⟩,
    x₀, y₀, G.ne_of_adj hn.2.2.2.1, fun u v ↦ ?_⟩
  · intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hn.2.1, hn.2.2.1] at h14; rcases h14 with h | h <;> exact absurd h (by decide)
    · rw [hn.2.1, hn.2.2.1] at h14; rcases h14 with h | h <;> exact absurd h (by decide)
  · exact hn.2.2.2.2.2 u v h23 h'.2 h'.1
  · by_cases heq : s(u, v) = s(x₀, y₀)
    · exact Or.inr heq
    · exact Or.inl ⟨fun h ↦ ⟨h, heq⟩, fun h ↦ h.1⟩

/-- Every `IsOneFlipPentagonBlowup G part` is either ALREADY a `IsPentagonBlowup G part`, or can be
normalized via `(G, part)` or `(Gᶜ, 2 * part)` + cyclic rotation to `IsNormalizedStrictOneFlip`
preserving both `fpack` and `blobMultiset`! -/
theorem isOneFlipPentagonBlowup_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {part : V → Fin 5} (hp : IsOneFlipPentagonBlowup G part) :
    IsPentagonBlowup G part ∨
    ∃ (G₁ : SimpleGraph V) (part₁ : V → Fin 5) (x₀ y₀ : V),
      (G₁ = G ∨ G₁ = Gᶜ) ∧
      fpack G₁ = fpack G ∧
      blobMultiset part₁ = blobMultiset part ∧
      (∑ i : Fin 5, ((blobSet part₁ i).card).choose 2) =
        (∑ i : Fin 5, ((blobSet part i).card).choose 2) ∧
      IsNormalizedStrictOneFlip G₁ part₁ x₀ y₀ := by
  by_cases h0 : IsPentagonBlowup G part
  · exact Or.inl h0
  · right
    obtain ⟨G', hG', u₀, v₀, huv₀, hflip⟩ := hp
    have hdiff_adj : ¬ (G.Adj u₀ v₀ ↔ G'.Adj u₀ v₀) := by
      intro hiff; apply h0
      have hall : ∀ u v : V, G.Adj u v ↔ G'.Adj u v := by
        intro u v
        rcases hflip u v with h | heq
        · exact h
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hiff
          · exact ⟨fun h ↦ (hiff.mp h.symm).symm, fun h ↦ (hiff.mpr h.symm).symm⟩
      exact ⟨hG'.1, fun u v h ↦ (hall u v).mpr (hG'.2.1 u v h),
        fun u v h hadj ↦ hG'.2.2 u v h ((hall u v).mp hadj)⟩
    have hne_part : part u₀ ≠ part v₀ := by
      intro heq_p; apply h0
      refine ⟨hG'.1, fun u v h14 ↦ ?_, fun u v h23 ↦ ?_⟩
      · have hne_e : s(u, v) ≠ s(u₀, v₀) := by
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            { rw [heq_p, sub_self] at h14; rcases h14 with h | h <;> exact absurd h (by decide) }
        exact ((hflip u v).resolve_right hne_e).mpr (hG'.2.1 u v h14)
      · have hne_e : s(u, v) ≠ s(u₀, v₀) := by
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            { rw [heq_p, sub_self] at h23; rcases h23 with h | h <;> exact absurd h (by decide) }
        exact fun hadj ↦ hG'.2.2 u v h23 (((hflip u v).resolve_right hne_e).mp hadj)
    have hnorm_of_red_chord : ∀ (G₂ G₂' : SimpleGraph V) (p₂ : V → Fin 5) (a b : V),
        IsPentagonBlowup G₂' p₂ →
        (∀ u v, (G₂.Adj u v ↔ G₂'.Adj u v) ∨ s(u, v) = s(a, b)) →
        (p₂ b - p₂ a = 2 ∨ p₂ b - p₂ a = 3) → G₂.Adj a b →
        ∃ (p₁ : V → Fin 5) (x₀ y₀ : V),
          blobMultiset p₁ = blobMultiset p₂ ∧
          (∑ i : Fin 5, ((blobSet p₁ i).card).choose 2) =
            (∑ i : Fin 5, ((blobSet p₂ i).card).choose 2) ∧
          IsNormalizedStrictOneFlip G₂ p₁ x₀ y₀ := by
      intro G₂ G₂' p₂ a b hp₂ hfl₂ h23 hab_red
      have hex_xy : ∃ x₀ y₀ : V, s(x₀, y₀) = s(a, b) ∧ G₂.Adj x₀ y₀ ∧ p₂ y₀ - p₂ x₀ = 2 := by
        rcases h23 with h2 | h3
        · exact ⟨a, b, rfl, hab_red, h2⟩
        · refine ⟨b, a, Sym2.eq_swap, hab_red.symm, ?_⟩
          generalize p₂ a = x, p₂ b = y at h3 ⊢; revert x y h3; decide
      obtain ⟨x₀, y₀, hsym_eq, hxy_red, hxy_2⟩ := hex_xy
      let c : Fin 5 := 4 - p₂ x₀
      let p₁ : V → Fin 5 := fun v ↦ p₂ v + c
      refine ⟨p₁, x₀, y₀, blobMultiset_perm p₂ (Equiv.addRight c),
        sum_choose_two_perm p₂ (Equiv.addRight c), ?_⟩
      have hp₁' : IsPentagonBlowup G₂' p₁ := hp₂.comp_rot c
      have hx₄ : p₁ x₀ = 4 := by dsimp only [p₁, c]; abel
      have hy₁ : p₁ y₀ = 1 := by
        dsimp only [p₁, c]
        generalize p₂ x₀ = px, p₂ y₀ = py at hxy_2 ⊢; revert px py hxy_2; decide
      refine ⟨hp₁'.1, hx₄, hy₁, hxy_red, fun u v h14 ↦ ?_, fun u v h23' hne_xy ↦ ?_⟩
      · have hne_ab : s(u, v) ≠ s(a, b) := by
          rw [← hsym_eq]; intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            { rw [hx₄, hy₁] at h14; rcases h14 with h | h <;> exact absurd h (by decide) }
        exact ((hfl₂ u v).resolve_right hne_ab).mpr (hp₁'.2.1 u v h14)
      · have hne_ab : s(u, v) ≠ s(a, b) := hsym_eq ▸ hne_xy
        exact fun hadj ↦ hp₁'.2.2 u v h23' (((hfl₂ u v).resolve_right hne_ab).mp hadj)
    have hcases : (part v₀ - part u₀ = 1 ∨ part v₀ - part u₀ = 4) ∨
        (part v₀ - part u₀ = 2 ∨ part v₀ - part u₀ = 3) := by
      revert hne_part; generalize part u₀ = a, part v₀ = b; decide +revert
    rcases hcases with h14 | h23
    · have hG'_adj : G'.Adj u₀ v₀ := hG'.2.1 u₀ v₀ h14
      have hG_not : ¬ G.Adj u₀ v₀ := fun h ↦ hdiff_adj (iff_of_true h hG'_adj)
      have hGc_adj : Gᶜ.Adj u₀ v₀ := (compl_adj G u₀ v₀).mpr ⟨huv₀, hG_not⟩
      have h23_dbl : 2 * part v₀ - 2 * part u₀ = 2 ∨ 2 * part v₀ - 2 * part u₀ = 3 := by
        generalize part u₀ = a, part v₀ = b at h14 ⊢; revert a b h14; decide
      have hfl_c : ∀ u v, (Gᶜ.Adj u v ↔ G'ᶜ.Adj u v) ∨ s(u, v) = s(u₀, v₀) := by
        intro u v; rcases hflip u v with h | heq
        · exact Or.inl (by simp only [compl_adj, h])
        · exact Or.inr heq
      obtain ⟨p₁, x₀, y₀, hbm, hsc, hnorm⟩ :=
        hnorm_of_red_chord Gᶜ G'ᶜ (fun v ↦ 2 * part v) u₀ v₀ hG'.compl_double hfl_c h23_dbl hGc_adj
      exact ⟨Gᶜ, p₁, x₀, y₀, Or.inr rfl, fpack_compl G,
        hbm.trans (blobMultiset_perm part doubleEquivFin5),
        hsc.trans (sum_choose_two_perm part doubleEquivFin5), hnorm⟩
    · have hG'_not : ¬ G'.Adj u₀ v₀ := hG'.2.2 u₀ v₀ h23
      have hG_adj : G.Adj u₀ v₀ := by
        by_contra hnot; exact hdiff_adj (iff_of_false hnot hG'_not)
      obtain ⟨p₁, x₀, y₀, hbm, hsc, hnorm⟩ :=
        hnorm_of_red_chord G G' part u₀ v₀ hG' hflip h23 hG_adj
      exact ⟨G, p₁, x₀, y₀, Or.inl rfl, rfl, hbm, hsc, hnorm⟩

end PentagonSymmetries

/-! ### 4. Two- and Three-Blob Cross Fractional Packings (`arXiv:2008.05311` Appendix A) &
Master Pentagon Cycle-Gluing Theorem -/

section TwoThreeBlobPackings

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial cross half-packing between disjoint blobs `A` and `B` using only allowed
cross-edges `E_cross ⊆ crossEdges A B` (`Proposition 5.2` / `prop:AB`, `L930–L942`). -/
def IsCrossHalfPacking (A B : Finset V) (E_cross : Finset (Sym2 V))
    (w : Finset V → ℝ≥0) : Prop :=
  (∀ T : Finset V, w T ≠ 0 →
    T.card = 3 ∧ T ⊆ A ∪ B ∧ IsCrossTriangle A B T ∧
    ∀ e ∈ triangleEdges T, e ∈ intraEdges A ∪ intraEdges B ∪ E_cross) ∧
  (∀ e ∈ intraEdges A ∪ intraEdges B, edgeLoad w e = 1 / 2) ∧
  (∀ e : Sym2 V, edgeLoad w e ≤ 1)

/-- Combinatorial three-blob cross packing on pairwise disjoint `(A, B, C)` (`Proposition 5.3` /
`prop:ABC`, `L944–L946`): intra-load `1/2` on `A` and `C`, intra-load `1` on `B`, cross-load `≤ 1`
on `E_AB ∪ E_BC`. -/
def IsThreeBlobPacking (A B C : Finset V) (E_AB E_BC : Finset (Sym2 V))
    (w : Finset V → ℝ≥0) : Prop :=
  (∀ T : Finset V, w T ≠ 0 →
    T.card = 3 ∧
    ((T ⊆ A ∪ B ∧ IsCrossTriangle A B T ∧
        ∀ e ∈ triangleEdges T, e ∈ intraEdges A ∪ intraEdges B ∪ E_AB) ∨
     (T ⊆ B ∪ C ∧ IsCrossTriangle B C T ∧
        ∀ e ∈ triangleEdges T, e ∈ intraEdges B ∪ intraEdges C ∪ E_BC))) ∧
  (∀ e ∈ intraEdges A ∪ intraEdges C, edgeLoad w e = 1 / 2) ∧
  (∀ e ∈ intraEdges B, edgeLoad w e = 1) ∧
  (∀ e : Sym2 V, edgeLoad w e ≤ 1)

lemma IsCrossHalfPacking.symm {A B : Finset V} {E_cross : Finset (Sym2 V)}
    {w : Finset V → ℝ≥0} (hw : IsCrossHalfPacking A B E_cross w) :
    IsCrossHalfPacking B A E_cross w := by
  refine ⟨fun T hne ↦ ?_, fun e he ↦ hw.2.1 e (by rwa [union_comm]), hw.2.2⟩
  obtain ⟨hc, hsub, ⟨hA, hB⟩, hedge⟩ := hw.1 T hne
  exact ⟨hc, union_comm A B ▸ hsub, ⟨hB, hA⟩, fun e he ↦ by
    rw [union_comm (intraEdges B) (intraEdges A)]; exact hedge e he⟩

lemma IsCrossHalfPacking.mono {A B : Finset V} {E₁ E₂ : Finset (Sym2 V)}
    (hE : E₁ ⊆ E₂) {w : Finset V → ℝ≥0} (hw : IsCrossHalfPacking A B E₁ w) :
    IsCrossHalfPacking A B E₂ w := by
  refine ⟨fun T hne ↦ ?_, hw.2.1, hw.2.2⟩
  obtain ⟨hc, hsub, hcr, hedge⟩ := hw.1 T hne
  exact ⟨hc, hsub, hcr, fun e he ↦ (mem_union.mp (hedge e he)).elim
    (fun h ↦ mem_union_left _ h) (fun h ↦ mem_union_right _ (hE h))⟩

lemma IsThreeBlobPacking.mono {A B C : Finset V} {E_AB₁ E_AB₂ E_BC₁ E_BC₂ : Finset (Sym2 V)}
    (hAB : E_AB₁ ⊆ E_AB₂) (hBC : E_BC₁ ⊆ E_BC₂) {w : Finset V → ℝ≥0}
    (hw : IsThreeBlobPacking A B C E_AB₁ E_BC₁ w) :
    IsThreeBlobPacking A B C E_AB₂ E_BC₂ w := by
  refine ⟨fun T hne ↦ ?_, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  obtain ⟨hc, hcase⟩ := hw.1 T hne
  refine ⟨hc, hcase.elim (fun ⟨hs, hcr, he⟩ ↦ Or.inl ⟨hs, hcr, fun e het ↦
      (mem_union.mp (he e het)).elim (fun h ↦ mem_union_left _ h)
        (fun h ↦ mem_union_right _ (hAB h))⟩)
    (fun ⟨hs, hcr, he⟩ ↦ Or.inr ⟨hs, hcr, fun e het ↦
      (mem_union.mp (he e het)).elim (fun h ↦ mem_union_left _ h)
        (fun h ↦ mem_union_right _ (hBC h))⟩)⟩

lemma IsCrossHalfPacking.edgeLoad_outside_eq_zero {A B : Finset V} {E_cross : Finset (Sym2 V)}
    {w : Finset V → ℝ≥0} (hw : IsCrossHalfPacking A B E_cross w)
    {e : Sym2 V} (he : e ∉ intraEdges A ∪ intraEdges B ∪ E_cross) :
    edgeLoad w e = 0 := by
  unfold edgeLoad
  refine Finset.sum_eq_zero fun T hTf ↦ ?_
  by_contra hne
  exact he ((hw.1 T hne).2.2.2 e (mem_filter.mp hTf).2)

lemma IsThreeBlobPacking.edgeLoad_outside_eq_zero {A B C : Finset V} {E_AB E_BC : Finset (Sym2 V)}
    {w : Finset V → ℝ≥0} (hw : IsThreeBlobPacking A B C E_AB E_BC w)
    {e : Sym2 V}
    (he : e ∉ intraEdges A ∪ intraEdges B ∪ intraEdges C ∪ E_AB ∪ E_BC) :
    edgeLoad w e = 0 := by
  unfold edgeLoad
  refine Finset.sum_eq_zero fun T hTf ↦ ?_
  by_contra hne
  have heT := (mem_filter.mp hTf).2
  rcases (hw.1 T hne).2 with ⟨_, _, h1⟩ | ⟨_, _, h2⟩
  · have hm := h1 e heT
    rcases mem_union.mp hm with hAB | hE
    · exact he (mem_union_left _ (mem_union_left _ (mem_union_left _ hAB)))
    · exact he (mem_union_left _ (mem_union_right _ hE))
  · have hm := h2 e heT
    rcases mem_union.mp hm with hBC | hE
    · rcases mem_union.mp hBC with hB | hC
      · exact he (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hB))))
      · exact he (mem_union_left _ (mem_union_left _ (mem_union_right _ hC)))
    · exact he (mem_union_right _ hE)

/-- **Proposition 5.2(a) (`prop:AB` (a), `arXiv:2008.05311` L933–L934 & L1183–L1193, `0` `sorry`s)**:
Complete bipartite `G[A, B]` with $2 \le |A|, |B|$ and $||A| - |B|| \le 2$. -/
theorem prop_AB_complete {A B : Finset V} (hdisj : Disjoint A B)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hAB_diff : A.card ≤ B.card + 2) (hBA_diff : B.card ≤ A.card + 2) :
    ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking A B (crossEdges A B) w := by
  classical
  let α := A.card
  let β := B.card
  let trisL : Finset (Finset V) :=
    (A.powersetCard 2).biUnion (fun P ↦ B.image (fun b ↦ insert b P))
  let trisR : Finset (Finset V) :=
    (B.powersetCard 2).biUnion (fun Q ↦ A.image (fun a ↦ insert a Q))
  have hdisj_LR : Disjoint trisL trisR := by
    rw [Finset.disjoint_left]
    intro T hL hR
    obtain ⟨P, hP, hTb⟩ := mem_biUnion.mp hL
    obtain ⟨b, hbB, rfl⟩ := mem_image.mp hTb
    obtain ⟨Q, hQ, hTa⟩ := mem_biUnion.mp hR
    obtain ⟨a, haA, hEq⟩ := mem_image.mp hTa
    have hPA := (mem_powersetCard.mp hP).1
    have hQB := (mem_powersetCard.mp hQ).1
    have h1 : (insert b P ∩ A).card = 2 := by
      have hEq1 : insert b P ∩ A = P := by
        ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hz, hzA⟩ ↦ hz.resolve_left (fun h ↦ Finset.disjoint_right.mp hdisj hbB (h ▸ hzA)),
          fun hzP ↦ ⟨Or.inr hzP, hPA hzP⟩⟩
      rw [hEq1, (mem_powersetCard.mp hP).2]
    have h2 : (insert a Q ∩ A).card = 1 := by
      have hEq2 : insert a Q ∩ A = {a} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hz, hzA⟩ ↦ hz.resolve_right (fun hzQ ↦ Finset.disjoint_left.mp hdisj hzA (hQB hzQ)),
          fun hza ↦ ⟨Or.inl hza, hza ▸ haA⟩⟩
      rw [hEq2, card_singleton]
    rw [← hEq] at h1; omega
  let pL : ℝ≥0 := 1 / (2 * (β : ℝ≥0))
  let pR : ℝ≥0 := 1 / (2 * (α : ℝ≥0))
  let w : Finset V → ℝ≥0 := fun T ↦
    if T ∈ trisL then pL else if T ∈ trisR then pR else 0
  have hmemL_iff : ∀ {T : Finset V}, T ∈ trisL ↔
      ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ b ∈ B, T = {b, u, v} := by
    intro T; simp only [trisL, mem_biUnion, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨P, ⟨hPA, hc2⟩, b, hbB, rfl⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
      exact ⟨u, hPA (by simp), v, hPA (by simp), huv, b, hbB, rfl⟩
    · rintro ⟨u, huA, v, hvA, huv, b, hbB, rfl⟩
      exact ⟨{u, v}, ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption,
        card_pair huv⟩, b, hbB, rfl⟩
  have hmemR_iff : ∀ {T : Finset V}, T ∈ trisR ↔
      ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ∃ a ∈ A, T = {a, x, y} := by
    intro T; simp only [trisR, mem_biUnion, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨Q, ⟨hQB, hc2⟩, a, haA, rfl⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      exact ⟨x, hQB (by simp), y, hQB (by simp), hxy, a, haA, rfl⟩
    · rintro ⟨x, hxB, y, hyB, hxy, a, haA, rfl⟩
      exact ⟨{x, y}, ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption,
        card_pair hxy⟩, a, haA, rfl⟩
  have hsupp_all : ∀ {T : Finset V}, (T ∈ trisL ∨ T ∈ trisR) →
      T.card = 3 ∧ T ⊆ A ∪ B ∧ IsCrossTriangle A B T ∧
      ∀ e ∈ triangleEdges T, e ∈ intraEdges A ∪ intraEdges B ∪ crossEdges A B := by
    intro T hLR
    rcases hLR with hL | hR
    · obtain ⟨u, huA, v, hvA, huv, b, hbB, rfl⟩ := hmemL_iff.mp hL
      have hbu : b ≠ u := fun h ↦ Finset.disjoint_right.mp hdisj hbB (h ▸ huA)
      have hbv : b ≠ v := fun h ↦ Finset.disjoint_right.mp hdisj hbB (h ▸ hvA)
      have hc3 : ({b, u, v} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hbu, hbv]), card_pair huv]
      refine ⟨hc3, ?_, ⟨⟨u, mem_inter.mpr ⟨by simp, huA⟩⟩, ⟨b, mem_inter.mpr ⟨by simp, hbB⟩⟩⟩, ?_⟩
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_union_right _ hbB
        · exact mem_union_left _ huA
        · exact mem_union_left _ hvA
      · rw [triangleEdges_triple hbu hbv huv]
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact mem_union_right _ ((mem_crossEdges_iff hdisj).mpr (Or.inr ⟨hbB, huA⟩))
        · exact mem_union_right _ ((mem_crossEdges_iff hdisj).mpr (Or.inr ⟨hbB, hvA⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_intraEdges_iff.mpr ⟨huv, huA, hvA⟩))
    · obtain ⟨x, hxB, y, hyB, hxy, a, haA, rfl⟩ := hmemR_iff.mp hR
      have hax : a ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hxB)
      have hay : a ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hyB)
      have hc3 : ({a, x, y} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hax, hay]), card_pair hxy]
      refine ⟨hc3, ?_, ⟨⟨a, mem_inter.mpr ⟨by simp, haA⟩⟩, ⟨x, mem_inter.mpr ⟨by simp, hxB⟩⟩⟩, ?_⟩
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_union_left _ haA
        · exact mem_union_right _ hxB
        · exact mem_union_right _ hyB
      · rw [triangleEdges_triple hax hay hxy]
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact mem_union_right _ ((mem_crossEdges_iff hdisj).mpr (Or.inl ⟨haA, hxB⟩))
        · exact mem_union_right _ ((mem_crossEdges_iff hdisj).mpr (Or.inl ⟨haA, hyB⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_intraEdges_iff.mpr ⟨hxy, hxB, hyB⟩))
  have hload_split : ∀ e : Sym2 V,
      edgeLoad w e =
        ((trisL.filter (fun T ↦ e ∈ triangleEdges T)).card : ℝ≥0) * pL +
        ((trisR.filter (fun T ↦ e ∈ triangleEdges T)).card : ℝ≥0) * pR := by
    intro e
    unfold edgeLoad
    have hw_split : ∀ T : Finset V, w T =
        (if T ∈ trisL then pL else 0) + (if T ∈ trisR then pR else 0) := by
      intro T
      by_cases hL : T ∈ trisL
      · have hnotR : T ∉ trisR := Finset.disjoint_left.mp hdisj_LR hL
        simp [w, hL, hnotR]
      · by_cases hR : T ∈ trisR <;> simp [w, hL, hR]
    simp_rw [hw_split, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hfL : ((Finset.univ : Finset (Finset V)).filter (fun T ↦ e ∈ triangleEdges T)).filter
        (fun T ↦ T ∈ trisL) = trisL.filter (fun T ↦ e ∈ triangleEdges T) := by
      ext T; simp [and_comm]
    have hfR : ((Finset.univ : Finset (Finset V)).filter (fun T ↦ e ∈ triangleEdges T)).filter
        (fun T ↦ T ∈ trisR) = trisR.filter (fun T ↦ e ∈ triangleEdges T) := by
      ext T; simp [and_comm]
    rw [hfL, hfR, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hintra_half : ∀ e ∈ intraEdges A ∪ intraEdges B, edgeLoad w e = 1 / 2 := by
    intro e he
    rw [hload_split]
    rcases mem_union.mp he with heA | heB
    · induction e using Sym2.ind with
      | _ u v =>
        rcases mem_intraEdges_iff.mp heA with ⟨huv, huA, hvA⟩
        have hR0 : (trisR.filter (fun T ↦ s(u, v) ∈ triangleEdges T)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T hTR heT
          obtain ⟨x, hxB, y, hyB, _, a, _, rfl⟩ := hmemR_iff.mp hTR
          have hte := mem_triangleEdges_iff.mp heT
          have hu_eq : u = a := by
            have h := hte.2.1; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj huA hxB)
            · exact False.elim (Finset.disjoint_left.mp hdisj huA hyB)
          have hv_eq : v = a := by
            have h := hte.2.2; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj hvA hxB)
            · exact False.elim (Finset.disjoint_left.mp hdisj hvA hyB)
          exact huv (hu_eq.trans hv_eq.symm)
        have hL_card : (trisL.filter (fun T ↦ s(u, v) ∈ triangleEdges T)).card = β := by
          symm
          refine Finset.card_bij (fun b _ ↦ ({b, u, v} : Finset V)) ?_ ?_ ?_
          · intro b hbB
            exact mem_filter.mpr ⟨hmemL_iff.mpr ⟨u, huA, v, hvA, huv, b, hbB, rfl⟩,
              mem_triangleEdges_iff.mpr ⟨huv, by simp, by simp⟩⟩
          · intro b₁ hb₁ b₂ hb₂ hEq
            have hb₁_in : b₁ ∈ ({b₂, u, v} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at hb₁_in
            rcases hb₁_in with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_right.mp hdisj hb₁ huA)
            · exact False.elim (Finset.disjoint_right.mp hdisj hb₁ hvA)
          · intro T hTf
            obtain ⟨u', hu'A, v', hv'A, huv', b, hbB, rfl⟩ := hmemL_iff.mp (mem_filter.mp hTf).1
            have hte := mem_triangleEdges_iff.mp (mem_filter.mp hTf).2
            refine ⟨b, hbB, Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_⟩
            · simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · simp
              · exact hte.2.1
              · exact hte.2.2
            · have hbu' : b ≠ u' := fun h ↦ Finset.disjoint_right.mp hdisj hbB (h ▸ hu'A)
              have hbv' : b ≠ v' := fun h ↦ Finset.disjoint_right.mp hdisj hbB (h ▸ hv'A)
              have hbu : b ≠ u := fun h ↦ Finset.disjoint_right.mp hdisj hbB (h ▸ huA)
              have hbv : b ≠ v := fun h ↦ Finset.disjoint_right.mp hdisj hbB (h ▸ hvA)
              have hc1 : ({b, u', v'} : Finset V).card = 3 := by
                rw [card_insert_of_notMem (by simp [hbu', hbv']), card_pair huv']
              have hc2 : ({b, u, v} : Finset V).card = 3 := by
                rw [card_insert_of_notMem (by simp [hbu, hbv]), card_pair huv]
              rw [hc1, hc2]
        rw [hR0, hL_card, Nat.cast_zero, zero_mul, add_zero]
        have hβ_ne : (β : ℝ) ≠ 0 := by exact_mod_cast (show β ≠ 0 by omega)
        ext; push_cast [pL]; field_simp
    · induction e using Sym2.ind with
      | _ x y =>
        rcases mem_intraEdges_iff.mp heB with ⟨hxy, hxB, hyB⟩
        have hL0 : (trisL.filter (fun T ↦ s(x, y) ∈ triangleEdges T)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T hTL heT
          obtain ⟨u, huA, v, hvA, _, b, _, rfl⟩ := hmemL_iff.mp hTL
          have hte := mem_triangleEdges_iff.mp heT
          have hx_eq : x = b := by
            have h := hte.2.1; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_right.mp hdisj hxB huA)
            · exact False.elim (Finset.disjoint_right.mp hdisj hxB hvA)
          have hy_eq : y = b := by
            have h := hte.2.2; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_right.mp hdisj hyB huA)
            · exact False.elim (Finset.disjoint_right.mp hdisj hyB hvA)
          exact hxy (hx_eq.trans hy_eq.symm)
        have hR_card : (trisR.filter (fun T ↦ s(x, y) ∈ triangleEdges T)).card = α := by
          symm
          refine Finset.card_bij (fun a _ ↦ ({a, x, y} : Finset V)) ?_ ?_ ?_
          · intro a haA
            exact mem_filter.mpr ⟨hmemR_iff.mpr ⟨x, hxB, y, hyB, hxy, a, haA, rfl⟩,
              mem_triangleEdges_iff.mpr ⟨hxy, by simp, by simp⟩⟩
          · intro a₁ ha₁ a₂ ha₂ hEq
            have ha₁_in : a₁ ∈ ({a₂, x, y} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at ha₁_in
            rcases ha₁_in with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj ha₁ hxB)
            · exact False.elim (Finset.disjoint_left.mp hdisj ha₁ hyB)
          · intro T hTf
            obtain ⟨x', hx'B, y', hy'B, hxy', a, haA, rfl⟩ := hmemR_iff.mp (mem_filter.mp hTf).1
            have hte := mem_triangleEdges_iff.mp (mem_filter.mp hTf).2
            refine ⟨a, haA, Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_⟩
            · simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · simp
              · exact hte.2.1
              · exact hte.2.2
            · have hax' : a ≠ x' := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hx'B)
              have hay' : a ≠ y' := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hy'B)
              have hax : a ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hxB)
              have hay : a ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hyB)
              have hc1 : ({a, x', y'} : Finset V).card = 3 := by
                rw [card_insert_of_notMem (by simp [hax', hay']), card_pair hxy']
              have hc2 : ({a, x, y} : Finset V).card = 3 := by
                rw [card_insert_of_notMem (by simp [hax, hay]), card_pair hxy]
              rw [hc1, hc2]
        rw [hL0, hR_card, Nat.cast_zero, zero_mul, zero_add]
        have hα_ne : (α : ℝ) ≠ 0 := by exact_mod_cast (show α ≠ 0 by omega)
        ext; push_cast [pR]; field_simp
  refine ⟨w, fun T hne ↦ ?_, hintra_half, fun e ↦ ?_⟩
  · apply hsupp_all
    by_contra! hnot
    simp [w, hnot.1, hnot.2] at hne
  · by_cases hmem : e ∈ intraEdges A ∪ intraEdges B ∪ crossEdges A B
    · rcases mem_union.mp hmem with hintra | hcr
      · rw [hintra_half e hintra]; norm_num
      · -- Cross edge `s(a, b)` with `a ∈ A, b ∈ B`: load `≤ (α - 1)/(2β) + (β - 1)/(2α) ≤ 1`!
        induction e using Sym2.ind with
        | _ u v =>
          have hcross_ab : ∀ {a b : V}, a ∈ A → b ∈ B → edgeLoad w s(a, b) ≤ 1 := by
            intro a b haA hbB
            rw [hload_split]
            have hsubL : trisL.filter (fun T ↦ s(a, b) ∈ triangleEdges T) ⊆
                (A.erase a).image (fun a' ↦ ({b, a, a'} : Finset V)) := by
              intro T hTf
              obtain ⟨u', hu'A, v', hv'A, huv', b', hb'B, rfl⟩ := hmemL_iff.mp (mem_filter.mp hTf).1
              have hte := mem_triangleEdges_iff.mp (mem_filter.mp hTf).2
              have hb_eq : b = b' := by
                have h := hte.2.2; simp only [mem_insert, mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · rfl
                · exact False.elim (Finset.disjoint_right.mp hdisj hbB hu'A)
                · exact False.elim (Finset.disjoint_right.mp hdisj hbB hv'A)
              subst hb_eq
              have ha_in : a = u' ∨ a = v' := by
                have h := hte.2.1; simp only [mem_insert, mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · exact False.elim (Finset.disjoint_left.mp hdisj haA hbB)
                · exact Or.inl rfl
                · exact Or.inr rfl
              rcases ha_in with rfl | rfl
              · exact mem_image.mpr ⟨v', mem_erase.mpr ⟨huv'.symm, hv'A⟩, rfl⟩
              · refine mem_image.mpr ⟨u', mem_erase.mpr ⟨huv', hu'A⟩, ?_⟩
                ext z; simp only [mem_insert, mem_singleton]
                exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
                  fun h ↦ by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
            have hsubR : trisR.filter (fun T ↦ s(a, b) ∈ triangleEdges T) ⊆
                (B.erase b).image (fun b' ↦ ({a, b, b'} : Finset V)) := by
              intro T hTf
              obtain ⟨x', hx'B, y', hy'B, hxy', a', ha'A, rfl⟩ := hmemR_iff.mp (mem_filter.mp hTf).1
              have hte := mem_triangleEdges_iff.mp (mem_filter.mp hTf).2
              have ha_eq : a = a' := by
                have h := hte.2.1; simp only [mem_insert, mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · rfl
                · exact False.elim (Finset.disjoint_left.mp hdisj haA hx'B)
                · exact False.elim (Finset.disjoint_left.mp hdisj haA hy'B)
              subst ha_eq
              have hb_in : b = x' ∨ b = y' := by
                have h := hte.2.2; simp only [mem_insert, mem_singleton] at h
                rcases h with rfl | rfl | rfl
                · exact False.elim (Finset.disjoint_right.mp hdisj hbB haA)
                · exact Or.inl rfl
                · exact Or.inr rfl
              rcases hb_in with rfl | rfl
              · exact mem_image.mpr ⟨y', mem_erase.mpr ⟨hxy'.symm, hy'B⟩, rfl⟩
              · refine mem_image.mpr ⟨x', mem_erase.mpr ⟨hxy', hx'B⟩, ?_⟩
                ext z; simp only [mem_insert, mem_singleton]
                exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
                  fun h ↦ by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
            have hL_le : (trisL.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card ≤ α - 1 :=
              (Finset.card_le_card hsubL).trans (Finset.card_image_le.trans (le_of_eq (card_erase_of_mem haA)))
            have hR_le : (trisR.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card ≤ β - 1 :=
              (Finset.card_le_card hsubR).trans (Finset.card_image_le.trans (le_of_eq (card_erase_of_mem hbB)))
            rw [← NNReal.coe_le_coe]; push_cast [pL, pR]
            have hαR : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hA2
            have hβR : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hB2
            have hd1 : (α : ℝ) ≤ (β : ℝ) + 2 := by exact_mod_cast hAB_diff
            have hd2 : (β : ℝ) ≤ (α : ℝ) + 2 := by exact_mod_cast hBA_diff
            have hcL : ((trisL.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card : ℝ) ≤ (α : ℝ) - 1 := by
              have hc : ((trisL.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card : ℝ) ≤
                  ((α - 1 : ℕ) : ℝ) := by exact_mod_cast hL_le
              rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
              exact hc
            have hcR : ((trisR.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card : ℝ) ≤ (β : ℝ) - 1 := by
              have hc : ((trisR.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card : ℝ) ≤
                  ((β - 1 : ℕ) : ℝ) := by exact_mod_cast hR_le
              rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
              exact hc
            have h1 : ((trisL.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card : ℝ) * (1 / (2 * (β : ℝ))) ≤
                ((α : ℝ) - 1) / (2 * (β : ℝ)) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hcL (by positivity)
            have h2 : ((trisR.filter (fun T ↦ s(a, b) ∈ triangleEdges T)).card : ℝ) * (1 / (2 * (α : ℝ))) ≤
                ((β : ℝ) - 1) / (2 * (α : ℝ)) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hcR (by positivity)
            have hsum_le1 : ((α : ℝ) - 1) / (2 * (β : ℝ)) + ((β : ℝ) - 1) / (2 * (α : ℝ)) ≤ 1 := by
              have hpos : (0 : ℝ) < (2 * (β : ℝ)) * (2 * (α : ℝ)) := by positivity
              rw [div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ hpos, one_mul]
              by_cases hdiff2 : β = α + 2 ∨ α = β + 2
              · rcases hdiff2 with hEq | hEq
                · have hEqR : (β : ℝ) = (α : ℝ) + 2 := by exact_mod_cast hEq
                  nlinarith only [hαR, hβR, hEqR]
                · have hEqR : (α : ℝ) = (β : ℝ) + 2 := by exact_mod_cast hEq
                  nlinarith only [hαR, hβR, hEqR]
              · have hd1' : (α : ℝ) ≤ (β : ℝ) + 1 := by exact_mod_cast (show α ≤ β + 1 by omega)
                have hd2' : (β : ℝ) ≤ (α : ℝ) + 1 := by exact_mod_cast (show β ≤ α + 1 by omega)
                have hsq1 : ((α : ℝ) - (β : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hd1', hd2']
                nlinarith only [hαR, hβR, hsq1]
            linarith only [h1, h2, hsum_le1]
          rcases (mem_crossEdges_iff hdisj).mp hcr with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact hcross_ab hu hv
          · rw [Sym2.eq_swap]; exact hcross_ab hv hu
    · have h0 : edgeLoad w e = 0 := by
        unfold edgeLoad
        refine Finset.sum_eq_zero fun T hTf ↦ ?_
        by_contra hne
        have hLR : T ∈ trisL ∨ T ∈ trisR := by
          by_contra! hn; simp [w, hn.1, hn.2] at hne
        exact hmem ((hsupp_all hLR).2.2.2 e (mem_filter.mp hTf).2)
      rw [h0]; exact zero_le

/-- Generalized finite ordered-triple integer table validator for two-blob cross half-packings
(with optional zero-load intra-`B` hole `holeB`) on `Fin α` and `Fin β`
(`0` `Finset` reduction in kernel `decide`!). -/
def validTwoBlobTableGen (α β r : ℕ) (forb : Fin α → Fin β → Bool)
    (holeB : Fin β → Fin β → Bool)
    (wL : Fin α → Fin α → Fin β → ℕ) (wR : Fin α → Fin β → Fin β → ℕ) : Bool :=
  (1 ≤ r) &&
  (List.finRange α).all (fun i₁ ↦ (List.finRange α).all (fun i₂ ↦ (List.finRange β).all (fun j ↦
    (wL i₁ i₂ j == 0) || (decide (i₁ < i₂) && !forb i₁ j && !forb i₂ j)))) &&
  (List.finRange α).all (fun i ↦ (List.finRange β).all (fun j₁ ↦ (List.finRange β).all (fun j₂ ↦
    (wR i j₁ j₂ == 0) || (decide (j₁ < j₂) && !forb i j₁ && !forb i j₂)))) &&
  (List.finRange α).all (fun i₁ ↦ (List.finRange α).all (fun i₂ ↦
    !decide (i₁ < i₂) || (((List.finRange β).map (fun j ↦ wL i₁ i₂ j)).sum == r))) &&
  (List.finRange β).all (fun j₁ ↦ (List.finRange β).all (fun j₂ ↦
    !decide (j₁ < j₂) ||
      (((List.finRange α).map (fun i ↦ wR i j₁ j₂)).sum == if holeB j₁ j₂ then 0 else r))) &&
  (List.finRange α).all (fun i ↦ (List.finRange β).all (fun j ↦
    forb i j ||
    decide (((List.finRange α).map (fun i' ↦ wL i i' j + wL i' i j)).sum +
      ((List.finRange β).map (fun j' ↦ wR i j j' + wR i j' j)).sum ≤ 2 * r)))

def validTwoBlobTable (α β r : ℕ) (forb : Fin α → Fin β → Bool)
    (wL : Fin α → Fin α → Fin β → ℕ) (wR : Fin α → Fin β → Fin β → ℕ) : Bool :=
  validTwoBlobTableGen α β r forb (fun _ _ ↦ false) wL wR

private lemma list_finRange_map_sum_eq_univ_sum {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i :=
  (Fin.sum_univ_def f).symm

/-- Polymorphic transport lemma turning any `validTwoBlobTableGen α β r forb holeB wL wR = true`
into a cross-triangle fractional packing with load `1/2` on `intraEdges A`, load `0` (if `holeB`)
or `1/2` (if `!holeB`) on `intraEdges B`, and load `≤ 1` everywhere! -/
lemma isCrossHolePacking_of_validTwoBlobTableGen
    {A B : Finset V} (hdisj : Disjoint A B) {E_cross : Finset (Sym2 V)}
    {α β r : ℕ} {forb : Fin α → Fin β → Bool} {holeB : Fin β → Fin β → Bool}
    {wL : Fin α → Fin α → Fin β → ℕ} {wR : Fin α → Fin β → Fin β → ℕ}
    (hvalid : validTwoBlobTableGen α β r forb holeB wL wR = true)
    (eA : Fin α ≃ {v : V // v ∈ A}) (eB : Fin β ≃ {v : V // v ∈ B})
    (hallow : ∀ (i : Fin α) (j : Fin β), forb i j = false →
      s((eA i : V), (eB j : V)) ∈ E_cross) :
    ∃ w : Finset V → ℝ≥0,
      (∀ T : Finset V, w T ≠ 0 →
        T.card = 3 ∧ T ⊆ A ∪ B ∧ IsCrossTriangle A B T ∧
        ∀ e ∈ triangleEdges T, e ∈ intraEdges A ∪ intraEdges B ∪ E_cross) ∧
      (∀ e ∈ intraEdges A, edgeLoad w e = 1 / 2) ∧
      (∀ (j₁ j₂ : Fin β), j₁ < j₂ →
        edgeLoad w s((eB j₁ : V), (eB j₂ : V)) = if holeB j₁ j₂ then 0 else 1 / 2) ∧
      (∀ e : Sym2 V, edgeLoad w e ≤ 1) := by
  classical
  simp only [validTwoBlobTableGen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, forall_true_left] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨hr1, hwL_ok⟩, hwR_ok⟩, hsumA⟩, hsumB⟩, hcross_le⟩
  let embA (i : Fin α) : V := (eA i : V)
  let embB (j : Fin β) : V := (eB j : V)
  have hinjA : Function.Injective embA := fun i₁ i₂ h ↦ eA.injective (Subtype.ext h)
  have hinjB : Function.Injective embB := fun j₁ j₂ h ↦ eB.injective (Subtype.ext h)
  have hAB_ne : ∀ (i : Fin α) (j : Fin β), embA i ≠ embB j := fun i j h ↦ by
    have h' : (eA i : V) = (eB j : V) := h
    exact Finset.disjoint_left.mp hdisj (eA i).2 (h' ▸ (eB j).2)
  let mkL (p : Fin α × Fin α × Fin β) : Finset V := {embB p.2.2, embA p.1, embA p.2.1}
  let mkR (q : Fin α × Fin β × Fin β) : Finset V := {embA q.1, embB q.2.1, embB q.2.2}
  let w (T : Finset V) : ℝ≥0 :=
    ((∑ p : Fin α × Fin α × Fin β, if T = mkL p then wL p.1 p.2.1 p.2.2 else 0) +
     (∑ q : Fin α × Fin β × Fin β, if T = mkR q then wR q.1 q.2.1 q.2.2 else 0) : ℕ) /
      ((2 * r : ℕ) : ℝ≥0)
  have hmkL_prop : ∀ {i₁ i₂ : Fin α} {j : Fin β}, wL i₁ i₂ j ≠ 0 →
      i₁ < i₂ ∧ forb i₁ j = false ∧ forb i₂ j = false ∧
      (mkL (i₁, i₂, j)).card = 3 ∧ mkL (i₁, i₂, j) ⊆ A ∪ B ∧
      IsCrossTriangle A B (mkL (i₁, i₂, j)) ∧
      triangleEdges (mkL (i₁, i₂, j)) =
        {s(embB j, embA i₁), s(embB j, embA i₂), s(embA i₁, embA i₂)} ∧
      ∀ e ∈ triangleEdges (mkL (i₁, i₂, j)), e ∈ intraEdges A ∪ intraEdges B ∪ E_cross := by
    intro i₁ i₂ j hne
    have hok := (hwL_ok i₁ i₂ j).resolve_left hne
    have hij_ne : embA i₁ ≠ embA i₂ := hinjA.ne (ne_of_lt hok.1.1)
    have hte_eq := triangleEdges_triple (hAB_ne i₁ j).symm (hAB_ne i₂ j).symm hij_ne
    have hc3 : (mkL (i₁, i₂, j)).card = 3 := by
      dsimp only [mkL]
      rw [card_insert_of_notMem (by simp [(hAB_ne i₁ j).symm, (hAB_ne i₂ j).symm]), card_pair hij_ne]
    refine ⟨hok.1.1, hok.1.2, hok.2, hc3, ?_,
      ⟨⟨embA i₁, mem_inter.mpr ⟨by simp [mkL], (eA i₁).2⟩⟩,
       ⟨embB j, mem_inter.mpr ⟨by simp [mkL], (eB j).2⟩⟩⟩, hte_eq, ?_⟩
    · intro z hz; simp only [mkL, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_union_right _ (eB j).2
      · exact mem_union_left _ (eA i₁).2
      · exact mem_union_left _ (eA i₂).2
    · rw [hte_eq]; intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [Sym2.eq_swap]; exact mem_union_right _ (hallow i₁ j hok.1.2)
      · rw [Sym2.eq_swap]; exact mem_union_right _ (hallow i₂ j hok.2)
      · exact mem_union_left _ (mem_union_left _ (mem_intraEdges_iff.mpr ⟨hij_ne, (eA i₁).2, (eA i₂).2⟩))
  have hmkR_prop : ∀ {i : Fin α} {j₁ j₂ : Fin β}, wR i j₁ j₂ ≠ 0 →
      j₁ < j₂ ∧ forb i j₁ = false ∧ forb i j₂ = false ∧
      (mkR (i, j₁, j₂)).card = 3 ∧ mkR (i, j₁, j₂) ⊆ A ∪ B ∧
      IsCrossTriangle A B (mkR (i, j₁, j₂)) ∧
      triangleEdges (mkR (i, j₁, j₂)) =
        {s(embA i, embB j₁), s(embA i, embB j₂), s(embB j₁, embB j₂)} ∧
      ∀ e ∈ triangleEdges (mkR (i, j₁, j₂)), e ∈ intraEdges A ∪ intraEdges B ∪ E_cross := by
    intro i j₁ j₂ hne
    have hok := (hwR_ok i j₁ j₂).resolve_left hne
    have hjj_ne : embB j₁ ≠ embB j₂ := hinjB.ne (ne_of_lt hok.1.1)
    have hte_eq := triangleEdges_triple (hAB_ne i j₁) (hAB_ne i j₂) hjj_ne
    have hc3 : (mkR (i, j₁, j₂)).card = 3 := by
      dsimp only [mkR]
      rw [card_insert_of_notMem (by simp [hAB_ne i j₁, hAB_ne i j₂]), card_pair hjj_ne]
    refine ⟨hok.1.1, hok.1.2, hok.2, hc3, ?_,
      ⟨⟨embA i, mem_inter.mpr ⟨by simp [mkR], (eA i).2⟩⟩,
       ⟨embB j₁, mem_inter.mpr ⟨by simp [mkR], (eB j₁).2⟩⟩⟩, hte_eq, ?_⟩
    · intro z hz; simp only [mkR, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_union_left _ (eA i).2
      · exact mem_union_right _ (eB j₁).2
      · exact mem_union_right _ (eB j₂).2
    · rw [hte_eq]; intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact mem_union_right _ (hallow i j₁ hok.1.2)
      · exact mem_union_right _ (hallow i j₂ hok.2)
      · exact mem_union_left _ (mem_union_right _ (mem_intraEdges_iff.mpr ⟨hjj_ne, (eB j₁).2, (eB j₂).2⟩))
  have hload_nat : ∀ e : Sym2 V,
      edgeLoad w e =
        (((∑ p : Fin α × Fin α × Fin β,
            if e ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) +
          (∑ q : Fin α × Fin β × Fin β,
            if e ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) : ℕ) : ℝ≥0) /
          ((2 * r : ℕ) : ℝ≥0) := by
    intro e
    unfold edgeLoad w
    rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_add_distrib]
    congr 2
    congr 1
    · have hdistL : ∀ T : Finset V,
          (if e ∈ triangleEdges T then
            ∑ p : Fin α × Fin α × Fin β, if T = mkL p then wL p.1 p.2.1 p.2.2 else 0 else 0) =
          ∑ p : Fin α × Fin α × Fin β,
            if T = mkL p then (if e ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) else 0 := by
        intro T
        by_cases heT : e ∈ triangleEdges T
        · simp only [heT, ↓reduceIte]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hTp : T = mkL p
          · subst hTp; simp [heT]
          · simp [hTp]
        · simp only [heT, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases hTp : T = mkL p
          · subst hTp; simp [heT]
          · simp [hTp]
      simp_rw [Finset.sum_filter, hdistL]
      rw [Finset.sum_comm]
      simp
    · have hdistR : ∀ T : Finset V,
          (if e ∈ triangleEdges T then
            ∑ q : Fin α × Fin β × Fin β, if T = mkR q then wR q.1 q.2.1 q.2.2 else 0 else 0) =
          ∑ q : Fin α × Fin β × Fin β,
            if T = mkR q then (if e ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) else 0 := by
        intro T
        by_cases heT : e ∈ triangleEdges T
        · simp only [heT, ↓reduceIte]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hTq : T = mkR q
          · subst hTq; simp [heT]
          · simp [hTq]
        · simp only [heT, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun q _ ↦ ?_
          by_cases hTq : T = mkR q
          · subst hTq; simp [heT]
          · simp [hTq]
      simp_rw [Finset.sum_filter, hdistR]
      rw [Finset.sum_comm]
      simp
  have hintraA : ∀ e ∈ intraEdges A, edgeLoad w e = 1 / 2 := by
    intro e heA
    rw [hload_nat]
    induction e using Sym2.ind with
    | _ u v =>
      rcases mem_intraEdges_iff.mp heA with ⟨huv, huA, hvA⟩
      let a₁ := eA.symm ⟨u, huA⟩
      let a₂ := eA.symm ⟨v, hvA⟩
      have ha₁_eq : embA a₁ = u := congrArg Subtype.val (eA.apply_symm_apply _)
      have ha₂_eq : embA a₂ = v := congrArg Subtype.val (eA.apply_symm_apply _)
      have ha_ne : a₁ ≠ a₂ := fun h ↦ huv (by rw [← ha₁_eq, ← ha₂_eq, h])
      let i_min := min a₁ a₂
      let i_max := max a₁ a₂
      have hlt_mm : i_min < i_max := by
        rcases lt_or_gt_of_ne ha_ne with h | h <;> simp [i_min, i_max, le_of_lt h, h]
      have hsym_mm : s(embA i_min, embA i_max) = s(u, v) := by
        rcases lt_or_gt_of_ne ha_ne with h | h
        · simp [i_min, i_max, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), ha₁_eq, ha₂_eq]
        · simp [i_min, i_max, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), ha₁_eq, ha₂_eq,
            Sym2.eq_swap]
      have hR0 : (∑ q : Fin α × Fin β × Fin β,
          if s(u, v) ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun ⟨i, j₁, j₂⟩ _ ↦ ?_
        have hnot : s(u, v) ∉ triangleEdges (mkR (i, j₁, j₂)) := by
          intro heT
          have hte := mem_triangleEdges_iff.mp heT
          have hu_eq : u = embA i := by
            have h := hte.2.1; simp only [mkR, mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj huA (eB j₁).2)
            · exact False.elim (Finset.disjoint_left.mp hdisj huA (eB j₂).2)
          have hv_eq : v = embA i := by
            have h := hte.2.2; simp only [mkR, mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj hvA (eB j₁).2)
            · exact False.elim (Finset.disjoint_left.mp hdisj hvA (eB j₂).2)
          exact huv (hu_eq.trans hv_eq.symm)
        simp [hnot]
      have hL_sum : (∑ p : Fin α × Fin α × Fin β,
          if s(u, v) ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) = r := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        have hsingle : ∀ (i₁ i₂ : Fin α) (j : Fin β),
            (if s(u, v) ∈ triangleEdges (mkL (i₁, i₂, j)) then wL i₁ i₂ j else 0) =
              if i₁ = i_min then (if i₂ = i_max then wL i_min i_max j else 0) else 0 := by
          intro i₁ i₂ j
          by_cases hw0 : wL i₁ i₂ j = 0
          · by_cases h1 : i₁ = i_min
            · subst h1
              by_cases h2 : i₂ = i_max
              · subst h2; simp [hw0]
              · simp [hw0, h2]
            · simp [hw0, h1]
          · have hp := hmkL_prop hw0
            by_cases h12 : i₁ = i_min ∧ i₂ = i_max
            · rcases h12 with ⟨h1, h2⟩
              subst h1 h2
              have hmem : s(u, v) ∈ triangleEdges (mkL (i_min, i_max, j)) := by
                rw [hp.2.2.2.2.2.2.1, ← hsym_mm]; simp
              simp [hmem]
            · have hnot : s(u, v) ∉ triangleEdges (mkL (i₁, i₂, j)) := by
                intro heT
                have hte := mem_triangleEdges_iff.mp heT
                have ha₁_in : a₁ = i₁ ∨ a₁ = i₂ := by
                  have h := hte.2.1; rw [← ha₁_eq] at h
                  simp only [mkL, mem_insert, mem_singleton] at h
                  rcases h with h | h | h
                  · exact False.elim (hAB_ne a₁ j h)
                  · exact Or.inl (hinjA h)
                  · exact Or.inr (hinjA h)
                have ha₂_in : a₂ = i₁ ∨ a₂ = i₂ := by
                  have h := hte.2.2; rw [← ha₂_eq] at h
                  simp only [mkL, mem_insert, mem_singleton] at h
                  rcases h with h | h | h
                  · exact False.elim (hAB_ne a₂ j h)
                  · exact Or.inl (hinjA h)
                  · exact Or.inr (hinjA h)
                rcases ha₁_in with rfl | rfl <;> rcases ha₂_in with h2 | h2
                · exact ha_ne h2.symm
                · subst h2
                  exact h12 ⟨(min_eq_left (le_of_lt hp.1)).symm, (max_eq_right (le_of_lt hp.1)).symm⟩
                · subst h2
                  exact h12 ⟨(min_eq_right (le_of_lt hp.1)).symm, (max_eq_left (le_of_lt hp.1)).symm⟩
                · exact ha_ne h2.symm
              by_cases h1 : i₁ = i_min
              · have h2 : i₂ ≠ i_max := fun h ↦ h12 ⟨h1, h⟩
                subst h1; simp [hnot, h2]
              · simp [hnot, h1]
        simp_rw [hsingle]
        rw [Finset.sum_eq_single i_min
          (fun i₁ _ hi₁ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi₁])
          (fun h ↦ False.elim (h (mem_univ _)))]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i_max
          (fun i₂ _ hi₂ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi₂])
          (fun h ↦ False.elim (h (mem_univ _)))]
        simp only [↓reduceIte, ← list_finRange_map_sum_eq_univ_sum]
        exact (hsumA i_min i_max).resolve_left (not_not.mpr hlt_mm)
      rw [hL_sum, hR0, add_zero]
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      ext; push_cast; field_simp
  have hintraB : ∀ (j₁ j₂ : Fin β), j₁ < j₂ →
      edgeLoad w s(embB j₁, embB j₂) = if holeB j₁ j₂ then 0 else 1 / 2 := by
    intro j_min j_max hlt_mm
    rw [hload_nat]
    have hxy : embB j_min ≠ embB j_max := hinjB.ne (ne_of_lt hlt_mm)
    have hL0 : (∑ p : Fin α × Fin α × Fin β,
        if s(embB j_min, embB j_max) ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun ⟨i₁, i₂, j⟩ _ ↦ ?_
      have hnot : s(embB j_min, embB j_max) ∉ triangleEdges (mkL (i₁, i₂, j)) := by
        intro heT
        have hte := mem_triangleEdges_iff.mp heT
        have hx_eq : embB j_min = embB j := by
          have h := hte.2.1; simp only [mkL, mem_insert, mem_singleton] at h
          rcases h with h | h | h
          · exact h
          · exact False.elim (hAB_ne i₁ j_min h.symm)
          · exact False.elim (hAB_ne i₂ j_min h.symm)
        have hy_eq : embB j_max = embB j := by
          have h := hte.2.2; simp only [mkL, mem_insert, mem_singleton] at h
          rcases h with h | h | h
          · exact h
          · exact False.elim (hAB_ne i₁ j_max h.symm)
          · exact False.elim (hAB_ne i₂ j_max h.symm)
        exact hxy (hx_eq.trans hy_eq.symm)
      simp [hnot]
    have hR_sum : (∑ q : Fin α × Fin β × Fin β,
        if s(embB j_min, embB j_max) ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) =
        if holeB j_min j_max then 0 else r := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hpt : ∀ i : Fin α,
          (∑ j₁ : Fin β, ∑ j₂ : Fin β,
            if s(embB j_min, embB j_max) ∈ triangleEdges (mkR (i, j₁, j₂)) then wR i j₁ j₂ else 0) =
          wR i j_min j_max := by
        intro i
        have hsingle : ∀ (j₁ j₂ : Fin β),
            (if s(embB j_min, embB j_max) ∈ triangleEdges (mkR (i, j₁, j₂)) then wR i j₁ j₂ else 0) =
              if j₁ = j_min then (if j₂ = j_max then wR i j_min j_max else 0) else 0 := by
          intro j₁ j₂
          by_cases hw0 : wR i j₁ j₂ = 0
          · by_cases h1 : j₁ = j_min
            · subst h1
              by_cases h2 : j₂ = j_max
              · subst h2; simp [hw0]
              · simp [hw0, h2]
            · simp [hw0, h1]
          · have hq := hmkR_prop hw0
            by_cases h12 : j₁ = j_min ∧ j₂ = j_max
            · rcases h12 with ⟨h1, h2⟩
              subst h1 h2
              have hmem : s(embB j₁, embB j₂) ∈ triangleEdges (mkR (i, j₁, j₂)) := by
                rw [hq.2.2.2.2.2.2.1]; simp
              simp [hmem]
            · have hnot : s(embB j_min, embB j_max) ∉ triangleEdges (mkR (i, j₁, j₂)) := by
                intro heT
                have hte := mem_triangleEdges_iff.mp heT
                have hb₁_in : j_min = j₁ ∨ j_min = j₂ := by
                  have h := hte.2.1; simp only [mkR, mem_insert, mem_singleton] at h
                  rcases h with h | h | h
                  · exact False.elim (hAB_ne i j_min h.symm)
                  · exact Or.inl (hinjB h)
                  · exact Or.inr (hinjB h)
                have hb₂_in : j_max = j₁ ∨ j_max = j₂ := by
                  have h := hte.2.2; simp only [mkR, mem_insert, mem_singleton] at h
                  rcases h with h | h | h
                  · exact False.elim (hAB_ne i j_max h.symm)
                  · exact Or.inl (hinjB h)
                  · exact Or.inr (hinjB h)
                rcases hb₁_in with h1 | h1 <;> rcases hb₂_in with h2 | h2
                · exact (ne_of_lt hlt_mm) (h1.trans h2.symm)
                · exact h12 ⟨h1.symm, h2.symm⟩
                · subst h1 h2; exact lt_irrefl _ (lt_trans hlt_mm hq.1)
                · exact (ne_of_lt hlt_mm) (h1.trans h2.symm)
              by_cases h1 : j₁ = j_min
              · have h2 : j₂ ≠ j_max := fun h ↦ h12 ⟨h1, h⟩
                subst h1; simp [hnot, h2]
              · simp [hnot, h1]
        simp_rw [hsingle]
        rw [Finset.sum_eq_single j_min
          (fun j₁ _ hj₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj₁])
          (fun h ↦ False.elim (h (mem_univ _)))]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single j_max
          (fun j₂ _ hj₂ ↦ by simp [hj₂])
          (fun h ↦ False.elim (h (mem_univ _)))]
        simp
      simp_rw [hpt, ← list_finRange_map_sum_eq_univ_sum]
      exact (hsumB j_min j_max).resolve_left (not_not.mpr hlt_mm)
    rw [hL0, zero_add, hR_sum]
    by_cases hh : holeB j_min j_max
    · simp [hh]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      ext; push_cast; field_simp
  refine ⟨w, fun T hne ↦ ?_, hintraA, hintraB, fun e ↦ ?_⟩
  · have hnum_ne :
        (∑ p : Fin α × Fin α × Fin β, if T = mkL p then wL p.1 p.2.1 p.2.2 else 0) +
        (∑ q : Fin α × Fin β × Fin β, if T = mkR q then wR q.1 q.2.1 q.2.2 else 0) ≠ 0 := by
      intro h0
      have hw0 : w T = 0 := by dsimp only [w]; rw [h0]; simp
      exact hne hw0
    by_cases h1 : (∑ p : Fin α × Fin α × Fin β, if T = mkL p then wL p.1 p.2.1 p.2.2 else 0) ≠ 0
    · obtain ⟨⟨i₁, i₂, j⟩, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      by_cases hT : T = mkL (i₁, i₂, j)
      · subst hT; simp only [↓reduceIte] at hp_ne
        have hp := hmkL_prop hp_ne
        exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
      · simp [hT] at hp_ne
    · simp only [not_not] at h1; rw [h1, zero_add] at hnum_ne
      obtain ⟨⟨i, j₁, j₂⟩, _, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum_ne
      by_cases hT : T = mkR (i, j₁, j₂)
      · subst hT; simp only [↓reduceIte] at hq_ne
        have hq := hmkR_prop hq_ne
        exact ⟨hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩
      · simp [hT] at hq_ne
  · -- Upper bound `edgeLoad w e ≤ 1` for every `e : Sym2 V`!
    by_cases hmem : e ∈ intraEdges A ∪ intraEdges B ∪ E_cross
    · by_cases hintra : e ∈ intraEdges A ∪ intraEdges B
      · rcases mem_union.mp hintra with heA | heB
        · rw [hintraA e heA]; norm_num
        · induction e using Sym2.ind with
          | _ x y =>
            rcases mem_intraEdges_iff.mp heB with ⟨hxy, hxB, hyB⟩
            let b₁ := eB.symm ⟨x, hxB⟩
            let b₂ := eB.symm ⟨y, hyB⟩
            have hb₁_eq : embB b₁ = x := congrArg Subtype.val (eB.apply_symm_apply _)
            have hb₂_eq : embB b₂ = y := congrArg Subtype.val (eB.apply_symm_apply _)
            have hb_ne : b₁ ≠ b₂ := fun h ↦ hxy (by rw [← hb₁_eq, ← hb₂_eq, h])
            rcases lt_or_gt_of_ne hb_ne with hlt | hgt
            · rw [← hb₁_eq, ← hb₂_eq, hintraB b₁ b₂ hlt]; split_ifs <;> norm_num
            · rw [Sym2.eq_swap, ← hb₂_eq, ← hb₁_eq, hintraB b₂ b₁ hgt]; split_ifs <;> norm_num
      · -- `e ∈ E_cross`: if `e ∉ crossEdges A B`, sum is 0; if `e = s(embA i, embB j)`, use `hcross_le`!
        have hr2_pos : (0 : ℝ≥0) < ((2 * r : ℕ) : ℝ≥0) := by exact_mod_cast (show 0 < 2 * r by omega)
        rw [hload_nat, div_le_iff₀ hr2_pos, one_mul]
        exact_mod_cast (show
          (∑ p : Fin α × Fin α × Fin β, if e ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) +
          (∑ q : Fin α × Fin β × Fin β, if e ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) ≤
            2 * r by
          by_cases hcrAB : e ∈ crossEdges A B
          · induction e using Sym2.ind with
            | _ u v =>
              have hcross_ij : ∀ (i₀ : Fin α) (j₀ : Fin β),
                  (∑ p : Fin α × Fin α × Fin β,
                    if s(embA i₀, embB j₀) ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) +
                  (∑ q : Fin α × Fin β × Fin β,
                    if s(embA i₀, embB j₀) ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) ≤
                    2 * r := by
                intro i₀ j₀
                by_cases hf : forb i₀ j₀ = true
                · have hL0 : (∑ p : Fin α × Fin α × Fin β,
                      if s(embA i₀, embB j₀) ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) = 0 := by
                    refine Finset.sum_eq_zero fun ⟨i₁, i₂, j⟩ _ ↦ ?_
                    by_cases hw0 : wL i₁ i₂ j = 0
                    · simp [hw0]
                    · have hp := hmkL_prop hw0
                      have hnot : s(embA i₀, embB j₀) ∉ triangleEdges (mkL (i₁, i₂, j)) := by
                        rw [hp.2.2.2.2.2.2.1]; simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                        refine ⟨⟨fun h ↦ hAB_ne i₀ j h.1, fun h ↦ by
                            have hi := hinjA h.1; have hj := hinjB h.2; subst hi hj
                            rw [hf] at hp; exact Bool.false_ne_true hp.2.1.symm⟩,
                          ⟨fun h ↦ hAB_ne i₀ j h.1, fun h ↦ by
                            have hi := hinjA h.1; have hj := hinjB h.2; subst hi hj
                            rw [hf] at hp; exact Bool.false_ne_true hp.2.2.1.symm⟩,
                          ⟨fun h ↦ hAB_ne i₂ j₀ h.2.symm, fun h ↦ hAB_ne i₁ j₀ h.2.symm⟩⟩
                      simp [hnot]
                  have hR0 : (∑ q : Fin α × Fin β × Fin β,
                      if s(embA i₀, embB j₀) ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) = 0 := by
                    refine Finset.sum_eq_zero fun ⟨i, j₁, j₂⟩ _ ↦ ?_
                    by_cases hw0 : wR i j₁ j₂ = 0
                    · simp [hw0]
                    · have hq := hmkR_prop hw0
                      have hnot : s(embA i₀, embB j₀) ∉ triangleEdges (mkR (i, j₁, j₂)) := by
                        rw [hq.2.2.2.2.2.2.1]; simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                        refine ⟨⟨fun h ↦ by
                            have hi := hinjA h.1; have hj := hinjB h.2; subst hi hj
                            rw [hf] at hq; exact Bool.false_ne_true hq.2.1.symm,
                            fun h ↦ hAB_ne i₀ j₁ h.1⟩,
                          ⟨fun h ↦ by
                            have hi := hinjA h.1; have hj := hinjB h.2; subst hi hj
                            rw [hf] at hq; exact Bool.false_ne_true hq.2.2.1.symm,
                            fun h ↦ hAB_ne i₀ j₂ h.1⟩,
                          ⟨fun h ↦ hAB_ne i₀ j₁ h.1, fun h ↦ hAB_ne i₀ j₂ h.1⟩⟩
                      simp [hnot]
                  omega
                · have hbound := (hcross_le i₀ j₀).resolve_left hf
                  rw [list_finRange_map_sum_eq_univ_sum, list_finRange_map_sum_eq_univ_sum] at hbound
                  have hle1 : (∑ p : Fin α × Fin α × Fin β,
                      if s(embA i₀, embB j₀) ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) ≤
                      ∑ i' : Fin α, (wL i₀ i' j₀ + wL i' i₀ j₀) := by
                    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
                    have hinner : ∀ i₁ : Fin α,
                        (∑ i₂ : Fin α, ∑ j : Fin β,
                          if s(embA i₀, embB j₀) ∈ triangleEdges (mkL (i₁, i₂, j)) then wL i₁ i₂ j else 0) ≤
                        (if i₁ = i₀ then ∑ i' : Fin α, wL i₀ i' j₀ else wL i₁ i₀ j₀) := by
                      intro i₁
                      by_cases hi1 : i₁ = i₀
                      · subst hi1; simp only [↓reduceIte]
                        refine Finset.sum_le_sum fun i₂ _ ↦ ?_
                        have hpt : ∀ j : Fin β,
                            (if s(embA i₁, embB j₀) ∈ triangleEdges (mkL (i₁, i₂, j)) then wL i₁ i₂ j else 0) ≤
                            if j = j₀ then wL i₁ i₂ j₀ else 0 := by
                          intro j
                          by_cases hj : j = j₀
                          · subst hj; split_ifs <;> omega
                          · by_cases hw0 : wL i₁ i₂ j = 0
                            · simp [hw0, hj]
                            · have hp := hmkL_prop hw0
                              have hnot : s(embA i₁, embB j₀) ∉ triangleEdges (mkL (i₁, i₂, j)) := by
                                rw [hp.2.2.2.2.2.2.1]; simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                                refine ⟨⟨fun h ↦ hAB_ne i₁ j h.1, fun h ↦ hj (hinjB h.2).symm⟩,
                                  ⟨fun h ↦ hAB_ne i₁ j h.1, fun h ↦ hj (hinjB h.2).symm⟩,
                                  ⟨fun h ↦ hAB_ne i₂ j₀ h.2.symm, fun h ↦ hAB_ne i₁ j₀ h.2.symm⟩⟩
                              simp [hnot, hj]
                        exact (Finset.sum_le_sum fun j _ ↦ hpt j).trans (by simp)
                      · simp only [hi1, ↓reduceIte]
                        have hpt : ∀ (i₂ : Fin α) (j : Fin β),
                            (if s(embA i₀, embB j₀) ∈ triangleEdges (mkL (i₁, i₂, j)) then wL i₁ i₂ j else 0) ≤
                            if i₂ = i₀ ∧ j = j₀ then wL i₁ i₀ j₀ else 0 := by
                          intro i₂ j
                          by_cases heq : i₂ = i₀ ∧ j = j₀
                          · rcases heq with ⟨rfl, rfl⟩; split_ifs <;> omega
                          · by_cases hw0 : wL i₁ i₂ j = 0
                            · simp [hw0, heq]
                            · have hp := hmkL_prop hw0
                              have hnot : s(embA i₀, embB j₀) ∉ triangleEdges (mkL (i₁, i₂, j)) := by
                                rw [hp.2.2.2.2.2.2.1]; simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                                refine ⟨⟨fun h ↦ hAB_ne i₀ j h.1, fun h ↦ hi1 (hinjA h.1).symm⟩,
                                  ⟨fun h ↦ hAB_ne i₀ j h.1,
                                    fun h ↦ heq ⟨(hinjA h.1).symm, (hinjB h.2).symm⟩⟩,
                                  ⟨fun h ↦ hAB_ne i₂ j₀ h.2.symm, fun h ↦ hAB_ne i₁ j₀ h.2.symm⟩⟩
                              simp [hnot, heq]
                        refine (Finset.sum_le_sum fun i₂ _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i₂ j).trans ?_
                        simp_rw [ite_and]; simp
                    refine (Finset.sum_le_sum fun i₁ _ ↦ hinner i₁).trans ?_
                    rw [Finset.sum_add_distrib]
                    have hsplit : ∑ x : Fin α, (if x = i₀ then ∑ i' : Fin α, wL i₀ i' j₀ else wL x i₀ j₀) =
                        (∑ i' : Fin α, wL i₀ i' j₀) + ∑ x ∈ Finset.univ.erase i₀, wL x i₀ j₀ := by
                      rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
                      simp only [↓reduceIte]
                      congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
                      simp [(mem_erase.mp hx).1]
                    rw [hsplit]
                    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (erase_subset _ _)) _
                  have hle2 : (∑ q : Fin α × Fin β × Fin β,
                      if s(embA i₀, embB j₀) ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) ≤
                      ∑ j' : Fin β, (wR i₀ j₀ j' + wR i₀ j' j₀) := by
                    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
                    have honly_i : ∀ i : Fin α, i ≠ i₀ →
                        (∑ j₁ : Fin β, ∑ j₂ : Fin β,
                          if s(embA i₀, embB j₀) ∈ triangleEdges (mkR (i, j₁, j₂)) then wR i j₁ j₂ else 0) = 0 := by
                      intro i hi
                      refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
                      by_cases hw0 : wR i j₁ j₂ = 0
                      · simp [hw0]
                      · have hq := hmkR_prop hw0
                        have hnot : s(embA i₀, embB j₀) ∉ triangleEdges (mkR (i, j₁, j₂)) := by
                          rw [hq.2.2.2.2.2.2.1]; simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                          refine ⟨⟨fun h ↦ hi (hinjA h.1).symm, fun h ↦ hAB_ne i₀ j₁ h.1⟩,
                            ⟨fun h ↦ hi (hinjA h.1).symm, fun h ↦ hAB_ne i₀ j₂ h.1⟩,
                            ⟨fun h ↦ hAB_ne i₀ j₁ h.1, fun h ↦ hAB_ne i₀ j₂ h.1⟩⟩
                        simp [hnot]
                    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ honly_i i hi) (fun h ↦ False.elim (h (mem_univ _)))]
                    have hinner : ∀ j₁ : Fin β,
                        (∑ j₂ : Fin β,
                          if s(embA i₀, embB j₀) ∈ triangleEdges (mkR (i₀, j₁, j₂)) then wR i₀ j₁ j₂ else 0) ≤
                        (if j₁ = j₀ then ∑ j' : Fin β, wR i₀ j₀ j' else wR i₀ j₁ j₀) := by
                      intro j₁
                      by_cases hj1 : j₁ = j₀
                      · subst hj1; simp only [↓reduceIte]
                        refine Finset.sum_le_sum fun j₂ _ ↦ ?_
                        split_ifs <;> omega
                      · simp only [hj1, ↓reduceIte]
                        have hpt : ∀ j₂ : Fin β,
                            (if s(embA i₀, embB j₀) ∈ triangleEdges (mkR (i₀, j₁, j₂)) then wR i₀ j₁ j₂ else 0) ≤
                            if j₂ = j₀ then wR i₀ j₁ j₀ else 0 := by
                          intro j₂
                          by_cases hj2 : j₂ = j₀
                          · subst hj2; split_ifs <;> omega
                          · by_cases hw0 : wR i₀ j₁ j₂ = 0
                            · simp [hw0, hj2]
                            · have hq := hmkR_prop hw0
                              have hnot : s(embA i₀, embB j₀) ∉ triangleEdges (mkR (i₀, j₁, j₂)) := by
                                rw [hq.2.2.2.2.2.2.1]; simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                                refine ⟨⟨fun h ↦ hj1 (hinjB h.2).symm, fun h ↦ hAB_ne i₀ j₁ h.1⟩,
                                  ⟨fun h ↦ hj2 (hinjB h.2).symm, fun h ↦ hAB_ne i₀ j₂ h.1⟩,
                                  ⟨fun h ↦ hAB_ne i₀ j₁ h.1, fun h ↦ hAB_ne i₀ j₂ h.1⟩⟩
                              simp [hnot, hj2]
                        exact (Finset.sum_le_sum fun j₂ _ ↦ hpt j₂).trans (by simp)
                    refine (Finset.sum_le_sum fun j₁ _ ↦ hinner j₁).trans ?_
                    rw [Finset.sum_add_distrib]
                    have hsplit : ∑ x : Fin β, (if x = j₀ then ∑ j' : Fin β, wR i₀ j₀ j' else wR i₀ x j₀) =
                        (∑ j' : Fin β, wR i₀ j₀ j') + ∑ x ∈ Finset.univ.erase j₀, wR i₀ x j₀ := by
                      rw [← Finset.add_sum_erase _ _ (mem_univ j₀)]
                      simp only [↓reduceIte]
                      congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
                      simp [(mem_erase.mp hx).1]
                    rw [hsplit]
                    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (erase_subset _ _)) _
                  omega
              rcases (mem_crossEdges_iff hdisj).mp hcrAB with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
              · let i₀ := eA.symm ⟨u, huA⟩
                let j₀ := eB.symm ⟨v, hvB⟩
                have hi₀ : embA i₀ = u := congrArg Subtype.val (eA.apply_symm_apply _)
                have hj₀ : embB j₀ = v := congrArg Subtype.val (eB.apply_symm_apply _)
                rw [← hi₀, ← hj₀]; exact hcross_ij i₀ j₀
              · let i₀ := eA.symm ⟨v, hvA⟩
                let j₀ := eB.symm ⟨u, huB⟩
                have hi₀ : embA i₀ = v := congrArg Subtype.val (eA.apply_symm_apply _)
                have hj₀ : embB j₀ = u := congrArg Subtype.val (eB.apply_symm_apply _)
                rw [Sym2.eq_swap, ← hi₀, ← hj₀]; exact hcross_ij i₀ j₀
          · have hL0 : (∑ p : Fin α × Fin α × Fin β,
                if e ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) = 0 := by
              refine Finset.sum_eq_zero fun ⟨i₁, i₂, j⟩ _ ↦ ?_
              by_cases hw0 : wL i₁ i₂ j = 0
              · simp [hw0]
              · have hp := hmkL_prop hw0
                have hnot : e ∉ triangleEdges (mkL (i₁, i₂, j)) := by
                  intro heT
                  rw [hp.2.2.2.2.2.2.1] at heT; simp only [mem_insert, mem_singleton] at heT
                  rcases heT with rfl | rfl | rfl
                  · exact hcrAB ((mem_crossEdges_iff hdisj).mpr (Or.inr ⟨(eB j).2, (eA i₁).2⟩))
                  · exact hcrAB ((mem_crossEdges_iff hdisj).mpr (Or.inr ⟨(eB j).2, (eA i₂).2⟩))
                  · exact hintra (mem_union_left _ (mem_intraEdges_iff.mpr
                      ⟨hinjA.ne (ne_of_lt hp.1), (eA i₁).2, (eA i₂).2⟩))
                simp [hnot]
            have hR0 : (∑ q : Fin α × Fin β × Fin β,
                if e ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) = 0 := by
              refine Finset.sum_eq_zero fun ⟨i, j₁, j₂⟩ _ ↦ ?_
              by_cases hw0 : wR i j₁ j₂ = 0
              · simp [hw0]
              · have hq := hmkR_prop hw0
                have hnot : e ∉ triangleEdges (mkR (i, j₁, j₂)) := by
                  intro heT
                  rw [hq.2.2.2.2.2.2.1] at heT; simp only [mem_insert, mem_singleton] at heT
                  rcases heT with rfl | rfl | rfl
                  · exact hcrAB ((mem_crossEdges_iff hdisj).mpr (Or.inl ⟨(eA i).2, (eB j₁).2⟩))
                  · exact hcrAB ((mem_crossEdges_iff hdisj).mpr (Or.inl ⟨(eA i).2, (eB j₂).2⟩))
                  · exact hintra (mem_union_right _ (mem_intraEdges_iff.mpr
                      ⟨hinjB.ne (ne_of_lt hq.1), (eB j₁).2, (eB j₂).2⟩))
                simp [hnot]
            omega)
    · have h0 : edgeLoad w e = 0 := by
        rw [hload_nat]
        have hL0 : (∑ p : Fin α × Fin α × Fin β,
            if e ∈ triangleEdges (mkL p) then wL p.1 p.2.1 p.2.2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun ⟨i₁, i₂, j⟩ _ ↦ ?_
          by_cases hw0 : wL i₁ i₂ j = 0
          · simp [hw0]
          · have hp := hmkL_prop hw0
            have hnot : e ∉ triangleEdges (mkL (i₁, i₂, j)) := fun heT ↦
              hmem (hp.2.2.2.2.2.2.2 e heT)
            simp [hnot]
        have hR0 : (∑ q : Fin α × Fin β × Fin β,
            if e ∈ triangleEdges (mkR q) then wR q.1 q.2.1 q.2.2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun ⟨i, j₁, j₂⟩ _ ↦ ?_
          by_cases hw0 : wR i j₁ j₂ = 0
          · simp [hw0]
          · have hq := hmkR_prop hw0
            have hnot : e ∉ triangleEdges (mkR (i, j₁, j₂)) := fun heT ↦
              hmem (hq.2.2.2.2.2.2.2 e heT)
            simp [hnot]
        simp [hL0, hR0]
      rw [h0]; exact zero_le

lemma isCrossHalfPacking_of_validTwoBlobTable
    {A B : Finset V} (hdisj : Disjoint A B) {E_cross : Finset (Sym2 V)}
    {α β r : ℕ} {forb : Fin α → Fin β → Bool}
    {wL : Fin α → Fin α → Fin β → ℕ} {wR : Fin α → Fin β → Fin β → ℕ}
    (hvalid : validTwoBlobTable α β r forb wL wR = true)
    (eA : Fin α ≃ {v : V // v ∈ A}) (eB : Fin β ≃ {v : V // v ∈ B})
    (hallow : ∀ (i : Fin α) (j : Fin β), forb i j = false →
      s((eA i : V), (eB j : V)) ∈ E_cross) :
    ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking A B E_cross w := by
  obtain ⟨w, hsupp, hA, hB, hle⟩ :=
    isCrossHolePacking_of_validTwoBlobTableGen hdisj hvalid eA eB hallow
  refine ⟨w, hsupp, fun e he ↦ ?_, hle⟩
  rcases mem_union.mp he with heA | heB
  · exact hA e heA
  · induction e using Sym2.ind with
    | _ x y =>
      rcases mem_intraEdges_iff.mp heB with ⟨hxy, hxB, hyB⟩
      let b₁ := eB.symm ⟨x, hxB⟩
      let b₂ := eB.symm ⟨y, hyB⟩
      have hb₁_eq : (eB b₁ : V) = x := congrArg Subtype.val (eB.apply_symm_apply _)
      have hb₂_eq : (eB b₂ : V) = y := congrArg Subtype.val (eB.apply_symm_apply _)
      have hb_ne : b₁ ≠ b₂ := fun h ↦ hxy (by rw [← hb₁_eq, ← hb₂_eq, h])
      rcases lt_or_gt_of_ne hb_ne with hlt | hgt
      · simpa [hb₁_eq, hb₂_eq] using hB b₁ b₂ hlt
      · rw [Sym2.eq_swap]; simpa [hb₁_eq, hb₂_eq] using hB b₂ b₁ hgt

/-- `F : Finset (Sym2 V)` is a matching of unordered edges if no two distinct edges in `F`
share an endpoint. -/
def IsEdgeMatching (F : Finset (Sym2 V)) : Prop :=
  ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

omit [Fintype V] [DecidableEq V] in
lemma IsEdgeMatching.mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) (hm : IsEdgeMatching F₂) :
    IsEdgeMatching F₁ :=
  fun e₁ h₁ e₂ h₂ hne ↦ hm e₁ (h h₁) e₂ (h h₂) hne

omit [Fintype V] [DecidableEq V] in
lemma isEdgeMatching_empty : IsEdgeMatching (∅ : Finset (Sym2 V)) :=
  fun _ h ↦ False.elim (notMem_empty _ h)

omit [Fintype V] [DecidableEq V] in
lemma isEdgeMatching_singleton (e : Sym2 V) : IsEdgeMatching ({e} : Finset (Sym2 V)) := by
  intro e₁ h₁ e₂ h₂ hne
  rw [mem_singleton.mp h₁, mem_singleton.mp h₂] at hne
  exact False.elim (hne rfl)

omit [Fintype V] in
/-- Any collection `P` of pairwise edge-disjoint 3-sets all containing a common apex `u` induces
a global vertex-disjoint matching on the non-`u` edges `(P.biUnion triangleEdges).filter (u ∉ ·)`! -/
lemma isEdgeMatching_of_apex_triangles {u : V} {P : Finset (Finset V)}
    (hcard3 : ∀ T ∈ P, T.card = 3)
    (hapex : ∀ T ∈ P, u ∈ T)
    (hdisj : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂)) :
    IsEdgeMatching ((P.biUnion triangleEdges).filter (fun e ↦ u ∉ e)) := by
  intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
  rcases mem_filter.mp he₁ with ⟨he₁_bi, hu₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂_bi, hu₂⟩
  obtain ⟨T₁, hT₁, he₁T⟩ := mem_biUnion.mp he₁_bi
  obtain ⟨T₂, hT₂, he₂T⟩ := mem_biUnion.mp he₂_bi
  have hvu : v ≠ u := fun h ↦ hu₁ (h ▸ hv₁)
  have hvT₁ : v ∈ T₁ := by
    induction e₁ using Sym2.ind with
    | _ x y =>
      rcases mem_triangleEdges_iff.mp he₁T with ⟨_, hx, hy⟩
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> assumption
  have hvT₂ : v ∈ T₂ := by
    induction e₂ using Sym2.ind with
    | _ x y =>
      rcases mem_triangleEdges_iff.mp he₂T with ⟨_, hx, hy⟩
      rcases Sym2.mem_iff.mp hv₂ with rfl | rfl <;> assumption
  by_cases hTT : T₁ = T₂
  · subst hTT
    obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp (hcard3 T₁ hT₁)
    have hu_in : u ∈ ({a, b, c} : Finset V) := hEq ▸ hapex T₁ hT₁
    have huniq : ∀ e ∈ triangleEdges T₁, u ∉ e →
        e = (if u = a then s(b, c) else if u = b then s(a, c) else s(a, b)) := by
      intro e heT hue
      rw [hEq, triangleEdges_triple hab hac hbc] at heT
      simp only [mem_insert, mem_singleton] at hu_in heT
      rcases hu_in with rfl | rfl | rfl
      · rcases heT with rfl | rfl | rfl
        · exact False.elim (hue (by simp))
        · exact False.elim (hue (by simp))
        · simp
      · rcases heT with rfl | rfl | rfl
        · exact False.elim (hue (by simp))
        · simp [hab.symm]
        · exact False.elim (hue (by simp))
      · rcases heT with rfl | rfl | rfl
        · simp [hac.symm, hbc.symm]
        · exact False.elim (hue (by simp))
        · exact False.elim (hue (by simp))
    exact hne ((huniq e₁ he₁T hu₁).trans (huniq e₂ he₂T hu₂).symm)
  · have huv₁ : s(u, v) ∈ triangleEdges T₁ :=
      mem_triangleEdges_iff.mpr ⟨hvu.symm, hapex T₁ hT₁, hvT₁⟩
    have huv₂ : s(u, v) ∈ triangleEdges T₂ :=
      mem_triangleEdges_iff.mpr ⟨hvu.symm, hapex T₂ hT₂, hvT₂⟩
    exact Finset.disjoint_left.mp (hdisj T₁ hT₁ T₂ hT₂ hTT) huv₁ huv₂

lemma disjoint_intraEdges_crossEdges {X Y Z : Finset V} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) :
    Disjoint (intraEdges X) (crossEdges Y Z) := by
  rw [Finset.disjoint_left]
  intro e heX heYZ
  induction e using Sym2.ind with
  | _ u v =>
    rcases mem_intraEdges_iff.mp heX with ⟨_, huX, _⟩
    obtain ⟨y, hyY, z, hzZ, hEq⟩ := (mem_filter.mp heYZ).2
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hXY huX hyY
    · exact Finset.disjoint_left.mp hXZ huX hzZ

lemma disjoint_intraEdges_crossEdges_self_left {X Y : Finset V} (hXY : Disjoint X Y) :
    Disjoint (intraEdges X) (crossEdges X Y) := by
  rw [Finset.disjoint_left]
  intro e heX heXY
  induction e using Sym2.ind with
  | _ u v =>
    rcases mem_intraEdges_iff.mp heX with ⟨_, huX, hvX⟩
    rcases (mem_crossEdges_iff hXY).mp heXY with ⟨_, hvY⟩ | ⟨huY, _⟩
    · exact Finset.disjoint_left.mp hXY hvX hvY
    · exact Finset.disjoint_left.mp hXY huX huY

lemma disjoint_intraEdges_crossEdges_self_right {X Y : Finset V} (hXY : Disjoint X Y) :
    Disjoint (intraEdges Y) (crossEdges X Y) := by
  rw [crossEdges_comm]
  exact disjoint_intraEdges_crossEdges_self_left hXY.symm

lemma disjoint_crossEdges_of_disjoint_left {A B C D : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) :
    Disjoint (crossEdges A B) (crossEdges C D) := by
  rw [Finset.disjoint_left]
  intro e heAB heCD
  induction e using Sym2.ind with
  | _ u v =>
    rcases (mem_crossEdges_iff hAB).mp heAB with ⟨huA, _⟩ | ⟨_, hvA⟩
    · obtain ⟨c, hcC, d, hdD, hEq⟩ := (mem_filter.mp heCD).2
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hAC huA hcC
      · exact Finset.disjoint_left.mp hAD huA hdD
    · obtain ⟨c, hcC, d, hdD, hEq⟩ := (mem_filter.mp heCD).2
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hAD hvA hdD
      · exact Finset.disjoint_left.mp hAC hvA hcC

/-- Number of vertices in `Y` incident to any edge in `F ⊆ crossEdges X Y` (`Disjoint X Y`)
is at most `F.card`. -/
lemma card_hit_le_card_cross {X Y : Finset V} (hXY : Disjoint X Y)
    {F : Finset (Sym2 V)} (hF : F ⊆ crossEdges X Y) :
    (Y.filter (fun y ↦ ∃ e ∈ F, y ∈ e)).card ≤ F.card := by
  have hsub : Y.filter (fun y ↦ ∃ e ∈ F, y ∈ e) ⊆
      F.biUnion (fun e ↦ Y.filter (fun y ↦ y ∈ e)) := by
    intro y hy
    rcases mem_filter.mp hy with ⟨hyY, e, heF, hye⟩
    exact mem_biUnion.mpr ⟨e, heF, mem_filter.mpr ⟨hyY, hye⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h1 : ∀ e ∈ F, (Y.filter (fun y ↦ y ∈ e)).card ≤ 1 := by
    intro e heF
    have hec := hF heF
    induction e using Sym2.ind with
    | _ u v =>
      rcases (mem_crossEdges_iff hXY).mp hec with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
        have h1' := Sym2.mem_iff.mp (mem_filter.mp hy₁).2
        have h2' := Sym2.mem_iff.mp (mem_filter.mp hy₂).2
        have hy₁_eq : y₁ = v := h1'.resolve_left (fun h ↦ Finset.disjoint_right.mp hXY (mem_filter.mp hy₁).1 (h ▸ huX))
        have hy₂_eq : y₂ = v := h2'.resolve_left (fun h ↦ Finset.disjoint_right.mp hXY (mem_filter.mp hy₂).1 (h ▸ huX))
        exact hy₁_eq.trans hy₂_eq.symm
      · refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
        have h1' := Sym2.mem_iff.mp (mem_filter.mp hy₁).2
        have h2' := Sym2.mem_iff.mp (mem_filter.mp hy₂).2
        have hy₁_eq : y₁ = u := h1'.resolve_right (fun h ↦ Finset.disjoint_right.mp hXY (mem_filter.mp hy₁).1 (h ▸ hvX))
        have hy₂_eq : y₂ = u := h2'.resolve_right (fun h ↦ Finset.disjoint_right.mp hXY (mem_filter.mp hy₂).1 (h ▸ hvX))
        exact hy₁_eq.trans hy₂_eq.symm
  exact (Finset.sum_le_sum h1).trans (by simp)

lemma exists_unhit_of_card_lt {X Y : Finset V} (hXY : Disjoint X Y)
    {F : Finset (Sym2 V)} (hF : F ⊆ crossEdges X Y) (hlt : F.card < Y.card) :
    ∃ y ∈ Y, ∀ e ∈ F, y ∉ e := by
  have hle := card_hit_le_card_cross hXY hF
  have hpos : 0 < (Y \ Y.filter (fun y ↦ ∃ e ∈ F, y ∈ e)).card := by
    rw [Finset.card_sdiff_of_subset (filter_subset _ Y)]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  rw [mem_sdiff, mem_filter] at hy
  exact ⟨y, hy.1, fun e he hye ↦ hy.2 ⟨hy.1, e, he, hye⟩⟩

/-- Inductively aligns ANY cross-matching `F ⊆ crossEdges A B` (`|A| = α ≤ β = |B|`) into the
diagonal `i.val = j.val` via `Equiv.swap`! -/
lemma align_cross_matching {A B : Finset V} (hdisj : Disjoint A B)
    {α β : ℕ} (hAB : α ≤ β) (hB : B.card = β)
    (eA : Fin α ≃ {v : V // v ∈ A})
    {F : Finset (Sym2 V)} (hF_sub : F ⊆ crossEdges A B) (hF_match : IsEdgeMatching F) :
    ∃ eB : Fin β ≃ {v : V // v ∈ B},
      ∀ (i : Fin α) (j : Fin β), s((eA i : V), (eB j : V)) ∈ F → i.val = j.val := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hB)).symm, ?_⟩
    intro i j h; simp at h
  | @insert e₀ F₀ he₀_not ih =>
    have hF₀_sub : F₀ ⊆ crossEdges A B := fun e he ↦ hF_sub (mem_insert_of_mem he)
    have hF₀_match : IsEdgeMatching F₀ := hF_match.mono (subset_insert e₀ F₀)
    obtain ⟨eB, heB⟩ := ih hF₀_sub hF₀_match
    have he₀_cr : e₀ ∈ crossEdges A B := hF_sub (mem_insert_self e₀ F₀)
    obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ : ∃ a₀ ∈ A, ∃ b₀ ∈ B, e₀ = s(a₀, b₀) := by
      induction e₀ using Sym2.ind with
      | _ u v =>
        rcases (mem_crossEdges_iff hdisj).mp he₀_cr with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨u, hu, v, hv, rfl⟩
        · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
    let i₀ : Fin α := eA.symm ⟨a₀, ha₀⟩
    let j₀ : Fin β := eB.symm ⟨b₀, hb₀⟩
    have hi₀_eq : (eA i₀ : V) = a₀ := congrArg Subtype.val (eA.apply_symm_apply _)
    have hj₀_eq : (eB j₀ : V) = b₀ := congrArg Subtype.val (eB.apply_symm_apply _)
    let jt : Fin β := ⟨i₀.val, lt_of_lt_of_le i₀.2 hAB⟩
    let eB' : Fin β ≃ {v : V // v ∈ B} := (Equiv.swap jt j₀).trans eB
    refine ⟨eB', fun i j hmem ↦ ?_⟩
    rcases mem_insert.mp hmem with hEq | hmem₀
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : i = i₀ := eA.injective (Subtype.ext (h1.trans hi₀_eq.symm))
        have hj' : Equiv.swap jt j₀ j = j₀ := eB.injective (Subtype.ext (h2.trans hj₀_eq.symm))
        have hj : j = jt := by
          have := congrArg (Equiv.swap jt j₀) hj'
          simpa using this
        rw [hi, hj]
      · exact False.elim (Finset.disjoint_left.mp hdisj (eA i).2 (h1 ▸ hb₀))
    · by_cases hjt : j = jt
      · subst hjt
        have hb' : (eB' jt : V) = b₀ := by
          dsimp only [eB', Equiv.trans_apply]
          rw [Equiv.swap_apply_left, hj₀_eq]
        rw [hb'] at hmem₀
        have hne : s((eA i : V), b₀) ≠ s(a₀, b₀) := fun h ↦ he₀_not (h ▸ hmem₀)
        exact False.elim (hF_match _ (mem_insert_of_mem hmem₀) _ (mem_insert_self _ _) hne b₀
          ⟨by simp, by simp⟩)
      · by_cases hj0 : j = j₀
        · subst hj0
          have hb' : (eB' j₀ : V) = (eB jt : V) := by
            dsimp only [eB', Equiv.trans_apply]
            rw [Equiv.swap_apply_right]
          rw [hb'] at hmem₀
          have hi_val : i.val = i₀.val := heB i jt hmem₀
          have hi : i = i₀ := Fin.ext hi_val
          rw [hi, hi₀_eq] at hmem₀
          have hne : s(a₀, (eB jt : V)) ≠ s(a₀, b₀) := fun h ↦ he₀_not (h ▸ hmem₀)
          exact False.elim (hF_match _ (mem_insert_of_mem hmem₀) _ (mem_insert_self _ _) hne a₀
            ⟨by simp, by simp⟩)
        · have hb' : (eB' j : V) = (eB j : V) := by
            dsimp only [eB', Equiv.trans_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hjt hj0]
          rw [hb'] at hmem₀
          exact heB i j hmem₀

private def matchingTableWL (α β : ℕ) (i₁ i₂ : Fin α) (j : Fin β) : ℕ :=
  if i₁ < i₂ && i₁.val != j.val && i₂.val != j.val then (α - 2) * (α - 1) else 0

private def matchingTableWR (α β : ℕ) (i : Fin α) (j₁ j₂ : Fin β) : ℕ :=
  if j₁ < j₂ && i.val != j₁.val && i.val != j₂.val then
    if j₂.val < α then (α - 1) * (β - 2) else (α - 2) * (β - 2)
  else 0

private lemma valid_matching_table_le :
    ∀ (p : ℕ × ℕ), p ∈ [(3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6)] →
      validTwoBlobTable p.1 p.2 ((p.1 - 2) * (p.1 - 1) * (p.2 - 2))
        (fun i j ↦ i.val == j.val)
        (matchingTableWL p.1 p.2) (matchingTableWR p.1 p.2) = true := by
  decide

/-- **Proposition 5.2(b) (`prop:AB` (b), `arXiv:2008.05311` L935–L936 & L1195–L1203, `0` `sorry`s)**:
Complete bipartite minus any matching `F`, for $3 \le |A|, |B| \le 6$ with $||A| - |B|| \le 1$. -/
theorem prop_AB_matching {A B : Finset V} (hdisj : Disjoint A B)
    (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) (hA6 : A.card ≤ 6) (hB6 : B.card ≤ 6)
    (hAB_diff : A.card ≤ B.card + 1) (hBA_diff : B.card ≤ A.card + 1)
    {F : Finset (Sym2 V)} (hF_sub : F ⊆ crossEdges A B) (hF_match : IsEdgeMatching F) :
    ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking A B (crossEdges A B \ F) w := by
  classical
  have hle_case : ∀ {X Y : Finset V} (hd : Disjoint X Y)
      (hX3 : 3 ≤ X.card) (hY6 : Y.card ≤ 6) (hXY : X.card ≤ Y.card) (hYX : Y.card ≤ X.card + 1)
      {F' : Finset (Sym2 V)} (hFs : F' ⊆ crossEdges X Y) (hFm : IsEdgeMatching F'),
      ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking X Y (crossEdges X Y \ F') w := by
    intro X Y hd hX3 hY6 hXY hYX F' hFs hFm
    let α := X.card
    let β := Y.card
    have hmem : (α, β) ∈ [(3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      omega
    have hval := valid_matching_table_le (α, β) hmem
    let eX : Fin α ≃ {v : V // v ∈ X} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
    obtain ⟨eY, heY⟩ := align_cross_matching hd hXY rfl eX hFs hFm
    refine isCrossHalfPacking_of_validTwoBlobTable hd hval eX eY fun i j hforb ↦ ?_
    refine mem_sdiff.mpr ⟨(mem_crossEdges_iff hd).mpr (Or.inl ⟨(eX i).2, (eY j).2⟩), fun hF' ↦ ?_⟩
    have hij := heY i j hF'
    simp [hij] at hforb
  by_cases hAB : A.card ≤ B.card
  · exact hle_case hdisj hA3 hB6 hAB hBA_diff hF_sub hF_match
  · have hBA : B.card ≤ A.card := by omega
    have hF_sub' : F ⊆ crossEdges B A := by rwa [crossEdges_comm]
    obtain ⟨w, hw⟩ := hle_case hdisj.symm hB3 hA6 hBA hAB_diff hF_sub' hF_match
    rw [crossEdges_comm] at hw
    exact ⟨w, hw.symm⟩

/-- **Proposition 5.2(c) (`prop:AB` (c), `arXiv:2008.05311` L937–L938 & L1205–L1218, `0` `sorry`s)**:
Complete bipartite minus at most two edges incident to a single vertex `x₀ ∈ A`, for
$(|A|, |B|) \in \{(3,3), (3,4), (4,4), (4,5)\}$. -/
theorem prop_AB_two_edges {A B : Finset V} (hdisj : Disjoint A B)
    (hA3 : 3 ≤ A.card) (hA4 : A.card ≤ 4)
    (hAB_le : A.card ≤ B.card) (hBA_diff : B.card ≤ A.card + 1)
    {x₀ : V} (hx₀ : x₀ ∈ A)
    {F : Finset (Sym2 V)} (hF_sub : F ⊆ crossEdges A B) (hF_card : F.card ≤ 2)
    (hF_inc : ∀ e ∈ F, x₀ ∈ e) :
    ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking A B (crossEdges A B \ F) w := by
  classical
  generalize hA_eq : A.card = α, hB_eq : B.card = β at hA3 hA4 hAB_le hBA_diff
  have hB3 : 3 ≤ β := by omega
  let eA₀ : Fin α ≃ {v : V // v ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_eq])).symm
  let zA : Fin α := ⟨0, by omega⟩
  let eA : Fin α ≃ {v : V // v ∈ A} := (Equiv.swap zA (eA₀.symm ⟨x₀, hx₀⟩)).trans eA₀
  have heA0 : (eA zA : V) = x₀ := by
    dsimp only [eA, Equiv.trans_apply]
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (eA₀.apply_symm_apply _)
  -- Put the `≤ 2` `B`-neighbors of `x₀` in `F` into indices `< 2` of `eB`:
  let S_B := B.filter (fun b ↦ s(x₀, b) ∈ F)
  have hSB_sub : S_B ⊆ B.filter (fun b ↦ ∃ e ∈ F, b ∈ e) := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbB, hbF⟩
    exact mem_filter.mpr ⟨hbB, s(x₀, b), hbF, by simp⟩
  have hSB_card : S_B.card ≤ 2 :=
    (Finset.card_le_card hSB_sub).trans ((card_hit_le_card_cross hdisj hF_sub).trans hF_card)
  obtain ⟨eB, heB⟩ : ∃ eB : Fin β ≃ {v : V // v ∈ B},
      ∀ j : Fin β, (eB j : V) ∈ S_B → j.val < 2 := by
    let eB₀ : Fin β ≃ {v : V // v ∈ B} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB_eq])).symm
    let z0 : Fin β := ⟨0, by omega⟩
    let z1 : Fin β := ⟨1, by omega⟩
    have hc : S_B.card = 0 ∨ S_B.card = 1 ∨ S_B.card = 2 := by omega
    rcases hc with hc0 | hc1 | hc2
    · refine ⟨eB₀, fun j hj ↦ ?_⟩
      rw [Finset.card_eq_zero.mp hc0] at hj; simp at hj
    · obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hc1
      have hy₀B : y₀ ∈ B := (mem_filter.mp (hy₀_eq ▸ mem_singleton_self y₀)).1
      let eB₁ := (Equiv.swap z0 (eB₀.symm ⟨y₀, hy₀B⟩)).trans eB₀
      refine ⟨eB₁, fun j hj ↦ ?_⟩
      rw [hy₀_eq, mem_singleton] at hj
      have he0 : (eB₁ z0 : V) = y₀ := by
        dsimp only [eB₁, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
        exact congrArg Subtype.val (eB₀.apply_symm_apply _)
      have hj_eq : j = z0 := eB₁.injective (Subtype.ext (hj.trans he0.symm))
      rw [hj_eq]; exact Nat.zero_lt_two
    · obtain ⟨y₀, y₁, hy_ne, hy_eq⟩ := Finset.card_eq_two.mp hc2
      have hy₀S : y₀ ∈ S_B := by rw [hy_eq]; simp
      have hy₁S : y₁ ∈ S_B := by rw [hy_eq]; simp
      have hy₀B : y₀ ∈ B := (mem_filter.mp hy₀S).1
      have hy₁B : y₁ ∈ B := (mem_filter.mp hy₁S).1
      let eB₁ := (Equiv.swap z0 (eB₀.symm ⟨y₀, hy₀B⟩)).trans eB₀
      have he0 : (eB₁ z0 : V) = y₀ := by
        dsimp only [eB₁, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
        exact congrArg Subtype.val (eB₀.apply_symm_apply _)
      let k₁ := eB₁.symm ⟨y₁, hy₁B⟩
      have hk₁_ne0 : k₁ ≠ z0 := fun h ↦ hy_ne (by
        have : (eB₁ k₁ : V) = y₁ := congrArg Subtype.val (eB₁.apply_symm_apply _)
        rw [h, he0] at this; exact this)
      let eB₂ := (Equiv.swap z1 k₁).trans eB₁
      have he2_0 : (eB₂ z0 : V) = y₀ := by
        dsimp only [eB₂, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (show z0 ≠ z1 by intro h; injection h with h; omega) hk₁_ne0.symm, he0]
      have he2_1 : (eB₂ z1 : V) = y₁ := by
        dsimp only [eB₂, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
        exact congrArg Subtype.val (eB₁.apply_symm_apply _)
      refine ⟨eB₂, fun j hj ↦ ?_⟩
      rw [hy_eq, mem_insert, mem_singleton] at hj
      rcases hj with hj0 | hj1
      · have : j = z0 := eB₂.injective (Subtype.ext (hj0.trans he2_0.symm))
        rw [this]; exact Nat.zero_lt_two
      · have : j = z1 := eB₂.injective (Subtype.ext (hj1.trans he2_1.symm))
        rw [this]; exact Nat.one_lt_two
  have hall : ∀ (i : Fin α) (j : Fin β), ((i.val == 0) && decide (j.val < 2)) = false →
      s((eA i : V), (eB j : V)) ∈ crossEdges A B \ F := by
    intro i j hforb
    refine mem_sdiff.mpr ⟨(mem_crossEdges_iff hdisj).mpr (Or.inl ⟨(eA i).2, (eB j).2⟩), fun hF ↦ ?_⟩
    have hx_in : x₀ ∈ s((eA i : V), (eB j : V)) := hF_inc _ hF
    rcases Sym2.mem_iff.mp hx_in with hxA | hxB
    · have hi : i = zA := eA.injective (Subtype.ext (hxA.symm.trans heA0.symm))
      have hF' : s(x₀, (eB j : V)) ∈ F := by rwa [hxA]
      have hj_lt : j.val < 2 := heB j (mem_filter.mpr ⟨(eB j).2, hF'⟩)
      have hi0 : i.val = 0 := by rw [hi]
      simp [hi0, hj_lt] at hforb
    · exact Finset.disjoint_left.mp hdisj hx₀ (hxB ▸ (eB j).2)
  have hcases : (α = 3 ∧ β = 3) ∨ (α = 3 ∧ β = 4) ∨ (α = 4 ∧ β = 4) ∨ (α = 4 ∧ β = 5) := by
    omega
  rcases hcases with ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · subst hα hβ
    refine isCrossHalfPacking_of_validTwoBlobTable hdisj
      (wL := fun i₁ i₂ j ↦ if !(decide (i₁ < i₂)) then 0
        else if i₁.val == 0 && j.val == 2 then 2 else if i₁.val == 1 && j.val < 2 then 1 else 0)
      (wR := fun i j₁ j₂ ↦ if !(decide (j₁ < j₂)) then 0
        else if 0 < i.val && j₂.val == 1 then 1
        else if 0 < i.val && j₁.val < 2 && j₂.val == 2 then 1 else 0)
      (r := 2) (by decide) eA eB hall
  · subst hα hβ
    refine isCrossHalfPacking_of_validTwoBlobTable hdisj
      (wL := fun i₁ i₂ j ↦ if !(decide (i₁ < i₂)) then 0
        else if i₁.val == 0 && 2 ≤ j.val then 1 else if i₁.val == 1 && j.val < 2 then 1 else 0)
      (wR := fun i j₁ j₂ ↦ if !(decide (j₁ < j₂)) then 0
        else if 0 < i.val && j₂.val == 1 then 1
        else if 0 < i.val && j₁.val < 2 && 2 ≤ j₂.val then 1
        else if i.val == 0 && j₁.val == 2 && j₂.val == 3 then 2 else 0)
      (r := 2) (by decide) eA eB hall
  · subst hα hβ
    refine isCrossHalfPacking_of_validTwoBlobTable hdisj
      (wL := fun i₁ i₂ j ↦ if !(decide (i₁ < i₂)) then 0
        else if i₁.val == 0 && 2 ≤ j.val then 3 else if 1 ≤ i₁.val && j.val < 2 then 3 else 0)
      (wR := fun i j₁ j₂ ↦ if !(decide (j₁ < j₂)) then 0
        else if 0 < i.val && j₂.val == 1 then 2
        else if 0 < i.val && j₁.val < 2 && 2 ≤ j₂.val then 2
        else if i.val == 0 && j₁.val == 2 && j₂.val == 3 then 3
        else if 0 < i.val && j₁.val == 2 && j₂.val == 3 then 1 else 0)
      (r := 6) (by decide) eA eB hall
  · subst hα hβ
    refine isCrossHalfPacking_of_validTwoBlobTable hdisj
      (wL := fun i₁ i₂ j ↦ if !(decide (i₁ < i₂)) then 0
        else if i₁.val == 0 && 2 ≤ j.val then 6
        else if 1 ≤ i₁.val && j.val < 2 then 6
        else if 1 ≤ i₁.val && 2 ≤ j.val then 2 else 0)
      (wR := fun i j₁ j₂ ↦ if !(decide (j₁ < j₂)) then 0
        else if 0 < i.val && j₂.val == 1 then 6
        else if 0 < i.val && j₁.val < 2 && 2 ≤ j₂.val then 6
        else if i.val == 0 && 2 ≤ j₁.val then 9
        else if 0 < i.val && 2 ≤ j₁.val then 3 else 0)
      (r := 18) (by decide) eA eB hall

/-- **Proposition 5.2(d) (`prop:AB` (d), `arXiv:2008.05311` L939–L940 & L1220–L1227, `0` `sorry`s)**:
Complete bipartite on `|A| = 3, |B| = 5` minus a matching `F` of size at most `2`. -/
theorem prop_AB_three_five {A B : Finset V} (hdisj : Disjoint A B)
    (hA : A.card = 3) (hB : B.card = 5)
    {F : Finset (Sym2 V)} (hF_sub : F ⊆ crossEdges A B)
    (hF_match : IsEdgeMatching F) (hF_card : F.card ≤ 2) :
    ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking A B (crossEdges A B \ F) w := by
  classical
  have hF_sub' : F ⊆ crossEdges B A := by rwa [crossEdges_comm]
  obtain ⟨a_free, ha_free, hfree⟩ :=
    exists_unhit_of_card_lt hdisj.symm hF_sub' (by omega)
  let eA₀ : Fin 3 ≃ {v : V // v ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hA)).symm
  let eA : Fin 3 ≃ {v : V // v ∈ A} :=
    (Equiv.swap (2 : Fin 3) (eA₀.symm ⟨a_free, ha_free⟩)).trans eA₀
  have heA2 : (eA 2 : V) = a_free := by
    dsimp only [eA, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (eA₀.apply_symm_apply _)
  obtain ⟨eB, heB⟩ := align_cross_matching hdisj (by decide : 3 ≤ 5) hB eA hF_sub hF_match
  refine isCrossHalfPacking_of_validTwoBlobTable hdisj
    (forb := fun i j ↦ decide (i.val < 2) && (i.val == j.val))
    (wL := fun i₁ i₂ j ↦ if i₁ < i₂ && 2 ≤ j.val then 1 else 0)
    (wR := fun i j₁ j₂ ↦ if !decide (j₁ < j₂) then 0
      else if j₂.val == 1 then (if i.val == 2 then 3 else 0)
      else if j₁.val < 2 then (if i.val == 2 then 1 else if i.val != j₁.val then 2 else 0)
      else 1)
    (r := 3) (by decide) eA eB fun i j hforb ↦ ?_
  refine mem_sdiff.mpr ⟨(mem_crossEdges_iff hdisj).mpr (Or.inl ⟨(eA i).2, (eB j).2⟩), fun hF ↦ ?_⟩
  have hij := heB i j hF
  have hi_ne2 : i ≠ 2 := fun h ↦ by
    subst h; exact hfree _ hF (by rw [← heA2]; simp)
  have hilt : i.val < 2 := by omega
  simp at hforb; omega

/-- Auxiliary `(2, 3)` 1-missing-edge cross half-packing (`0` `sorry`s, kernel `decide`). -/
lemma prop_AB_two_three_one_edge {A B : Finset V} (hdisj : Disjoint A B)
    (hA : A.card = 2) (hB : B.card = 3)
    {F : Finset (Sym2 V)} (hF_sub : F ⊆ crossEdges A B) (hF_card : F.card ≤ 1) :
    ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking A B (crossEdges A B \ F) w := by
  classical
  have hF_match : IsEdgeMatching F := by
    have hc : F.card = 0 ∨ F.card = 1 := by omega
    rcases hc with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0]; exact isEdgeMatching_empty
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1; exact isEdgeMatching_singleton e
  have hF_sub' : F ⊆ crossEdges B A := by rwa [crossEdges_comm]
  obtain ⟨a_free, ha_free, hfree⟩ :=
    exists_unhit_of_card_lt hdisj.symm hF_sub' (by omega)
  let eA₀ : Fin 2 ≃ {v : V // v ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hA)).symm
  let eA : Fin 2 ≃ {v : V // v ∈ A} :=
    (Equiv.swap (1 : Fin 2) (eA₀.symm ⟨a_free, ha_free⟩)).trans eA₀
  have heA1 : (eA 1 : V) = a_free := by
    dsimp only [eA, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (eA₀.apply_symm_apply _)
  obtain ⟨eB, heB⟩ := align_cross_matching hdisj (by decide : 2 ≤ 3) hB eA hF_sub hF_match
  refine isCrossHalfPacking_of_validTwoBlobTable hdisj
    (forb := fun i j ↦ (i.val == 0) && (j.val == 0))
    (wL := fun i₁ i₂ j ↦ if i₁.val == 0 && i₂.val == 1 && 1 ≤ j.val then 1 else 0)
    (wR := fun i j₁ j₂ ↦ if !decide (j₁ < j₂) then 0
      else if j₁.val == 0 && i.val == 1 then 2
      else if j₁.val == 1 then 1 else 0)
    (r := 2) (by decide) eA eB fun i j hforb ↦ ?_
  refine mem_sdiff.mpr ⟨(mem_crossEdges_iff hdisj).mpr (Or.inl ⟨(eA i).2, (eB j).2⟩), fun hF ↦ ?_⟩
  have hij := heB i j hF
  have hi_ne1 : i ≠ 1 := fun h ↦ by
    subst h; exact hfree _ hF (by rw [← heA1]; simp)
  have hi0 : i.val = 0 := by omega
  have hj0 : j.val = 0 := by omega
  simp [hi0, hj0] at hforb

lemma IsCrossHalfPacking.glue_three {A B C : Finset V}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C)
    {E_AB E_BC : Finset (Sym2 V)}
    (hE_AB : E_AB ⊆ crossEdges A B) (hE_BC : E_BC ⊆ crossEdges B C)
    {w₁ w₂ : Finset V → ℝ≥0}
    (hw₁ : IsCrossHalfPacking A B E_AB w₁) (hw₂ : IsCrossHalfPacking B C E_BC w₂) :
    IsThreeBlobPacking A B C E_AB E_BC (fun T ↦ w₁ T + w₂ T) := by
  have hload_add : ∀ e : Sym2 V, edgeLoad (fun T ↦ w₁ T + w₂ T) e = edgeLoad w₁ e + edgeLoad w₂ e := by
    intro e; unfold edgeLoad; exact Finset.sum_add_distrib
  have h1_out : ∀ e ∈ intraEdges C ∪ crossEdges B C, edgeLoad w₁ e = 0 := by
    intro e he
    refine hw₁.edgeLoad_outside_eq_zero fun hm ↦ ?_
    rcases mem_union.mp he with heC | heBC
    · rcases mem_union.mp hm with hIA | hE1
      · rcases mem_union.mp hIA with heA | heB
        · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
        · exact Finset.disjoint_left.mp (disjoint_intraEdges hBC) heB heC
      · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC (hE_AB hE1)
    · rcases mem_union.mp hm with hIA | hE1
      · rcases mem_union.mp hIA with heA | heB
        · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA heBC
        · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) heB heBC
      · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) (hE_AB hE1) heBC
  have h2_out : ∀ e ∈ intraEdges A ∪ crossEdges A B, edgeLoad w₂ e = 0 := by
    intro e he
    refine hw₂.edgeLoad_outside_eq_zero fun hm ↦ ?_
    rcases mem_union.mp he with heA | heAB
    · rcases mem_union.mp hm with hIBC | hE2
      · rcases mem_union.mp hIBC with heB | heC
        · exact Finset.disjoint_left.mp (disjoint_intraEdges hAB) heA heB
        · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
      · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA (hE_BC hE2)
    · rcases mem_union.mp hm with hIBC | hE2
      · rcases mem_union.mp hIBC with heB | heC
        · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hAB) heB heAB
        · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC heAB
      · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) heAB (hE_BC hE2)
  refine ⟨fun T hne ↦ ?_, fun e he ↦ ?_, fun e heB ↦ ?_, fun e ↦ ?_⟩
  · by_cases h1 : w₁ T ≠ 0
    · obtain ⟨hc, hs, hcr, hed⟩ := hw₁.1 T h1
      exact ⟨hc, Or.inl ⟨hs, hcr, hed⟩⟩
    · simp only [not_not] at h1
      have h2 : w₂ T ≠ 0 := fun h0 ↦ hne (by simp [h1, h0])
      obtain ⟨hc, hs, hcr, hed⟩ := hw₂.1 T h2
      exact ⟨hc, Or.inr ⟨hs, hcr, hed⟩⟩
  · rw [hload_add]
    rcases mem_union.mp he with heA | heC
    · rw [hw₁.2.1 e (mem_union_left _ heA), h2_out e (mem_union_left _ heA), add_zero]
    · rw [h1_out e (mem_union_left _ heC), hw₂.2.1 e (mem_union_right _ heC), zero_add]
  · rw [hload_add, hw₁.2.1 e (mem_union_right _ heB), hw₂.2.1 e (mem_union_left _ heB)]
    norm_num
  · rw [hload_add]
    by_cases h1 : e ∈ intraEdges A ∪ intraEdges B ∪ E_AB
    · rcases mem_union.mp h1 with hIAB | hE1
      · rcases mem_union.mp hIAB with heA | heB
        · rw [h2_out e (mem_union_left _ heA), add_zero]; exact hw₁.2.2 e
        · rw [hw₁.2.1 e (mem_union_right _ heB), hw₂.2.1 e (mem_union_left _ heB)]; norm_num
      · rw [h2_out e (mem_union_right _ (hE_AB hE1)), add_zero]; exact hw₁.2.2 e
    · rw [hw₁.edgeLoad_outside_eq_zero h1, zero_add]; exact hw₂.2.2 e

/-- **Proposition 5.3 (`prop:ABC`, `arXiv:2008.05311` L944–L946 & L1229–L1261, `0` `sorry`s)**:
Three-blob cross fractional packing on pairwise disjoint `(A, B, C)` with `|A| = 2`,
`|B| ∈ {3, 4}`, `|C| ∈ {3, 4}`, and a matching `F_AB ∪ F_BC` with `F_BC.card ≤ 2`. -/
theorem prop_ABC {A B C : Finset V}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C)
    (hA : A.card = 2) (hB : B.card = 3 ∨ B.card = 4) (hC : C.card = 3 ∨ C.card = 4)
    {F_AB F_BC : Finset (Sym2 V)}
    (hF_AB : F_AB ⊆ crossEdges A B) (hF_BC : F_BC ⊆ crossEdges B C)
    (hmatch : IsEdgeMatching (F_AB ∪ F_BC)) (hF_BC_card : F_BC.card ≤ 2) :
    ∃ w : Finset V → ℝ≥0,
      IsThreeBlobPacking A B C (crossEdges A B \ F_AB) (crossEdges B C \ F_BC) w := by
  classical
  have hmatch_AB : IsEdgeMatching F_AB := hmatch.mono subset_union_left
  have hmatch_BC : IsEdgeMatching F_BC := hmatch.mono subset_union_right
  have hB3 : 3 ≤ B.card := by omega
  have hB4 : B.card ≤ 4 := by omega
  have hC3 : 3 ≤ C.card := by omega
  have hC4 : C.card ≤ 4 := by omega
  -- Fast path when `|B| = 3 ∧ F_AB.card ≤ 1` or `F_AB = ∅`:
  by_cases hfast : F_AB.card = 0 ∨ (B.card = 3 ∧ F_AB.card ≤ 1)
  · obtain ⟨w₂, hw₂⟩ := prop_AB_matching hBC hB3 hC3 (by omega) (by omega)
      (by omega) (by omega) hF_BC hmatch_BC
    rcases hfast with h0 | ⟨hB_eq3, hle1⟩
    · rw [Finset.card_eq_zero.mp h0, sdiff_empty]
      obtain ⟨w₁, hw₁⟩ := prop_AB_complete hAB (by omega) (by omega) (by omega) (by omega)
      exact ⟨_, hw₁.glue_three hAB hBC hAC (Subset.refl _) sdiff_subset hw₂⟩
    · obtain ⟨w₁, hw₁⟩ := prop_AB_two_three_one_edge hAB hA hB_eq3 hF_AB hle1
      exact ⟨_, hw₁.glue_three hAB hBC hAC sdiff_subset sdiff_subset hw₂⟩
  · -- Hole-filling path (`L1233–L1261`): select `b₀ ≠ b₁ ∈ B` covering `B`-endpoints of `F_AB`
    -- and disjoint from `B`-endpoints of `F_BC`!
    let B_A := B.filter (fun b ↦ ∃ e ∈ F_AB, b ∈ e)
    let B_C := B.filter (fun b ↦ ∃ e ∈ F_BC, b ∈ e)
    have hdisj_BABC : Disjoint B_A B_C := by
      rw [Finset.disjoint_left]
      intro b hbA hbC
      rcases mem_filter.mp hbA with ⟨_, e₁, he₁, hbe₁⟩
      rcases mem_filter.mp hbC with ⟨_, e₂, he₂, hbe₂⟩
      have hne : e₁ ≠ e₂ := fun hEq ↦
        Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC)
          (hF_AB he₁) (hEq ▸ hF_BC he₂)
      exact hmatch e₁ (mem_union_left _ he₁) e₂ (mem_union_right _ he₂) hne b ⟨hbe₁, hbe₂⟩
    have hBA_sub_sdiff : B_A ⊆ B \ B_C := by
      intro b hbA
      exact mem_sdiff.mpr ⟨(mem_filter.mp hbA).1, Finset.disjoint_left.mp hdisj_BABC hbA⟩
    -- Notice `F_AB.card ≤ A.card = 2`:
    have hFAB_le2 : F_AB.card ≤ 2 := by
      -- Inject `F_AB → A` since `F_AB` is a matching in `crossEdges A B`:
      have hcardA_hit := card_hit_le_card_cross hAB.symm (by rwa [crossEdges_comm] : F_AB ⊆ crossEdges B A)
      -- Every edge of `F_AB` hits a distinct vertex of `A`, so `F_AB.card ≤ A.card`:
      have hinj : F_AB.card ≤ A.card := by
        let dA : V := (Finset.card_pos.mp (show 0 < A.card by omega)).choose
        refine Finset.card_le_card_of_injOn
          (fun e ↦ if h : ∃ a ∈ A, a ∈ e then Classical.choose h else dA)
          (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
        · have hex : ∃ a ∈ A, a ∈ e := by
            have hec := hF_AB he
            induction e using Sym2.ind with
            | _ u v =>
              rcases (mem_crossEdges_iff hAB).mp hec with ⟨hu, _⟩ | ⟨_, hv⟩
              · exact ⟨u, hu, by simp⟩
              · exact ⟨v, hv, by simp⟩
          simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).1
        · have hex₁ : ∃ a ∈ A, a ∈ e₁ := by
            have hec := hF_AB he₁
            induction e₁ using Sym2.ind with
            | _ u v =>
              rcases (mem_crossEdges_iff hAB).mp hec with ⟨hu, _⟩ | ⟨_, hv⟩
              · exact ⟨u, hu, by simp⟩
              · exact ⟨v, hv, by simp⟩
          have hex₂ : ∃ a ∈ A, a ∈ e₂ := by
            have hec := hF_AB he₂
            induction e₂ using Sym2.ind with
            | _ u v =>
              rcases (mem_crossEdges_iff hAB).mp hec with ⟨hu, _⟩ | ⟨_, hv⟩
              · exact ⟨u, hu, by simp⟩
              · exact ⟨v, hv, by simp⟩
          simp only [hex₁, hex₂, ↓reduceDIte] at hEq
          by_contra hne
          exact hmatch_AB e₁ he₁ e₂ he₂ hne (Classical.choose hex₁)
            ⟨(Classical.choose_spec hex₁).2, hEq ▸ (Classical.choose_spec hex₂).2⟩
      omega
    have hBA_le2 : B_A.card ≤ 2 := (card_hit_le_card_cross hAB hF_AB).trans hFAB_le2
    have hBC_le2 : B_C.card ≤ 2 :=
      (card_hit_le_card_cross hBC.symm (by rwa [crossEdges_comm])).trans hF_BC_card
    have hsdiff_ge2 : 2 ≤ (B \ B_C).card := by
      rcases hB with hB_eq3 | hB_eq4
      · -- Since `¬ hfast` and `B.card = 3`, we have `F_AB.card = 2`, and `F_AB` is a matching so `B_A.card = 2`:
        have hFAB2 : F_AB.card = 2 := by omega
        have hBA_ge : F_AB.card ≤ B_A.card := by
          let dB : V := (Finset.card_pos.mp (show 0 < B.card by omega)).choose
          refine Finset.card_le_card_of_injOn
            (fun e ↦ if h : ∃ b ∈ B, b ∈ e then Classical.choose h else dB)
            (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
          · have hex : ∃ b ∈ B, b ∈ e := by
              have hec := hF_AB he
              induction e using Sym2.ind with
              | _ u v =>
                rcases (mem_crossEdges_iff hAB).mp hec with ⟨_, hv⟩ | ⟨hu, _⟩
                · exact ⟨v, hv, by simp⟩
                · exact ⟨u, hu, by simp⟩
            simp only [hex, ↓reduceDIte]
            exact mem_filter.mpr ⟨(Classical.choose_spec hex).1, e, he, (Classical.choose_spec hex).2⟩
          · have hex₁ : ∃ b ∈ B, b ∈ e₁ := by
              have hec := hF_AB he₁
              induction e₁ using Sym2.ind with
              | _ u v =>
                rcases (mem_crossEdges_iff hAB).mp hec with ⟨_, hv⟩ | ⟨hu, _⟩
                · exact ⟨v, hv, by simp⟩
                · exact ⟨u, hu, by simp⟩
            have hex₂ : ∃ b ∈ B, b ∈ e₂ := by
              have hec := hF_AB he₂
              induction e₂ using Sym2.ind with
              | _ u v =>
                rcases (mem_crossEdges_iff hAB).mp hec with ⟨_, hv⟩ | ⟨hu, _⟩
                · exact ⟨v, hv, by simp⟩
                · exact ⟨u, hu, by simp⟩
            simp only [hex₁, hex₂, ↓reduceDIte] at hEq
            by_contra hne
            exact hmatch_AB e₁ he₁ e₂ he₂ hne (Classical.choose hex₁)
              ⟨(Classical.choose_spec hex₁).2, hEq ▸ (Classical.choose_spec hex₂).2⟩
        have := Finset.card_le_card hBA_sub_sdiff
        omega
      · have hBC_sub : B_C ⊆ B := filter_subset _ B
        rw [Finset.card_sdiff_of_subset hBC_sub]
        omega
    -- Extend `B_A ⊆ B \ B_C` (`B_A.card ≤ 2 ≤ (B \ B_C).card`) to `{b₀, b₁} ⊆ B \ B_C`:
    obtain ⟨b₀, b₁, hb01_ne, hb₀_sd, hb₁_sd, hBA_sub01⟩ :
        ∃ b₀ b₁ : V, b₀ ≠ b₁ ∧ b₀ ∈ B \ B_C ∧ b₁ ∈ B \ B_C ∧ B_A ⊆ {b₀, b₁} := by
      have hc : B_A.card = 0 ∨ B_A.card = 1 ∨ B_A.card = 2 := by omega
      rcases hc with hc0 | hc1 | hc2
      · obtain ⟨Q, hQ⟩ := Finset.exists_subset_card_eq hsdiff_ge2
        obtain ⟨b₀, b₁, hne, rfl⟩ := Finset.card_eq_two.mp hQ.2
        rw [Finset.card_eq_zero.mp hc0]
        exact ⟨b₀, b₁, hne, hQ.1 (by simp), hQ.1 (by simp), empty_subset _⟩
      · obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hb₀_in : b₀ ∈ B \ B_C := hBA_sub_sdiff (hb₀_eq ▸ mem_singleton_self b₀)
        have hpos : 0 < ((B \ B_C).erase b₀).card := by
          rw [card_erase_of_mem hb₀_in]; omega
        obtain ⟨b₁, hb₁_er⟩ := Finset.card_pos.mp hpos
        rw [mem_erase] at hb₁_er
        refine ⟨b₀, b₁, hb₁_er.1.symm, hb₀_in, hb₁_er.2, ?_⟩
        rw [hb₀_eq]; intro z hz; rw [mem_singleton.mp hz]; simp
      · obtain ⟨b₀, b₁, hne, hb_eq⟩ := Finset.card_eq_two.mp hc2
        have hb₀A : b₀ ∈ B_A := by rw [hb_eq]; simp
        have hb₁A : b₁ ∈ B_A := by rw [hb_eq]; simp
        exact ⟨b₀, b₁, hne, hBA_sub_sdiff hb₀A, hBA_sub_sdiff hb₁A, hb_eq ▸ Subset.refl _⟩
    have hb₀B : b₀ ∈ B := (mem_sdiff.mp hb₀_sd).1
    have hb₁B : b₁ ∈ B := (mem_sdiff.mp hb₁_sd).1
    have hb₀_notC : ∀ e ∈ F_BC, b₀ ∉ e := fun e he h ↦
      (mem_sdiff.mp hb₀_sd).2 (mem_filter.mpr ⟨hb₀B, e, he, h⟩)
    have hb₁_notC : ∀ e ∈ F_BC, b₁ ∉ e := fun e he h ↦
      (mem_sdiff.mp hb₁_sd).2 (mem_filter.mpr ⟨hb₁B, e, he, h⟩)
    -- Enumerate `B` starting with `b₀` at `0` and `b₁` at `1`, and align `A` (`|A| = 2`):
    generalize hβ_def : B.card = β
    have hβ_34 : β = 3 ∨ β = 4 := by omega
    let eB₀ : Fin β ≃ {v : V // v ∈ B} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hβ_def])).symm
    let z0 : Fin β := ⟨0, by omega⟩
    let z1 : Fin β := ⟨1, by omega⟩
    let eB₁ := (Equiv.swap z0 (eB₀.symm ⟨b₀, hb₀B⟩)).trans eB₀
    have heB1_0 : (eB₁ z0 : V) = b₀ := by
      dsimp only [eB₁, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
      exact congrArg Subtype.val (eB₀.apply_symm_apply _)
    let k₁ := eB₁.symm ⟨b₁, hb₁B⟩
    have hk₁_ne0 : k₁ ≠ z0 := fun h ↦ hb01_ne (by
      have : (eB₁ k₁ : V) = b₁ := congrArg Subtype.val (eB₁.apply_symm_apply _)
      rw [h, heB1_0] at this; exact this)
    let eB : Fin β ≃ {v : V // v ∈ B} := (Equiv.swap z1 k₁).trans eB₁
    have heB_0 : (eB z0 : V) = b₀ := by
      dsimp only [eB, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (show z0 ≠ z1 by intro h; injection h with h; omega) hk₁_ne0.symm, heB1_0]
    have heB_1 : (eB z1 : V) = b₁ := by
      dsimp only [eB, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
      exact congrArg Subtype.val (eB₁.apply_symm_apply _)
    -- Notice `F_AB ⊆ crossEdges {b₀, b₁} A` (`|{b₀, b₁}| = 2 = |A|`):
    let P01 : Finset V := {b₀, b₁}
    have hdisj_P01_A : Disjoint P01 A := hAB.symm.mono_left (by
      intro z hz; simp [P01] at hz; rcases hz with rfl | rfl <;> assumption)
    have hFAB_P01 : F_AB ⊆ crossEdges P01 A := by
      intro e he
      have hec := hF_AB he
      induction e using Sym2.ind with
      | _ u v =>
        rcases (mem_crossEdges_iff hAB).mp hec with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact (mem_crossEdges_iff hdisj_P01_A).mpr (Or.inr ⟨huA,
            hBA_sub01 (mem_filter.mpr ⟨hvB, s(u, v), he, by simp⟩)⟩)
        · exact (mem_crossEdges_iff hdisj_P01_A).mpr (Or.inl
            ⟨hBA_sub01 (mem_filter.mpr ⟨huB, s(u, v), he, by simp⟩), hvA⟩)
    let eP : Fin 2 ≃ {v : V // v ∈ P01} :=
      { toFun := fun i ↦ if i.val = 0 then ⟨b₀, by simp [P01]⟩ else ⟨b₁, by simp [P01]⟩
        invFun := fun v ↦ if (v : V) = b₀ then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hb01_ne.symm]
        right_inv := fun ⟨v, hv⟩ ↦ by
          simp only [P01, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp [hb01_ne.symm] }
    obtain ⟨eA, heA⟩ := align_cross_matching hdisj_P01_A (le_refl 2) hA eP hFAB_P01 hmatch_AB
    have hall_AB : ∀ (i : Fin 2) (j : Fin β), (i.val == j.val) = false →
        s((eA i : V), (eB j : V)) ∈ crossEdges A B \ F_AB := by
      intro i j hforb
      refine mem_sdiff.mpr ⟨(mem_crossEdges_iff hAB).mpr (Or.inl ⟨(eA i).2, (eB j).2⟩), fun hF ↦ ?_⟩
      have hb_in : (eB j : V) ∈ P01 := hBA_sub01 (mem_filter.mpr ⟨(eB j).2, _, hF, by simp⟩)
      simp only [P01, mem_insert, mem_singleton] at hb_in
      rcases hb_in with h0 | h1
      · have hj : j = z0 := eB.injective (Subtype.ext (h0.trans heB_0.symm))
        have hF' : s((eP 0 : V), (eA i : V)) ∈ F_AB := by
          have hp0 : (eP 0 : V) = b₀ := rfl
          rw [Sym2.eq_swap, hp0, ← h0]; exact hF
        have hi := heA 0 i hF'
        have hj0 : j.val = 0 := by rw [hj]
        simp [← hi, hj0] at hforb
      · have hj : j = z1 := eB.injective (Subtype.ext (h1.trans heB_1.symm))
        have hF' : s((eP 1 : V), (eA i : V)) ∈ F_AB := by
          have hp1 : (eP 1 : V) = b₁ := rfl
          rw [Sym2.eq_swap, hp1, ← h1]; exact hF
        have hi := heA 1 i hF'
        have hj1 : j.val = 1 := by rw [hj]
        simp [← hi, hj1] at hforb
    -- Obtain `w_AB` with hole ONLY at `s(b₀, b₁)`:
    obtain ⟨w_AB, hAB_supp, hAB_intraA, hAB_intraB, hAB_le1⟩ :
        ∃ w_AB : Finset V → ℝ≥0,
          (∀ T, w_AB T ≠ 0 → T.card = 3 ∧ T ⊆ A ∪ B ∧ IsCrossTriangle A B T ∧
            ∀ e ∈ triangleEdges T, e ∈ intraEdges A ∪ intraEdges B ∪ (crossEdges A B \ F_AB)) ∧
          (∀ e ∈ intraEdges A, edgeLoad w_AB e = 1 / 2) ∧
          (∀ j₁ j₂ : Fin β, j₁ < j₂ →
            edgeLoad w_AB s((eB j₁ : V), (eB j₂ : V)) =
              if (j₁.val == 0) && (j₂.val == 1) then 0 else 1 / 2) ∧
          (∀ e, edgeLoad w_AB e ≤ 1) := by
      rcases hβ_34 with hB_eq3 | hB_eq4
      · subst hB_eq3
        exact isCrossHolePacking_of_validTwoBlobTableGen hAB
          (wL := fun i₁ i₂ j ↦ if i₁.val == 0 && i₂.val == 1 && j.val == 2 then 1 else 0)
          (wR := fun i j₁ j₂ ↦ if j₁ < j₂ && j₂.val == 2 && i.val != j₁.val then 1 else 0)
          (r := 1) (by decide) eA eB hall_AB
      · subst hB_eq4
        exact isCrossHolePacking_of_validTwoBlobTableGen hAB
          (wL := fun i₁ i₂ j ↦ if i₁.val == 0 && i₂.val == 1 && 2 ≤ j.val then 1 else 0)
          (wR := fun i j₁ j₂ ↦ if !decide (j₁ < j₂) then 0
            else if j₁.val == 2 then 1
            else if j₁.val < 2 && 2 ≤ j₂.val && i.val != j₁.val then 2 else 0)
          (r := 2) (by decide) eA eB hall_AB
    have hAB_hole : ∀ e ∈ intraEdges B,
        edgeLoad w_AB e = if e = s(b₀, b₁) then 0 else 1 / 2 := by
      intro e heB_mem
      induction e using Sym2.ind with
      | _ x y =>
        rcases mem_intraEdges_iff.mp heB_mem with ⟨hxy, hxB, hyB⟩
        let jx := eB.symm ⟨x, hxB⟩
        let jy := eB.symm ⟨y, hyB⟩
        have hjx : (eB jx : V) = x := congrArg Subtype.val (eB.apply_symm_apply _)
        have hjy : (eB jy : V) = y := congrArg Subtype.val (eB.apply_symm_apply _)
        have hj_ne : jx ≠ jy := fun h ↦ hxy (by rw [← hjx, ← hjy, h])
        let j_min := min jx jy
        let j_max := max jx jy
        have hlt_mm : j_min < j_max := by
          rcases lt_or_gt_of_ne hj_ne with h | h <;> simp [j_min, j_max, le_of_lt h, h]
        have hsym_mm : s((eB j_min : V), (eB j_max : V)) = s(x, y) := by
          rcases lt_or_gt_of_ne hj_ne with h | h
          · simp [j_min, j_max, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), hjx, hjy]
          · simp [j_min, j_max, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), hjx, hjy,
              Sym2.eq_swap]
        rw [← hsym_mm, hAB_intraB j_min j_max hlt_mm]
        have hiff : ((j_min.val == 0 && j_max.val == 1) = true) ↔
            s((eB j_min : V), (eB j_max : V)) = s(b₀, b₁) := by
          simp only [Bool.and_eq_true, beq_iff_eq, ← heB_0, ← heB_1, Sym2.eq_iff]
          constructor
          · rintro ⟨h0, h1⟩
            have eq0 : j_min = z0 := Fin.ext h0
            have eq1 : j_max = z1 := Fin.ext h1
            exact Or.inl ⟨by rw [eq0], by rw [eq1]⟩
          · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
            · exact ⟨congrArg Fin.val (eB.injective (Subtype.ext h0)),
                congrArg Fin.val (eB.injective (Subtype.ext h1))⟩
            · have eq1 : j_min = z1 := eB.injective (Subtype.ext h0)
              have eq0 : j_max = z0 := eB.injective (Subtype.ext h1)
              rw [eq1, eq0] at hlt_mm; exact False.elim (by change 1 < 0 at hlt_mm; omega)
        by_cases hc : s((eB j_min : V), (eB j_max : V)) = s(b₀, b₁)
        · simp [hc, hiff.mpr hc]
        · have hcf : (j_min.val == 0 && j_max.val == 1) = false :=
            Bool.eq_false_iff.mpr (fun ht ↦ hc (hiff.mp ht))
          simp [hc, hcf]
    -- Now pick an unmatched vertex `c_* ∈ C` (`F_BC.card ≤ 2 < 3 ≤ C.card`) and form `M₀, M₁`:
    obtain ⟨c_star, hc_star, hc_free⟩ :=
      exists_unhit_of_card_lt hBC hF_BC (by omega)
    let M₀ : Finset (Sym2 V) := insert s(b₀, c_star) F_BC
    let M₁ : Finset (Sym2 V) := insert s(b₁, c_star) F_BC
    have hM₀_sub : M₀ ⊆ crossEdges B C :=
      insert_subset_iff.mpr ⟨(mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩), hF_BC⟩
    have hM₁_sub : M₁ ⊆ crossEdges B C :=
      insert_subset_iff.mpr ⟨(mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₁B, hc_star⟩), hF_BC⟩
    have hM₀_match : IsEdgeMatching M₀ := by
      intro e₁ h₁ e₂ h₂ hne v ⟨hv₁, hv₂⟩
      rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
        · exact hb₀_notC e₂ h₂' hv₂
        · exact hc_free e₂ h₂' hv₂
      · rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · exact hb₀_notC e₁ h₁' hv₁
        · exact hc_free e₁ h₁' hv₁
      · exact hmatch_BC e₁ h₁' e₂ h₂' hne v ⟨hv₁, hv₂⟩
    have hM₁_match : IsEdgeMatching M₁ := by
      intro e₁ h₁ e₂ h₂ hne v ⟨hv₁, hv₂⟩
      rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
        · exact hb₁_notC e₂ h₂' hv₂
        · exact hc_free e₂ h₂' hv₂
      · rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · exact hb₁_notC e₁ h₁' hv₁
        · exact hc_free e₁ h₁' hv₁
      · exact hmatch_BC e₁ h₁' e₂ h₂' hne v ⟨hv₁, hv₂⟩
    obtain ⟨w₀, hw₀⟩ := prop_AB_matching hBC hB3 hC3 (by omega) (by omega)
      (by omega) (by omega) hM₀_sub hM₀_match
    obtain ⟨w₁, hw₁⟩ := prop_AB_matching hBC hB3 hC3 (by omega) (by omega)
      (by omega) (by omega) hM₁_sub hM₁_match
    let T_star : Finset V := {c_star, b₀, b₁}
    have hcb₀ : c_star ≠ b₀ := fun h ↦ Finset.disjoint_right.mp hBC hc_star (h ▸ hb₀B)
    have hcb₁ : c_star ≠ b₁ := fun h ↦ Finset.disjoint_right.mp hBC hc_star (h ▸ hb₁B)
    have hT_edges : triangleEdges T_star = {s(c_star, b₀), s(c_star, b₁), s(b₀, b₁)} :=
      triangleEdges_triple hcb₀ hcb₁ hb01_ne
    have hT_card : T_star.card = 3 := by
      dsimp only [T_star]
      rw [card_insert_of_notMem (by simp [hcb₀, hcb₁]), card_pair hb01_ne]
    let w (T : Finset V) : ℝ≥0 :=
      w_AB T + (1 / 2 : ℝ≥0) * w₀ T + (1 / 2 : ℝ≥0) * w₁ T +
        if T = T_star then (1 / 2 : ℝ≥0) else 0
    have hload_w : ∀ e : Sym2 V,
        edgeLoad w e = edgeLoad w_AB e + (1 / 2 : ℝ≥0) * edgeLoad w₀ e +
          (1 / 2 : ℝ≥0) * edgeLoad w₁ e +
          if e ∈ triangleEdges T_star then (1 / 2 : ℝ≥0) else 0 := by
      intro e
      unfold edgeLoad w
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have hsingle : (∑ T ∈ Finset.univ.filter (fun T ↦ e ∈ triangleEdges T),
          if T = T_star then (1 / 2 : ℝ≥0) else 0) =
          if e ∈ triangleEdges T_star then (1 / 2 : ℝ≥0) else 0 := by
        rw [Finset.sum_filter]
        have hite : ∀ T : Finset V,
            (if e ∈ triangleEdges T then if T = T_star then (1 / 2 : ℝ≥0) else 0 else 0) =
            if T = T_star then (if e ∈ triangleEdges T_star then (1 / 2 : ℝ≥0) else 0) else 0 := by
          intro T; by_cases hT : T = T_star <;> simp [hT]
        simp_rw [hite]; simp
      exact hsingle
    have hAB_out_BC : ∀ e ∈ intraEdges C ∪ crossEdges B C, edgeLoad w_AB e = 0 := by
      intro e he
      unfold edgeLoad; refine Finset.sum_eq_zero fun T hTf ↦ ?_
      by_contra hne
      have hm := (hAB_supp T hne).2.2.2 e (mem_filter.mp hTf).2
      rcases mem_union.mp he with heC | heBC
      · rcases mem_union.mp hm with hIAB | hE1
        · rcases mem_union.mp hIAB with heA | heB
          · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
          · exact Finset.disjoint_left.mp (disjoint_intraEdges hBC) heB heC
        · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC (sdiff_subset hE1)
      · rcases mem_union.mp hm with hIAB | hE1
        · rcases mem_union.mp hIAB with heA | heB
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA heBC
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) heB heBC
        · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) (sdiff_subset hE1) heBC
    have hw0_out_AB : ∀ e ∈ intraEdges A ∪ crossEdges A B, edgeLoad w₀ e = 0 := by
      intro e he
      refine hw₀.edgeLoad_outside_eq_zero fun hm ↦ ?_
      rcases mem_union.mp he with heA | heAB
      · rcases mem_union.mp hm with hIBC | hE2
        · rcases mem_union.mp hIBC with heB | heC
          · exact Finset.disjoint_left.mp (disjoint_intraEdges hAB) heA heB
          · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
        · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA (sdiff_subset hE2)
      · rcases mem_union.mp hm with hIBC | hE2
        · rcases mem_union.mp hIBC with heB | heC
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hAB) heB heAB
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC heAB
        · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) heAB (sdiff_subset hE2)
    have hw1_out_AB : ∀ e ∈ intraEdges A ∪ crossEdges A B, edgeLoad w₁ e = 0 := by
      intro e he
      refine hw₁.edgeLoad_outside_eq_zero fun hm ↦ ?_
      rcases mem_union.mp he with heA | heAB
      · rcases mem_union.mp hm with hIBC | hE2
        · rcases mem_union.mp hIBC with heB | heC
          · exact Finset.disjoint_left.mp (disjoint_intraEdges hAB) heA heB
          · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
        · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA (sdiff_subset hE2)
      · rcases mem_union.mp hm with hIBC | hE2
        · rcases mem_union.mp hIBC with heB | heC
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hAB) heB heAB
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC heAB
        · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) heAB (sdiff_subset hE2)
    have hT_star_edges_in : ∀ e ∈ triangleEdges T_star,
        e ∈ intraEdges B ∪ intraEdges C ∪ (crossEdges B C \ F_BC) := by
      rw [hT_edges]; intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [Sym2.eq_swap]
        exact mem_union_right _ (mem_sdiff.mpr
          ⟨(mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩),
           fun hF ↦ hc_free _ hF (by simp)⟩)
      · rw [Sym2.eq_swap]
        exact mem_union_right _ (mem_sdiff.mpr
          ⟨(mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₁B, hc_star⟩),
           fun hF ↦ hc_free _ hF (by simp)⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_intraEdges_iff.mpr ⟨hb01_ne, hb₀B, hb₁B⟩))
    refine ⟨w, fun T hne ↦ ?_, fun e he ↦ ?_, fun e heB_mem ↦ ?_, fun e ↦ ?_⟩
    · by_cases h1 : w_AB T ≠ 0
      · obtain ⟨hc, hs, hcr, hed⟩ := hAB_supp T h1
        exact ⟨hc, Or.inl ⟨hs, hcr, hed⟩⟩
      · simp only [not_not] at h1
        by_cases h2 : w₀ T ≠ 0
        · obtain ⟨hc, hs, hcr, hed⟩ := (hw₀.mono (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))).1 T h2
          exact ⟨hc, Or.inr ⟨hs, hcr, hed⟩⟩
        · simp only [not_not] at h2
          by_cases h3 : w₁ T ≠ 0
          · obtain ⟨hc, hs, hcr, hed⟩ := (hw₁.mono (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))).1 T h3
            exact ⟨hc, Or.inr ⟨hs, hcr, hed⟩⟩
          · simp only [not_not] at h3
            have hT : T = T_star := by
              by_contra hneT; simp [w, h1, h2, h3, hneT] at hne
            subst hT
            refine ⟨hT_card, Or.inr ⟨?_,
              ⟨⟨b₀, mem_inter.mpr ⟨by simp [T_star], hb₀B⟩⟩,
               ⟨c_star, mem_inter.mpr ⟨by simp [T_star], hc_star⟩⟩⟩,
              hT_star_edges_in⟩⟩
            intro z hz; simp only [T_star, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact mem_union_right _ hc_star
            · exact mem_union_left _ hb₀B
            · exact mem_union_left _ hb₁B
    · rw [hload_w]
      rcases mem_union.mp he with heA | heC
      · have hnotT : e ∉ triangleEdges T_star := by
          rw [hT_edges]; simp only [mem_insert, mem_singleton, not_or]
          refine ⟨fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA ?_,
            fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA ?_,
            fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges hAB) heA
              (h ▸ mem_intraEdges_iff.mpr ⟨hb01_ne, hb₀B, hb₁B⟩)⟩
          · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
          · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₁B, hc_star⟩)
        rw [hAB_intraA e heA, hw0_out_AB e (mem_union_left _ heA),
          hw1_out_AB e (mem_union_left _ heA)]
        simp only [hnotT, ↓reduceIte]; norm_num
      · have hnotT : e ∉ triangleEdges T_star := by
          rw [hT_edges]; simp only [mem_insert, mem_singleton, not_or]
          refine ⟨fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) heC ?_,
            fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) heC ?_,
            fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges hBC)
              (h ▸ mem_intraEdges_iff.mpr ⟨hb01_ne, hb₀B, hb₁B⟩) heC⟩
          · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
          · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₁B, hc_star⟩)
        rw [hAB_out_BC e (mem_union_left _ heC), hw₀.2.1 e (mem_union_right _ heC),
          hw₁.2.1 e (mem_union_right _ heC)]
        simp only [hnotT, ↓reduceIte]; norm_num
    · rw [hload_w, hAB_hole e heB_mem, hw₀.2.1 e (mem_union_left _ heB_mem),
        hw₁.2.1 e (mem_union_left _ heB_mem)]
      by_cases he01 : e = s(b₀, b₁)
      · subst he01
        have hmemT : s(b₀, b₁) ∈ triangleEdges T_star := by rw [hT_edges]; simp
        simp only [↓reduceIte, hmemT]; norm_num
      · have hnotT : e ∉ triangleEdges T_star := by
          rw [hT_edges]; simp only [mem_insert, mem_singleton, not_or]
          refine ⟨fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) heB_mem ?_,
            fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) heB_mem ?_,
            he01⟩
          · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
          · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₁B, hc_star⟩)
        simp only [he01, ↓reduceIte, hnotT]; norm_num
    · rw [hload_w]
      by_cases heT : e ∈ triangleEdges T_star
      · rw [hT_edges] at heT; simp only [mem_insert, mem_singleton] at heT
        rcases heT with rfl | rfl | rfl
        · have he_cr : s(c_star, b₀) ∈ crossEdges B C := by
            rw [Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
          have hw0_z : edgeLoad w₀ s(c_star, b₀) = 0 := by
            refine hw₀.edgeLoad_outside_eq_zero fun hm ↦ ?_
            rcases mem_union.mp hm with hIBC | hE
            · rcases mem_union.mp hIBC with hB' | hC'
              · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) hB' he_cr
              · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) hC' he_cr
            · exact (mem_sdiff.mp hE).2 (by rw [Sym2.eq_swap]; exact mem_insert_self _ _)
          have hmemT : s(c_star, b₀) ∈ triangleEdges T_star := by rw [hT_edges]; simp
          rw [hAB_out_BC _ (mem_union_right _ he_cr), hw0_z]
          simp only [hmemT, ↓reduceIte]
          have hle1 := hw₁.2.2 s(c_star, b₀)
          rw [← NNReal.coe_le_coe] at hle1 ⊢; push_cast at hle1 ⊢; linarith
        · have he_cr : s(c_star, b₁) ∈ crossEdges B C := by
            rw [Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₁B, hc_star⟩)
          have hw1_z : edgeLoad w₁ s(c_star, b₁) = 0 := by
            refine hw₁.edgeLoad_outside_eq_zero fun hm ↦ ?_
            rcases mem_union.mp hm with hIBC | hE
            · rcases mem_union.mp hIBC with hB' | hC'
              · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) hB' he_cr
              · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) hC' he_cr
            · exact (mem_sdiff.mp hE).2 (by rw [Sym2.eq_swap]; exact mem_insert_self _ _)
          have hmemT : s(c_star, b₁) ∈ triangleEdges T_star := by rw [hT_edges]; simp
          rw [hAB_out_BC _ (mem_union_right _ he_cr), hw1_z]
          simp only [hmemT, ↓reduceIte]
          have hle0 := hw₀.2.2 s(c_star, b₁)
          rw [← NNReal.coe_le_coe] at hle0 ⊢; push_cast at hle0 ⊢; linarith
        · have hb01_in : s(b₀, b₁) ∈ intraEdges B := mem_intraEdges_iff.mpr ⟨hb01_ne, hb₀B, hb₁B⟩
          have hmemT : s(b₀, b₁) ∈ triangleEdges T_star := by rw [hT_edges]; simp
          rw [hAB_hole _ hb01_in, hw₀.2.1 _ (mem_union_left _ hb01_in),
            hw₁.2.1 _ (mem_union_left _ hb01_in)]
          simp only [↓reduceIte, hmemT]; norm_num
      · simp only [heT, ↓reduceIte, add_zero]
        by_cases heAB_side : e ∈ intraEdges A ∪ crossEdges A B
        · rw [hw0_out_AB e heAB_side, hw1_out_AB e heAB_side]
          simp only [mul_zero, add_zero]; exact hAB_le1 e
        · by_cases heB_in : e ∈ intraEdges B
          · have he_ne : e ≠ s(b₀, b₁) := fun h ↦ heT (by rw [h, hT_edges]; simp)
            rw [hAB_hole e heB_in, hw₀.2.1 e (mem_union_left _ heB_in),
              hw₁.2.1 e (mem_union_left _ heB_in)]
            simp only [he_ne, ↓reduceIte]; norm_num
          · have hAB_z : edgeLoad w_AB e = 0 := by
              unfold edgeLoad; refine Finset.sum_eq_zero fun T hTf ↦ ?_
              by_contra hne
              have hm := (hAB_supp T hne).2.2.2 e (mem_filter.mp hTf).2
              rcases mem_union.mp hm with hIAB | hE1
              · rcases mem_union.mp hIAB with heA | heB'
                · exact heAB_side (mem_union_left _ heA)
                · exact heB_in heB'
              · exact heAB_side (mem_union_right _ (sdiff_subset hE1))
            rw [hAB_z, zero_add]
            have h0 := hw₀.2.2 e; have h1 := hw₁.2.2 e
            rw [← NNReal.coe_le_coe] at h0 h1 ⊢; push_cast at h0 h1 ⊢; linarith

/-! ### 5. Five-Cycle Combinatorial Packings, Master Pentagon Gluing Theorem, and Proposition 5.4 -/

/-- Combinatorial fractional packing around a 5-cycle of pairwise disjoint blobs `B : Fin 5 → Finset V`
using allowed cross-edges `E i ⊆ crossEdges (B i) (B (i + 1))`: assigns total load `1` to every
intra-blob edge `e ∈ intraEdges (B i)` and load `≤ 1` everywhere! -/
def IsFiveCycleCrossPacking (B : Fin 5 → Finset V) (E : Fin 5 → Finset (Sym2 V))
    (w : Finset V → ℝ≥0) : Prop :=
  (∀ T : Finset V, w T ≠ 0 →
    T.card = 3 ∧ ∃ i : Fin 5, T ⊆ B i ∪ B (i + 1) ∧ IsCrossTriangle (B i) (B (i + 1)) T ∧
      ∀ e ∈ triangleEdges T, e ∈ intraEdges (B i) ∪ intraEdges (B (i + 1)) ∪ E i) ∧
  (∀ i : Fin 5, ∀ e ∈ intraEdges (B i), edgeLoad w e = 1) ∧
  (∀ e : Sym2 V, edgeLoad w e ≤ 1)

private lemma fin5_adj_pair_eq :
    ∀ i k : Fin 5, ((i = k ∧ i + 1 = k + 1) ∨ (i = k + 1 ∧ i + 1 = k)) → i = k := by
  decide

lemma fin5_ne_add_one : ∀ i : Fin 5, i ≠ i + 1 := by decide
lemma fin5_ne_sub_one : ∀ i : Fin 5, i ≠ i - 1 := by decide
lemma fin5_sub_one_add_one : ∀ i : Fin 5, i - 1 + 1 = i := by decide
lemma fin5_sub_two_add_one : ∀ i : Fin 5, i - 2 + 1 = i - 1 := by decide
lemma fin5_add_one_add_one : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
lemma fin5_add_two_add_one : ∀ i : Fin 5, i + 2 + 1 = i - 2 := by decide
lemma fin5_add_one_sub : ∀ i : Fin 5, (i + 1) - i = 1 := by decide
private lemma fin5_sub_add_one : ∀ i : Fin 5, i - (i + 1) = 4 := by decide
lemma fin5_two_mul_add_one_sub : ∀ j : Fin 5, 2 * (j + 1) - 2 * j = 2 := by decide
private lemma fin5_two_mul_sub_add_one : ∀ j : Fin 5, 2 * j - 2 * (j + 1) = 3 := by decide
private lemma fin5_five_cover :
    ∀ i₀ m : Fin 5, m = i₀ ∨ m = i₀ - 1 ∨ m = i₀ - 2 ∨ m = i₀ + 1 ∨ m = i₀ + 2 := by decide

lemma disjoint_fiveCycle_crossEdges {B : Fin 5 → Finset V}
    (hB : ∀ i j : Fin 5, i ≠ j → Disjoint (B i) (B j))
    {i k : Fin 5} (hik : i ≠ k) :
    Disjoint (crossEdges (B i) (B (i + 1))) (crossEdges (B k) (B (k + 1))) := by
  have hii1 : i ≠ i + 1 := fin5_ne_add_one i
  have hkk1 : k ≠ k + 1 := fin5_ne_add_one k
  rw [Finset.disjoint_left]
  intro e hei hek
  induction e using Sym2.ind with
  | _ u v =>
    have huniq : ∀ {a b : Fin 5}, u ∈ B a → u ∈ B b → a = b := fun {a b} ha hb ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hB a b hne) ha hb
    have huniq_v : ∀ {a b : Fin 5}, v ∈ B a → v ∈ B b → a = b := fun {a b} ha hb ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hB a b hne) ha hb
    rcases (mem_crossEdges_iff (hB i (i + 1) hii1)).mp hei with ⟨hui, hvi1⟩ | ⟨hui1, hvi⟩ <;>
    rcases (mem_crossEdges_iff (hB k (k + 1) hkk1)).mp hek with ⟨huk, hvk1⟩ | ⟨huk1, hvk⟩
    · exact hik (fin5_adj_pair_eq i k (Or.inl ⟨huniq hui huk, huniq_v hvi1 hvk1⟩))
    · exact hik (fin5_adj_pair_eq i k (Or.inr ⟨huniq hui huk1, huniq_v hvi1 hvk⟩))
    · exact hik (fin5_adj_pair_eq i k (Or.inr ⟨huniq_v hvi hvk1, huniq hui1 huk⟩))
    · exact hik (fin5_adj_pair_eq i k (Or.inl ⟨huniq_v hvi hvk, huniq hui1 huk1⟩))

lemma disjoint_fiveCycle_intra_cross {B : Fin 5 → Finset V}
    (hB : ∀ i j : Fin 5, i ≠ j → Disjoint (B i) (B j)) (m i : Fin 5) :
    Disjoint (intraEdges (B m)) (crossEdges (B i) (B (i + 1))) := by
  have hii1 : i ≠ i + 1 := fin5_ne_add_one i
  by_cases hmi : m = i
  · subst hmi; exact disjoint_intraEdges_crossEdges_self_left (hB m (m + 1) hii1)
  · by_cases hmi1 : m = i + 1
    · subst hmi1; exact disjoint_intraEdges_crossEdges_self_right (hB i (i + 1) hii1)
    · exact disjoint_intraEdges_crossEdges (hB m i hmi) (hB m (i + 1) hmi1)

/-- Builder 1 for `IsFiveCycleCrossPacking`: sums 5 pairwise `IsCrossHalfPacking`s around `Fin 5`. -/
lemma fiveCyclePacking_of_pairwise {B : Fin 5 → Finset V}
    (hB : ∀ i j : Fin 5, i ≠ j → Disjoint (B i) (B j))
    {E : Fin 5 → Finset (Sym2 V)}
    (hE : ∀ i : Fin 5, E i ⊆ crossEdges (B i) (B (i + 1)))
    {w : Fin 5 → Finset V → ℝ≥0}
    (hw : ∀ i : Fin 5, IsCrossHalfPacking (B i) (B (i + 1)) (E i) (w i)) :
    IsFiveCycleCrossPacking B E (fun T ↦ ∑ i : Fin 5, w i T) := by
  have hload_sum : ∀ e : Sym2 V, edgeLoad (fun T ↦ ∑ i : Fin 5, w i T) e =
      ∑ i : Fin 5, edgeLoad (w i) e := by
    intro e; unfold edgeLoad; exact Finset.sum_comm
  have hintra1 : ∀ m : Fin 5, ∀ e ∈ intraEdges (B m),
      edgeLoad (fun T ↦ ∑ i : Fin 5, w i T) e = 1 := by
    intro m e hem
    rw [hload_sum]
    have hnot : ∀ i : Fin 5, i ≠ m → i ≠ m - 1 → edgeLoad (w i) e = 0 := by
      intro i him him1
      have hmi1 : m ≠ i + 1 := fun h ↦ him1 (by rw [h, add_sub_cancel_right])
      refine (hw i).edgeLoad_outside_eq_zero fun hm ↦ ?_
      rcases mem_union.mp hm with hI | hEi
      · rcases mem_union.mp hI with hi | hi1
        · exact Finset.disjoint_left.mp (disjoint_intraEdges (hB m i him.symm)) hem hi
        · exact Finset.disjoint_left.mp (disjoint_intraEdges (hB m (i + 1) hmi1)) hem hi1
      · exact Finset.disjoint_left.mp (disjoint_fiveCycle_intra_cross hB m i) hem (hE i hEi)
    have hm_ne : m ≠ m - 1 := fin5_ne_sub_one m
    rw [← Finset.add_sum_erase _ _ (mem_univ m),
      ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hm_ne.symm, mem_univ (m - 1)⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase m).erase (m - 1), edgeLoad (w i) e = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [mem_erase, mem_erase] at hi
      exact hnot i hi.2.1 hi.1
    have h1 : edgeLoad (w m) e = 1 / 2 := (hw m).2.1 e (mem_union_left _ hem)
    have h2 : edgeLoad (w (m - 1)) e = 1 / 2 :=
      (hw (m - 1)).2.1 e (mem_union_right _ (by rw [fin5_sub_one_add_one m]; exact hem))
    rw [hrest, add_zero, h1, h2]; norm_num
  refine ⟨fun T hne ↦ ?_, hintra1, fun e ↦ ?_⟩
  · obtain ⟨i, _, hwi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hc, hs, hcr, hed⟩ := (hw i).1 T hwi
    exact ⟨hc, i, hs, hcr, hed⟩
  · by_cases hI_ex : ∃ m : Fin 5, e ∈ intraEdges (B m)
    · obtain ⟨m, hem⟩ := hI_ex
      rw [hintra1 m e hem]
    · rw [hload_sum]
      by_cases hC_ex : ∃ k : Fin 5, e ∈ crossEdges (B k) (B (k + 1))
      · obtain ⟨k, hek⟩ := hC_ex
        rw [Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun h ↦ False.elim (h (mem_univ _)))]
        · exact (hw k).2.2 e
        · refine (hw i).edgeLoad_outside_eq_zero fun hm ↦ ?_
          rcases mem_union.mp hm with hI | hEi
          · rcases mem_union.mp hI with hi | hi1
            · exact hI_ex ⟨i, hi⟩
            · exact hI_ex ⟨i + 1, hi1⟩
          · exact Finset.disjoint_left.mp (disjoint_fiveCycle_crossEdges hB hik) (hE i hEi) hek
      · rw [Finset.sum_eq_zero fun i _ ↦ ?_]; exact zero_le
        refine (hw i).edgeLoad_outside_eq_zero fun hm ↦ ?_
        rcases mem_union.mp hm with hI | hEi
        · rcases mem_union.mp hI with hi | hi1
          · exact hI_ex ⟨i, hi⟩
          · exact hI_ex ⟨i + 1, hi1⟩
        · exact hC_ex ⟨i, hE i hEi⟩

/-- Builder 2 for `IsFiveCycleCrossPacking` (`2 + 2 + 1 = 5` decomposition around a `2`-blob `B i₀`):
combines two `IsThreeBlobPacking`s sharing `B i₀` (`(B i₀, B (i₀ - 1), B (i₀ - 2))` and
`(B i₀, B (i₀ + 1), B (i₀ + 2))`) with one `IsCrossHalfPacking` on `(B (i₀ + 2), B (i₀ - 2))`! -/
lemma fiveCyclePacking_of_two_three_one {B : Fin 5 → Finset V}
    (hB : ∀ i j : Fin 5, i ≠ j → Disjoint (B i) (B j))
    {E : Fin 5 → Finset (Sym2 V)}
    (hE : ∀ i : Fin 5, E i ⊆ crossEdges (B i) (B (i + 1)))
    (i₀ : Fin 5)
    {wL wR wOpp : Finset V → ℝ≥0}
    (hwL : IsThreeBlobPacking (B i₀) (B (i₀ - 1)) (B (i₀ - 2)) (E (i₀ - 1)) (E (i₀ - 2)) wL)
    (hwR : IsThreeBlobPacking (B i₀) (B (i₀ + 1)) (B (i₀ + 2)) (E i₀) (E (i₀ + 1)) wR)
    (hwOpp : IsCrossHalfPacking (B (i₀ + 2)) (B (i₀ - 2)) (E (i₀ + 2)) wOpp) :
    IsFiveCycleCrossPacking B E (fun T ↦ wL T + wR T + wOpp T) := by
  have heq_m1 : i₀ - 1 + 1 = i₀ := fin5_sub_one_add_one i₀
  have heq_m2 : i₀ - 2 + 1 = i₀ - 1 := fin5_sub_two_add_one i₀
  have heq_p1 : i₀ + 1 + 1 = i₀ + 2 := fin5_add_one_add_one i₀
  have heq_p2 : i₀ + 2 + 1 = i₀ - 2 := fin5_add_two_add_one i₀
  have hload3 : ∀ e : Sym2 V, edgeLoad (fun T ↦ wL T + wR T + wOpp T) e =
      edgeLoad wL e + edgeLoad wR e + edgeLoad wOpp e := by
    intro e; unfold edgeLoad; simp only [Finset.sum_add_distrib]
  -- Helper that every edge in `wL` belongs to intra `{i₀, i₀-1, i₀-2}` or cross `{i₀-1, i₀-2}`:
  have hL_out : ∀ {e : Sym2 V},
      (∀ m ∈ ({i₀, i₀ - 1, i₀ - 2} : Finset (Fin 5)), e ∉ intraEdges (B m)) →
      e ∉ crossEdges (B (i₀ - 1)) (B (i₀ - 1 + 1)) →
      e ∉ crossEdges (B (i₀ - 2)) (B (i₀ - 2 + 1)) →
      edgeLoad wL e = 0 := by
    intro e hI hC1 hC2
    refine hwL.edgeLoad_outside_eq_zero fun hm ↦ ?_
    rcases mem_union.mp hm with hm1 | hE2
    · rcases mem_union.mp hm1 with hm2 | hE1
      · rcases mem_union.mp hm2 with hm3 | hIc
        · rcases mem_union.mp hm3 with hIa | hIb
          · exact hI i₀ (by simp) hIa
          · exact hI (i₀ - 1) (by simp) hIb
        · exact hI (i₀ - 2) (by simp) hIc
      · exact hC1 (hE (i₀ - 1) hE1)
    · exact hC2 (hE (i₀ - 2) hE2)
  have hR_out : ∀ {e : Sym2 V},
      (∀ m ∈ ({i₀, i₀ + 1, i₀ + 2} : Finset (Fin 5)), e ∉ intraEdges (B m)) →
      e ∉ crossEdges (B i₀) (B (i₀ + 1)) →
      e ∉ crossEdges (B (i₀ + 1)) (B (i₀ + 1 + 1)) →
      edgeLoad wR e = 0 := by
    intro e hI hC1 hC2
    refine hwR.edgeLoad_outside_eq_zero fun hm ↦ ?_
    rcases mem_union.mp hm with hm1 | hE2
    · rcases mem_union.mp hm1 with hm2 | hE1
      · rcases mem_union.mp hm2 with hm3 | hIc
        · rcases mem_union.mp hm3 with hIa | hIb
          · exact hI i₀ (by simp) hIa
          · exact hI (i₀ + 1) (by simp) hIb
        · exact hI (i₀ + 2) (by simp) hIc
      · exact hC1 (hE i₀ hE1)
    · exact hC2 (hE (i₀ + 1) hE2)
  have hO_out : ∀ {e : Sym2 V},
      (∀ m ∈ ({i₀ + 2, i₀ - 2} : Finset (Fin 5)), e ∉ intraEdges (B m)) →
      e ∉ crossEdges (B (i₀ + 2)) (B (i₀ + 2 + 1)) →
      edgeLoad wOpp e = 0 := by
    intro e hI hC
    refine hwOpp.edgeLoad_outside_eq_zero fun hm ↦ ?_
    rcases mem_union.mp hm with hm1 | hEO
    · rcases mem_union.mp hm1 with h1 | h2
      · exact hI (i₀ + 2) (by simp) h1
      · exact hI (i₀ - 2) (by simp) h2
    · exact hC (hE (i₀ + 2) hEO)
  have hintra_eq1 : ∀ m : Fin 5, ∀ e ∈ intraEdges (B m),
      edgeLoad (fun T ↦ wL T + wR T + wOpp T) e = 1 := by
    intro m e hem
    rw [hload3]
    have hno_cr : ∀ k : Fin 5, e ∉ crossEdges (B k) (B (k + 1)) := fun k hk ↦
      Finset.disjoint_left.mp (disjoint_fiveCycle_intra_cross hB m k) hem hk
    have hno_in : ∀ k : Fin 5, k ≠ m → e ∉ intraEdges (B k) := fun k hkm hk ↦
      Finset.disjoint_left.mp (disjoint_intraEdges (hB m k hkm.symm)) hem hk
    rcases fin5_five_cover i₀ m with hEq | hEq | hEq | hEq | hEq
    · subst hEq
      have hO0 : edgeLoad wOpp e = 0 := hO_out
        (fun k hk ↦ hno_in k (by clear * - hk; revert m k hk; decide)) (hno_cr _)
      rw [hwL.2.1 e (mem_union_left _ hem), hwR.2.1 e (mem_union_left _ hem), hO0]; norm_num
    · rw [hEq] at hem hno_in
      have hR0 : edgeLoad wR e = 0 := hR_out
        (fun k hk ↦ hno_in k (by clear * - hk; revert i₀ k hk; decide)) (hno_cr _) (hno_cr _)
      have hO0 : edgeLoad wOpp e = 0 := hO_out
        (fun k hk ↦ hno_in k (by clear * - hk; revert i₀ k hk; decide)) (hno_cr _)
      rw [hwL.2.2.1 e hem, hR0, hO0]; norm_num
    · rw [hEq] at hem hno_in
      have hR0 : edgeLoad wR e = 0 := hR_out
        (fun k hk ↦ hno_in k (by clear * - hk; revert i₀ k hk; decide)) (hno_cr _) (hno_cr _)
      rw [hwL.2.1 e (mem_union_right _ hem), hR0, hwOpp.2.1 e (mem_union_right _ hem)]; norm_num
    · rw [hEq] at hem hno_in
      have hL0 : edgeLoad wL e = 0 := hL_out
        (fun k hk ↦ hno_in k (by clear * - hk; revert i₀ k hk; decide)) (hno_cr _) (hno_cr _)
      have hO0 : edgeLoad wOpp e = 0 := hO_out
        (fun k hk ↦ hno_in k (by clear * - hk; revert i₀ k hk; decide)) (hno_cr _)
      rw [hL0, hwR.2.2.1 e hem, hO0]; norm_num
    · rw [hEq] at hem hno_in
      have hL0 : edgeLoad wL e = 0 := hL_out
        (fun k hk ↦ hno_in k (by clear * - hk; revert i₀ k hk; decide)) (hno_cr _) (hno_cr _)
      rw [hL0, hwR.2.1 e (mem_union_right _ hem), hwOpp.2.1 e (mem_union_left _ hem)]; norm_num
  refine ⟨fun T hne ↦ ?_, hintra_eq1, fun e ↦ ?_⟩
  · by_cases h1 : wL T ≠ 0
    · obtain ⟨hc, hcase⟩ := hwL.1 T h1
      rcases hcase with ⟨hs, ⟨hA, hB'⟩, hed⟩ | ⟨hs, ⟨hB', hC⟩, hed⟩
      · refine ⟨hc, i₀ - 1, ?_, ⟨hB', by rwa [heq_m1]⟩, ?_⟩
        · rw [heq_m1, union_comm]; exact hs
        · intro e' he'; rw [heq_m1, union_comm (intraEdges (B (i₀ - 1)))]; exact hed e' he'
      · refine ⟨hc, i₀ - 2, ?_, ⟨hC, by rwa [heq_m2]⟩, ?_⟩
        · rw [heq_m2, union_comm]; exact hs
        · intro e' he'; rw [heq_m2, union_comm (intraEdges (B (i₀ - 2)))]; exact hed e' he'
    · simp only [not_not] at h1
      by_cases h2 : wR T ≠ 0
      · obtain ⟨hc, hcase⟩ := hwR.1 T h2
        rcases hcase with ⟨hs, hcr, hed⟩ | ⟨hs, hcr, hed⟩
        · exact ⟨hc, i₀, hs, hcr, hed⟩
        · refine ⟨hc, i₀ + 1, ?_, ?_, ?_⟩
          · rw [heq_p1]; exact hs
          · rw [heq_p1]; exact hcr
          · intro e' he'; rw [heq_p1]; exact hed e' he'
      · simp only [not_not] at h2
        have h3 : wOpp T ≠ 0 := fun h0 ↦ hne (by simp [h1, h2, h0])
        obtain ⟨hc, hs, hcr, hed⟩ := hwOpp.1 T h3
        refine ⟨hc, i₀ + 2, ?_, ?_, ?_⟩
        · rw [heq_p2]; exact hs
        · rw [heq_p2]; exact hcr
        · intro e' he'; rw [heq_p2]; exact hed e' he'
  · by_cases hI_ex : ∃ m : Fin 5, e ∈ intraEdges (B m)
    · obtain ⟨m, hem⟩ := hI_ex
      rw [hintra_eq1 m e hem]
    · have hnoI : ∀ m : Fin 5, e ∉ intraEdges (B m) := fun m hm ↦ hI_ex ⟨m, hm⟩
      rw [hload3]
      by_cases hC_ex : ∃ k : Fin 5, e ∈ crossEdges (B k) (B (k + 1))
      · obtain ⟨k, hek⟩ := hC_ex
        have hnoC : ∀ j : Fin 5, j ≠ k → e ∉ crossEdges (B j) (B (j + 1)) := fun j hjk hj ↦
          Finset.disjoint_left.mp (disjoint_fiveCycle_crossEdges hB hjk) hj hek
        rcases fin5_five_cover i₀ k with hEq | hEq | hEq | hEq | hEq
        · subst hEq
          rw [hL_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert k; decide)) (hnoC _ (by clear * -; revert k; decide)),
            hO_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert k; decide)), zero_add, add_zero]
          exact hwR.2.2.2 e
        · rw [hEq] at hnoC
          rw [hR_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)) (hnoC _ (by clear * -; revert i₀; decide)),
            hO_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)), add_zero, add_zero]
          exact hwL.2.2.2 e
        · rw [hEq] at hnoC
          rw [hR_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)) (hnoC _ (by clear * -; revert i₀; decide)),
            hO_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)), add_zero, add_zero]
          exact hwL.2.2.2 e
        · rw [hEq] at hnoC
          rw [hL_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)) (hnoC _ (by clear * -; revert i₀; decide)),
            hO_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)), zero_add, add_zero]
          exact hwR.2.2.2 e
        · rw [hEq] at hnoC
          rw [hL_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)) (hnoC _ (by clear * -; revert i₀; decide)),
            hR_out (fun m _ ↦ hnoI m) (hnoC _ (by clear * -; revert i₀; decide)) (hnoC _ (by clear * -; revert i₀; decide)),
            zero_add, zero_add]
          exact hwOpp.2.2 e
      · have hnoC : ∀ j : Fin 5, e ∉ crossEdges (B j) (B (j + 1)) := fun j hj ↦ hC_ex ⟨j, hj⟩
        rw [hL_out (fun m _ ↦ hnoI m) (hnoC _) (hnoC _),
          hR_out (fun m _ ↦ hnoI m) (hnoC _) (hnoC _),
          hO_out (fun m _ ↦ hnoI m) (hnoC _)]
        norm_num

/-- **Master Pentagon Cycle-Gluing Lower Bound (`0` `sorry`s)**:
Given pairwise disjoint blobs `A : Fin 5 → Finset V` in `G : SimpleGraph V`, edge-disjoint extra
red/blue triangle packings `P_R, P_B` avoiding all intra-blob edges `intraEdges (A i)`, a red
5-cycle cross-packing `w_R0` on `A` avoiding `E_used := (P_R ∪ P_B).biUnion triangleEdges`, and a
blue 5-cycle cross-packing `w_B0` on `j ↦ A (2 * j)` avoiding `E_used`, we obtain:
$$\operatorname{fpack}(G) \ge 3 \sum_{i \in \mathrm{Fin}\, 5} \binom{|A_i|}{2} + 3 (|P_R| + |P_B|).$$ -/
theorem fpack_pentagon_gluing_lower (G : SimpleGraph V)
    (A : Fin 5 → Finset V) (hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j))
    (P_R P_B : Finset (Finset V))
    (hPR_clq : ∀ T ∈ P_R, G.IsNClique 3 T)
    (hPB_clq : ∀ T ∈ P_B, Gᶜ.IsNClique 3 T)
    (hPR_disj : ∀ T₁ ∈ P_R, ∀ T₂ ∈ P_R, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂))
    (hPB_disj : ∀ T₁ ∈ P_B, ∀ T₂ ∈ P_B, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂))
    (hP_no_intra : ∀ T ∈ P_R ∪ P_B, ∀ i : Fin 5, Disjoint (triangleEdges T) (intraEdges (A i)))
    (E_R E_B : Fin 5 → Finset (Sym2 V))
    (hER : ∀ i : Fin 5, ∀ e ∈ E_R i,
      e ∈ crossEdges (A i) (A (i + 1)) ∧ e ∈ G.edgeSet ∧
      e ∉ (P_R ∪ P_B).biUnion triangleEdges)
    (hEB : ∀ j : Fin 5, ∀ e ∈ E_B j,
      e ∈ crossEdges (A (2 * j)) (A (2 * (j + 1))) ∧ e ∈ Gᶜ.edgeSet ∧
      e ∉ (P_R ∪ P_B).biUnion triangleEdges)
    {w_R0 w_B0 : Finset V → ℝ≥0}
    (hwR0 : IsFiveCycleCrossPacking A E_R w_R0)
    (hwB0 : IsFiveCycleCrossPacking (fun j : Fin 5 ↦ A (2 * j)) E_B w_B0) :
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) +
      3 * ((P_R.card + P_B.card : ℕ) : ℝ) ≤ fpack G := by
  classical
  -- Reusable monochromatic half-gluing lemma applied to `(G, A, P_R, E_R, w_R0)` and
  -- `(Gᶜ, fun j ↦ A (2 * j), P_B, E_B, w_B0)`:
  let E_used : Finset (Sym2 V) := (P_R ∪ P_B).biUnion triangleEdges
  have hhalf : ∀ (H : SimpleGraph V) (B : Fin 5 → Finset V)
      (hB_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (B i) (B j))
      (P : Finset (Finset V))
      (hP_clq : ∀ T ∈ P, H.IsNClique 3 T)
      (hP_disj : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂))
      (hP_sub_used : P.biUnion triangleEdges ⊆ E_used)
      (hused_no_intra : ∀ i : Fin 5, Disjoint E_used (intraEdges (B i)))
      (E : Fin 5 → Finset (Sym2 V))
      (hE_ok : ∀ i : Fin 5, ∀ e ∈ E i,
        e ∈ crossEdges (B i) (B (i + 1)) ∧ e ∈ H.edgeSet ∧ e ∉ E_used)
      (w0 : Finset V → ℝ≥0)
      (hw0 : IsFiveCycleCrossPacking B E w0),
      ((∑ i : Fin 5, ((intraEdges (B i)).filter (fun e ↦ e ∈ H.edgeSet)).card : ℕ) : ℝ) +
        (P.card : ℝ) ≤ nuStar H := by
    intro H B hB_disj P hP_clq hP_disj hP_sub_used hused_no_intra E hE_ok w0 hw0
    let w_filt (T : Finset V) : ℝ≥0 := if H.IsNClique 3 T then w0 T else 0
    let w_P (T : Finset V) : ℝ≥0 := if T ∈ P then 1 else 0
    let w (T : Finset V) : ℝ≥0 := w_filt T + w_P T
    have hw_pack : IsFractionalTrianglePacking H w := by
      refine ⟨fun T hne ↦ ?_, fun e ↦ ?_⟩
      · by_cases hf : w_filt T ≠ 0
        · by_contra hnc; simp [w_filt, hnc] at hf
        · simp only [not_not] at hf
          have hp : T ∈ P := by
            by_contra hnp; simp [w, hf, w_P, hnp] at hne
          exact hP_clq T hp
      · have hsplit : edgeLoad w e = edgeLoad w_filt e + edgeLoad w_P e := by
          unfold edgeLoad w; exact Finset.sum_add_distrib
        rw [hsplit]
        by_cases he_used : e ∈ E_used
        · -- `w0` puts `0` on `E_used`, so `edgeLoad w_filt e = 0`:
          have hf0 : edgeLoad w_filt e = 0 := by
            unfold edgeLoad; refine Finset.sum_eq_zero fun T hTf ↦ ?_
            by_contra hne
            have hw0_ne : w0 T ≠ 0 := fun h0 ↦ hne (by simp [w_filt, h0])
            obtain ⟨_, i, _, _, hed⟩ := hw0.1 T hw0_ne
            have hm := hed e (mem_filter.mp hTf).2
            rcases mem_union.mp hm with hI | hEi
            · rcases mem_union.mp hI with hi | hi1
              · exact Finset.disjoint_left.mp (hused_no_intra i) he_used hi
              · exact Finset.disjoint_left.mp (hused_no_intra (i + 1)) he_used hi1
            · exact (hE_ok i e hEi).2.2 he_used
          rw [hf0, zero_add]
          -- And `P` is pairwise edge-disjoint, so at most `1` triangle in `P` contains `e`:
          unfold edgeLoad w_P
          rw [← Finset.sum_filter]
          have hcard_le1 : ((Finset.univ.filter (fun T ↦ e ∈ triangleEdges T)).filter
              (fun T ↦ T ∈ P)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun T₁ h₁ T₂ h₂ ↦ ?_
            simp only [mem_filter, mem_univ, true_and] at h₁ h₂
            by_contra hne
            exact Finset.disjoint_left.mp (hP_disj T₁ h₁.2 T₂ h₂.2 hne) h₁.1 h₂.1
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard_le1
        · -- `e ∉ E_used`, so `edgeLoad w_P e = 0` and `edgeLoad w_filt e ≤ edgeLoad w0 e ≤ 1`:
          have hp0 : edgeLoad w_P e = 0 := by
            unfold edgeLoad w_P; refine Finset.sum_eq_zero fun T hTf ↦ ?_
            by_cases hTP : T ∈ P
            · exact False.elim (he_used (hP_sub_used (mem_biUnion.mpr ⟨T, hTP, (mem_filter.mp hTf).2⟩)))
            · simp [hTP]
          rw [hp0, add_zero]
          refine (Finset.sum_le_sum fun T _ ↦ ?_).trans (hw0.2.2 e)
          dsimp only [w_filt]; split_ifs <;> simp
    -- Now bound `fractionalWeight w = fractionalWeight w_filt + fractionalWeight w_P`:
    have hfw_split : fractionalWeight w = fractionalWeight w_filt + fractionalWeight w_P := by
      unfold fractionalWeight w; push_cast; exact Finset.sum_add_distrib
    have hfw_P : fractionalWeight w_P = (P.card : ℝ) := by
      unfold fractionalWeight w_P
      have hite : ∀ T : Finset V, ((if T ∈ P then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) =
          if T ∈ P then (1 : ℝ) else 0 := fun T ↦ by by_cases h : T ∈ P <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Double-count `w_filt` against `IH := univ.biUnion (fun i ↦ (intraEdges (B i)).filter (· ∈ H.edgeSet))`:
    let IH_i (i : Fin 5) : Finset (Sym2 V) := (intraEdges (B i)).filter (fun e ↦ e ∈ H.edgeSet)
    let IH : Finset (Sym2 V) := Finset.univ.biUnion IH_i
    have hIH_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (IH_i i) (IH_i j) := fun i j hij ↦
      (disjoint_intraEdges (hB_disj i j hij)).mono (filter_subset _ _) (filter_subset _ _)
    have hIH_card : IH.card = ∑ i : Fin 5, (IH_i i).card :=
      Finset.card_biUnion (fun i _ j _ hij ↦ hIH_disj i j hij)
    -- Helper: any 3-element cross-triangle `T ⊆ X ∪ Y` (`Disjoint X Y`, `IsCrossTriangle X Y T`)
    -- contains at most ONE intra-blob edge in `intraEdges X ∪ intraEdges Y`!
    have huniq_intra : ∀ {X Y : Finset V} (hXY : Disjoint X Y) {T : Finset V}
        (hc3 : T.card = 3) (hsub : T ⊆ X ∪ Y) (hcr : IsCrossTriangle X Y T)
        {e₁ e₂ : Sym2 V},
        e₁ ∈ triangleEdges T → e₂ ∈ triangleEdges T →
        e₁ ∈ intraEdges X ∪ intraEdges Y → e₂ ∈ intraEdges X ∪ intraEdges Y → e₁ = e₂ := by
      intro X Y hXY T hc3 hsub ⟨⟨xA, hxA⟩, ⟨yB, hyB⟩⟩ e₁ e₂ he₁T he₂T he₁I he₂I
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rcases mem_triangleEdges_iff.mp he₁T with ⟨huv₁, hu₁T, hv₁T⟩
          rcases mem_triangleEdges_iff.mp he₂T with ⟨huv₂, hu₂T, hv₂T⟩
          have hTX_le2 : (T ∩ X).card ≤ 2 := by
            have hy_not : yB ∉ T ∩ X := fun h ↦
              Finset.disjoint_left.mp hXY (mem_inter.mp h).2 (mem_inter.mp hyB).2
            have hs : T ∩ X ⊆ T.erase yB := fun z hz ↦
              mem_erase.mpr ⟨fun h ↦ hy_not (h ▸ hz), (mem_inter.mp hz).1⟩
            have := Finset.card_le_card hs
            rw [card_erase_of_mem (mem_inter.mp hyB).1, hc3] at this; exact this
          have hTY_le2 : (T ∩ Y).card ≤ 2 := by
            have hx_not : xA ∉ T ∩ Y := fun h ↦
              Finset.disjoint_left.mp hXY (mem_inter.mp hxA).2 (mem_inter.mp h).2
            have hs : T ∩ Y ⊆ T.erase xA := fun z hz ↦
              mem_erase.mpr ⟨fun h ↦ hx_not (h ▸ hz), (mem_inter.mp hz).1⟩
            have := Finset.card_le_card hs
            rw [card_erase_of_mem (mem_inter.mp hxA).1, hc3] at this; exact this
          have hpair_eq : ∀ {S : Finset V}, (T ∩ S).card ≤ 2 →
              u₁ ∈ S → v₁ ∈ S → u₂ ∈ S → v₂ ∈ S → s(u₁, v₁) = s(u₂, v₂) := by
            intro S hle hu₁S hv₁S hu₂S hv₂S
            have hEq1 : ({u₁, v₁} : Finset V) = T ∩ S :=
              Finset.eq_of_subset_of_card_le
                (fun z hz ↦ by simp at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
                (by rw [card_pair huv₁]; exact hle)
            have hEq2 : ({u₂, v₂} : Finset V) = T ∩ S :=
              Finset.eq_of_subset_of_card_le
                (fun z hz ↦ by simp at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
                (by rw [card_pair huv₂]; exact hle)
            have hp : ({u₁, v₁} : Finset V) = {u₂, v₂} := hEq1.trans hEq2.symm
            have h1 : u₁ ∈ ({u₂, v₂} : Finset V) := hp ▸ by simp
            have h2 : v₁ ∈ ({u₂, v₂} : Finset V) := hp ▸ by simp
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h
            · exact False.elim (huv₁ h.symm)
            · rw [h]
            · rw [h, Sym2.eq_swap]
            · exact False.elim (huv₁ h.symm)
          have hno_both : ∀ {X' Y' : Finset V}, Disjoint X' Y' →
              u₁ ∈ X' → v₁ ∈ X' → u₂ ∈ Y' → v₂ ∈ Y' → False := by
            intro X' Y' hd' h1x h1y h2x h2y
            have hd : Disjoint (T ∩ X') (T ∩ Y') := hd'.mono inter_subset_right inter_subset_right
            have hc1 : 2 ≤ (T ∩ X').card := (card_pair huv₁) ▸ Finset.card_le_card
              (fun z hz ↦ by simp at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
            have hc2 : 2 ≤ (T ∩ Y').card := (card_pair huv₂) ▸ Finset.card_le_card
              (fun z hz ↦ by simp at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
            have h4 : (T ∩ X').card + (T ∩ Y').card ≤ T.card := by
              rw [← card_union_of_disjoint hd]
              exact Finset.card_le_card (union_subset inter_subset_left inter_subset_left)
            omega
          rcases mem_union.mp he₁I with h1X | h1Y <;> rcases mem_union.mp he₂I with h2X | h2Y
          · rcases mem_intraEdges_iff.mp h1X with ⟨_, a1, b1⟩
            rcases mem_intraEdges_iff.mp h2X with ⟨_, a2, b2⟩
            exact hpair_eq hTX_le2 a1 b1 a2 b2
          · rcases mem_intraEdges_iff.mp h1X with ⟨_, a1, b1⟩
            rcases mem_intraEdges_iff.mp h2Y with ⟨_, a2, b2⟩
            exact False.elim (hno_both hXY a1 b1 a2 b2)
          · rcases mem_intraEdges_iff.mp h1Y with ⟨_, a1, b1⟩
            rcases mem_intraEdges_iff.mp h2X with ⟨_, a2, b2⟩
            exact False.elim (hno_both hXY.symm a1 b1 a2 b2)
          · rcases mem_intraEdges_iff.mp h1Y with ⟨_, a1, b1⟩
            rcases mem_intraEdges_iff.mp h2Y with ⟨_, a2, b2⟩
            exact hpair_eq hTY_le2 a1 b1 a2 b2
    -- Every `e ∈ IH` has `edgeLoad w_filt e = 1`!
    have hIH_load1 : ∀ e ∈ IH, edgeLoad w_filt e = 1 := by
      intro e heIH
      obtain ⟨m, _, hem⟩ := mem_biUnion.mp heIH
      rcases mem_filter.mp hem with ⟨hem_intra, hem_H⟩
      have hclq_of_w0 : ∀ T : Finset V, e ∈ triangleEdges T → w0 T ≠ 0 → H.IsNClique 3 T := by
        intro T heT hw0_ne
        obtain ⟨hc3, i, hsub, hcr, hed⟩ := hw0.1 T hw0_ne
        have hii1 : i ≠ i + 1 := fin5_ne_add_one i
        have he_sub : e ∈ intraEdges (B i) ∪ intraEdges (B (i + 1)) := by
          rcases mem_union.mp (hed e heT) with hIe | hEe
          · exact hIe
          · exact False.elim (Finset.disjoint_left.mp (disjoint_fiveCycle_intra_cross hB_disj m i)
              hem_intra (hE_ok i e hEe).1)
        refine ⟨fun u hu v hv huv ↦ ?_, hc3⟩
        have huv_in : s(u, v) ∈ triangleEdges T := mem_triangleEdges_iff.mpr ⟨huv, hu, hv⟩
        by_cases heq : s(u, v) = e
        · have huv_H : s(u, v) ∈ H.edgeSet := heq ▸ hem_H
          exact huv_H
        · rcases mem_union.mp (hed s(u, v) huv_in) with hI | hEi
          · exact False.elim (heq (huniq_intra (hB_disj i (i + 1) hii1) hc3 hsub hcr huv_in heT hI he_sub))
          · exact (hE_ok i s(u, v) hEi).2.1
      have heq_sum : edgeLoad w_filt e = edgeLoad w0 e := by
        unfold edgeLoad
        refine Finset.sum_congr rfl fun T hTf ↦ ?_
        by_cases hw0_z : w0 T = 0
        · simp [w_filt, hw0_z]
        · have hc3 := hclq_of_w0 T (mem_filter.mp hTf).2 hw0_z
          simp [w_filt, hc3]
      rw [heq_sum, hw0.2.1 m e hem_intra]
    have hle_fw : ((IH.card : ℕ) : ℝ) ≤ fractionalWeight w_filt := by
      have hsum1 : ((IH.card : ℕ) : ℝ) = ∑ e ∈ IH, (edgeLoad w_filt e : ℝ) := by
        calc ((IH.card : ℕ) : ℝ)
            = ∑ _ ∈ IH, (1 : ℝ) := by simp
          _ = ∑ e ∈ IH, (edgeLoad w_filt e : ℝ) :=
              Finset.sum_congr rfl (fun e he ↦ by simp [hIH_load1 e he])
      rw [hsum1]
      unfold edgeLoad fractionalWeight
      simp_rw [NNReal.coe_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      by_cases hwf : w_filt T = 0
      · simp [hwf]
      · have hw0_ne : w0 T ≠ 0 := fun h0 ↦ hwf (by simp [w_filt, h0])
        obtain ⟨hc3, i, hsub, hcr, hed⟩ := hw0.1 T hw0_ne
        have hii1 : i ≠ i + 1 := fin5_ne_add_one i
        have hcard_le1 : (IH.filter (fun e ↦ e ∈ triangleEdges T)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
          rcases mem_filter.mp he₁ with ⟨he₁IH, he₁T⟩
          rcases mem_filter.mp he₂ with ⟨he₂IH, he₂T⟩
          obtain ⟨m₁, _, hm₁⟩ := mem_biUnion.mp he₁IH
          obtain ⟨m₂, _, hm₂⟩ := mem_biUnion.mp he₂IH
          have h1I : e₁ ∈ intraEdges (B i) ∪ intraEdges (B (i + 1)) :=
            (mem_union.mp (hed e₁ he₁T)).resolve_right fun hEe ↦
              Finset.disjoint_left.mp (disjoint_fiveCycle_intra_cross hB_disj m₁ i)
                (mem_filter.mp hm₁).1 (hE_ok i e₁ hEe).1
          have h2I : e₂ ∈ intraEdges (B i) ∪ intraEdges (B (i + 1)) :=
            (mem_union.mp (hed e₂ he₂T)).resolve_right fun hEe ↦
              Finset.disjoint_left.mp (disjoint_fiveCycle_intra_cross hB_disj m₂ i)
                (mem_filter.mp hm₂).1 (hE_ok i e₂ hEe).1
          exact huniq_intra (hB_disj i (i + 1) hii1) hc3 hsub hcr he₁T he₂T h1I h2I
        have hsum_e : (∑ x ∈ IH, if x ∈ triangleEdges T then (w_filt T : ℝ) else 0) =
            ((IH.filter (fun x ↦ x ∈ triangleEdges T)).card : ℝ) * (w_filt T : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_e]
        have hleR : ((IH.filter (fun x ↦ x ∈ triangleEdges T)).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard_le1
        nlinarith [NNReal.coe_nonneg (w_filt T)]
    rw [← hIH_card]
    linarith [hw_pack.fractionalWeight_le_nuStar, hfw_split, hfw_P, hle_fw]
  -- Apply `hhalf` to `G` (red cycle `A`) and `Gᶜ` (blue cycle `j ↦ A (2 * j)`):
  have hused_no_intra : ∀ i : Fin 5, Disjoint E_used (intraEdges (A i)) := by
    intro i; rw [Finset.disjoint_left]
    intro e he_used hei
    obtain ⟨T, hT, heT⟩ := mem_biUnion.mp he_used
    exact Finset.disjoint_left.mp (hP_no_intra T hT i) heT hei
  have hA2_disj : ∀ j₁ j₂ : Fin 5, j₁ ≠ j₂ → Disjoint (A (2 * j₁)) (A (2 * j₂)) :=
    fun j₁ j₂ hne ↦ hA_disj _ _ (doubleEquivFin5.injective.ne hne)
  have hR_bound := hhalf G A hA_disj P_R hPR_clq hPR_disj
    (fun e he ↦ by obtain ⟨T, hT, heT⟩ := mem_biUnion.mp he; exact mem_biUnion.mpr ⟨T, mem_union_left _ hT, heT⟩)
    hused_no_intra E_R hER w_R0 hwR0
  have hB_bound := hhalf Gᶜ (fun j ↦ A (2 * j)) hA2_disj P_B hPB_clq hPB_disj
    (fun e he ↦ by obtain ⟨T, hT, heT⟩ := mem_biUnion.mp he; exact mem_biUnion.mpr ⟨T, mem_union_right _ hT, heT⟩)
    (fun j ↦ hused_no_intra (2 * j)) E_B hEB w_B0 hwB0
  have hB_bound' :
      ((∑ i : Fin 5, ((intraEdges (A i)).filter (fun e ↦ e ∈ Gᶜ.edgeSet)).card : ℕ) : ℝ) +
        (P_B.card : ℝ) ≤ nuStar Gᶜ := by
    convert hB_bound using 2
    congr 1
    exact (Fintype.sum_equiv doubleEquivFin5 _ _ (fun j ↦ by
      congr 1; ext e; simp [doubleEquivFin5])).symm
  clear hB_bound
  rename' hB_bound' => hB_bound
  have hpart_intra : ∀ i : Fin 5,
      ((intraEdges (A i)).filter (fun e ↦ e ∈ G.edgeSet)).card +
      ((intraEdges (A i)).filter (fun e ↦ e ∈ Gᶜ.edgeSet)).card =
        ((A i).card).choose 2 := by
    intro i
    have hcomp : (intraEdges (A i)).filter (fun e ↦ e ∈ Gᶜ.edgeSet) =
        (intraEdges (A i)).filter (fun e ↦ ¬ (e ∈ G.edgeSet)) := by
      ext e; simp only [mem_filter, and_congr_right_iff]
      intro he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (mem_intraEdges_iff.mp he).1
        change Gᶜ.Adj u v ↔ ¬ G.Adj u v
        simp [compl_adj, huv]
    rw [hcomp, ← card_union_of_disjoint (disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp)]
    have hunion : (intraEdges (A i)).filter (fun e ↦ e ∈ G.edgeSet) ∪
        (intraEdges (A i)).filter (fun e ↦ ¬ (e ∈ G.edgeSet)) = intraEdges (A i) := by
      ext e; simp only [mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun he ↦ (Classical.em (e ∈ G.edgeSet)).imp (fun h ↦ ⟨he, h⟩) (fun h ↦ ⟨he, h⟩)⟩
    rw [hunion, card_intraEdges]
  have hsum_part : (∑ i : Fin 5, ((intraEdges (A i)).filter (fun e ↦ e ∈ G.edgeSet)).card) +
      (∑ i : Fin 5, ((intraEdges (A i)).filter (fun e ↦ e ∈ Gᶜ.edgeSet)).card) =
      ∑ i : Fin 5, ((A i).card).choose 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hpart_intra i
  have hsum_partR :
      ((∑ i : Fin 5, ((intraEdges (A i)).filter (fun e ↦ e ∈ G.edgeSet)).card : ℕ) : ℝ) +
      ((∑ i : Fin 5, ((intraEdges (A i)).filter (fun e ↦ e ∈ Gᶜ.edgeSet)).card : ℕ) : ℝ) =
      ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hsum_part
  unfold fpack
  push_cast at hR_bound hB_bound hsum_partR ⊢
  linarith

/-- **Proposition 5.4(a) (`prop:pentagon-packing` (a), `arXiv:2008.05311` L953–L954 & L965, `0` `sorry`s)**:
Exact `fpack G` value for any pentagon blow-up `(G, part)` with blob sizes $\ge 2$ and pairwise
difference $\le 2$ (covering all $G \in \mathcal{C}_1$). -/
theorem prop_pentagon_packing_a {G : SimpleGraph V} {part : V → Fin 5}
    (hp : IsPentagonBlowup G part)
    (hge2 : ∀ i : Fin 5, 2 ≤ (blobSet part i).card)
    (hdiff2 : ∀ i j : Fin 5, (blobSet part i).card ≤ (blobSet part j).card + 2) :
    fpack G = 3 * ((∑ i : Fin 5, ((blobSet part i).card).choose 2 : ℕ) : ℝ) := by
  classical
  have hup : fpack G ≤ 3 * ((∑ i : Fin 5, ((blobSet part i).card).choose 2 : ℕ) : ℝ) := by
    have h := pentagonBlowup_fpack_le hp
    unfold blobSet; push_cast; linarith
  apply le_antisymm hup
  let A (i : Fin 5) : Finset V := blobSet part i
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) :=
    fun i j hij ↦ pairwise_disjoint_blobSet part hij
  let E_R (i : Fin 5) : Finset (Sym2 V) := crossEdges (A i) (A (i + 1))
  let E_B (j : Fin 5) : Finset (Sym2 V) := crossEdges (A (2 * j)) (A (2 * (j + 1)))
  have hexR : ∀ i : Fin 5, ∃ w, IsCrossHalfPacking (A i) (A (i + 1)) (E_R i) w := fun i ↦
    prop_AB_complete (hA_disj i (i + 1) (fin5_ne_add_one i))
      (hge2 i) (hge2 (i + 1)) (hdiff2 i (i + 1)) (hdiff2 (i + 1) i)
  have hexB : ∀ j : Fin 5, ∃ w, IsCrossHalfPacking (A (2 * j)) (A (2 * (j + 1))) (E_B j) w := fun j ↦
    prop_AB_complete (hA_disj _ _ (doubleEquivFin5.injective.ne (fin5_ne_add_one j)))
      (hge2 _) (hge2 _) (hdiff2 _ _) (hdiff2 _ _)
  let w_Ri (i : Fin 5) := Classical.choose (hexR i)
  let w_Bj (j : Fin 5) := Classical.choose (hexB j)
  have hwR0 : IsFiveCycleCrossPacking A E_R (fun T ↦ ∑ i : Fin 5, w_Ri i T) :=
    fiveCyclePacking_of_pairwise hA_disj (fun _ ↦ Subset.refl _)
      (fun i ↦ Classical.choose_spec (hexR i))
  have hwB0 : IsFiveCycleCrossPacking (fun j ↦ A (2 * j)) E_B (fun T ↦ ∑ j : Fin 5, w_Bj j T) :=
    fiveCyclePacking_of_pairwise
      (fun j₁ j₂ hne ↦ hA_disj _ _ (doubleEquivFin5.injective.ne hne))
      (fun _ ↦ Subset.refl _) (fun j ↦ Classical.choose_spec (hexB j))
  have hlow := fpack_pentagon_gluing_lower G A hA_disj ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (by simp) E_R E_B
    (fun i e he ↦ ⟨he, by
      induction e using Sym2.ind with
      | _ u v =>
        rcases (mem_crossEdges_iff (hA_disj i (i + 1) (fin5_ne_add_one i))).mp he with
          ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hp.2.1 u v (Or.inl (by
            rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; exact fin5_add_one_sub i))
        · exact hp.2.1 u v (Or.inr (by
            rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; exact fin5_sub_add_one i)),
      by simp⟩)
    (fun j e he ↦ ⟨he, by
      induction e using Sym2.ind with
      | _ u v =>
        have hjj : 2 * j ≠ 2 * (j + 1) := doubleEquivFin5.injective.ne (fin5_ne_add_one j)
        rcases (mem_crossEdges_iff (hA_disj _ _ hjj)).mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hpu := (mem_filter.mp hu).2; have hpv := (mem_filter.mp hv).2
          have hne : u ≠ v := fun h ↦ by subst h; exact hjj (hpu.symm.trans hpv)
          exact (compl_adj G u v).mpr ⟨hne, hp.2.2 u v (Or.inl (by
            rw [hpu, hpv]; exact fin5_two_mul_add_one_sub j))⟩
        · have hpu := (mem_filter.mp hu).2; have hpv := (mem_filter.mp hv).2
          have hne : u ≠ v := fun h ↦ by subst h; exact hjj (hpv.symm.trans hpu)
          exact (compl_adj G u v).mpr ⟨hne, hp.2.2 u v (Or.inr (by
            rw [hpu, hpv]; exact fin5_two_mul_sub_add_one j))⟩,
      by simp⟩)
    hwR0 hwB0
  simpa using hlow

/-- **Proposition 5.4(b) (`prop:pentagon-packing` (b), `arXiv:2008.05311` L955–L956 & L967, `0` `sorry`s)**:
Exact `fpack G` value for any strict 1-flip pentagon blow-up (`IsOneFlipPentagonBlowup G part` and
`¬ IsPentagonBlowup G part`) with balanced blob sizes $3 \le |A_i| \le 6$ and $||A_i| - |A_j|| \le 1$
(covering all strict $G \in \mathcal{C}_2$). -/
theorem prop_pentagon_packing_b {G : SimpleGraph V} {part : V → Fin 5}
    (h1 : IsOneFlipPentagonBlowup G part)
    (hstrict : ¬ IsPentagonBlowup G part)
    (hge3 : ∀ i : Fin 5, 3 ≤ (blobSet part i).card)
    (hle6 : ∀ i : Fin 5, (blobSet part i).card ≤ 6)
    (hdiff1 : ∀ i j : Fin 5, (blobSet part i).card ≤ (blobSet part j).card + 1) :
    fpack G = 3 * ((∑ i : Fin 5, ((blobSet part i).card).choose 2 : ℕ) : ℝ) + 3 := by
  classical
  have hup : fpack G ≤ 3 * ((∑ i : Fin 5, ((blobSet part i).card).choose 2 : ℕ) : ℝ) + 3 := by
    have h := oneFlipPentagonBlowup_fpack_le h1
    unfold blobSet; push_cast; linarith
  apply le_antisymm hup
  rcases isOneFlipPentagonBlowup_dichotomy h1 with hp |
    ⟨G₁, p₁, x₀, y₀, _, hfpack_eq, hbm_eq, hsum_eq, hnorm⟩
  · exact False.elim (hstrict hp)
  · rw [← hfpack_eq, ← hsum_eq]
    -- Every blob size of `p₁` lies in `blobMultiset p₁ = blobMultiset part`:
    have hmem_bm : ∀ i : Fin 5, (blobSet p₁ i).card ∈ blobMultiset part := by
      intro i; rw [← hbm_eq]; unfold blobMultiset
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have h1_ge3 : ∀ i : Fin 5, 3 ≤ (blobSet p₁ i).card := by
      intro i
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp (hmem_bm i))
      rw [← hj]; exact hge3 j
    have h1_le6 : ∀ i : Fin 5, (blobSet p₁ i).card ≤ 6 := by
      intro i
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp (hmem_bm i))
      rw [← hj]; exact hle6 j
    have h1_diff1 : ∀ i₁ i₂ : Fin 5, (blobSet p₁ i₁).card ≤ (blobSet p₁ i₂).card + 1 := by
      intro i₁ i₂
      obtain ⟨j₁, hj₁⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp (hmem_bm i₁))
      obtain ⟨j₂, hj₂⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp (hmem_bm i₂))
      rw [← hj₁, ← hj₂]; exact hdiff1 j₁ j₂
    let A (i : Fin 5) : Finset V := blobSet p₁ i
    have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) :=
      fun i j hij ↦ pairwise_disjoint_blobSet p₁ hij
    -- Pick `z₀ ∈ A 0` (`3 ≤ (A 0).card`), forming the red triangle `T₀ = {z₀, x₀, y₀}`
    -- (`x₀ ∈ A 4, y₀ ∈ A 1, G₁.Adj x₀ y₀`):
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (h1_ge3 0))
    have hpz₀ : p₁ z₀ = 0 := (mem_filter.mp hz₀).2
    rcases hnorm with ⟨_, hpx₀, hpy₀, hxy_adj, hred14, hblue23⟩
    have hzx_adj : G₁.Adj z₀ x₀ := hred14 z₀ x₀ (Or.inr (by rw [hpx₀, hpz₀]; decide))
    have hzy_adj : G₁.Adj z₀ y₀ := hred14 z₀ y₀ (Or.inl (by rw [hpy₀, hpz₀]; decide))
    let T₀ : Finset V := {z₀, x₀, y₀}
    have hzx_ne : z₀ ≠ x₀ := G₁.ne_of_adj hzx_adj
    have hzy_ne : z₀ ≠ y₀ := G₁.ne_of_adj hzy_adj
    have hxy_ne : x₀ ≠ y₀ := G₁.ne_of_adj hxy_adj
    have hT₀_edges : triangleEdges T₀ = {s(z₀, x₀), s(z₀, y₀), s(x₀, y₀)} :=
      triangleEdges_triple hzx_ne hzy_ne hxy_ne
    have hT₀_clq : G₁.IsNClique 3 T₀ := by
      refine is3Clique_iff.mpr ⟨z₀, x₀, y₀, hzx_adj, hzy_adj, hxy_adj, rfl⟩
    let P_R : Finset (Finset V) := {T₀}
    let E_used : Finset (Sym2 V) := (P_R ∪ ∅).biUnion triangleEdges
    have hE_used_eq : E_used = {s(z₀, x₀), s(z₀, y₀), s(x₀, y₀)} := by
      simp [E_used, P_R, hT₀_edges]
    -- Every edge of `E_used` has endpoints in distinct blobs `{0, 4, 1}`, so disjoint from `intraEdges (A i)`:
    have hno_intra : ∀ T ∈ P_R ∪ (∅ : Finset (Finset V)), ∀ i : Fin 5,
        Disjoint (triangleEdges T) (intraEdges (A i)) := by
      intro T hT i
      have hTeq : T = T₀ := by simpa [P_R] using hT
      subst hTeq
      rw [hT₀_edges, Finset.disjoint_left]
      intro e he hi
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rcases mem_intraEdges_iff.mp hi with ⟨_, h1, h2⟩
        have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
        rw [hpz₀] at e1; rw [hpx₀] at e2; subst e1; exact absurd e2 (by decide)
      · rcases mem_intraEdges_iff.mp hi with ⟨_, h1, h2⟩
        have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
        rw [hpz₀] at e1; rw [hpy₀] at e2; subst e1; exact absurd e2 (by decide)
      · rcases mem_intraEdges_iff.mp hi with ⟨_, h1, h2⟩
        have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2
        rw [hpx₀] at e1; rw [hpy₀] at e2; subst e1; exact absurd e2 (by decide)
    -- Moreover `E_used` has AT MOST ONE edge in any pair `crossEdges (A a) (A b)` (`a ≠ b`),
    -- because the 3 edges of `E_used` connect `(0, 4)`, `(0, 1)`, and `(4, 1)`!
    have hused_match : ∀ {a b : Fin 5} (hab : a ≠ b),
        IsEdgeMatching (crossEdges (A a) (A b) ∩ E_used) := by
      intro a b hab
      have hcard_le1 : (crossEdges (A a) (A b) ∩ E_used).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ ?_
        have he₁u := (mem_inter.mp h₁).2; have he₂u := (mem_inter.mp h₂).2
        have he₁c := (mem_inter.mp h₁).1; have he₂c := (mem_inter.mp h₂).1
        rw [hE_used_eq] at he₁u he₂u
        have hpair_ab : ∀ {u v : V}, s(u, v) ∈ crossEdges (A a) (A b) →
            (p₁ u = a ∧ p₁ v = b) ∨ (p₁ u = b ∧ p₁ v = a) := by
          intro u v hc
          rcases (mem_crossEdges_iff (hA_disj a b hab)).mp hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2⟩
          · exact Or.inr ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2⟩
        simp only [mem_insert, mem_singleton] at he₁u he₂u
        rcases he₁u with rfl | rfl | rfl <;> rcases he₂u with rfl | rfl | rfl
        · rfl
        · have p1 := hpair_ab he₁c; have p2 := hpair_ab he₂c
          rw [hpz₀, hpx₀] at p1; rw [hpz₀, hpy₀] at p2
          exact False.elim ((by decide : ∀ x y : Fin 5,
            ((0 = x ∧ 4 = y) ∨ (0 = y ∧ 4 = x)) → ((0 = x ∧ 1 = y) ∨ (0 = y ∧ 1 = x)) → False) a b p1 p2)
        · have p1 := hpair_ab he₁c; have p2 := hpair_ab he₂c
          rw [hpz₀, hpx₀] at p1; rw [hpx₀, hpy₀] at p2
          exact False.elim ((by decide : ∀ x y : Fin 5,
            ((0 = x ∧ 4 = y) ∨ (0 = y ∧ 4 = x)) → ((4 = x ∧ 1 = y) ∨ (4 = y ∧ 1 = x)) → False) a b p1 p2)
        · have p1 := hpair_ab he₁c; have p2 := hpair_ab he₂c
          rw [hpz₀, hpy₀] at p1; rw [hpz₀, hpx₀] at p2
          exact False.elim ((by decide : ∀ x y : Fin 5,
            ((0 = x ∧ 1 = y) ∨ (0 = y ∧ 1 = x)) → ((0 = x ∧ 4 = y) ∨ (0 = y ∧ 4 = x)) → False) a b p1 p2)
        · rfl
        · have p1 := hpair_ab he₁c; have p2 := hpair_ab he₂c
          rw [hpz₀, hpy₀] at p1; rw [hpx₀, hpy₀] at p2
          exact False.elim ((by decide : ∀ x y : Fin 5,
            ((0 = x ∧ 1 = y) ∨ (0 = y ∧ 1 = x)) → ((4 = x ∧ 1 = y) ∨ (4 = y ∧ 1 = x)) → False) a b p1 p2)
        · have p1 := hpair_ab he₁c; have p2 := hpair_ab he₂c
          rw [hpx₀, hpy₀] at p1; rw [hpz₀, hpx₀] at p2
          exact False.elim ((by decide : ∀ x y : Fin 5,
            ((4 = x ∧ 1 = y) ∨ (4 = y ∧ 1 = x)) → ((0 = x ∧ 4 = y) ∨ (0 = y ∧ 4 = x)) → False) a b p1 p2)
        · have p1 := hpair_ab he₁c; have p2 := hpair_ab he₂c
          rw [hpx₀, hpy₀] at p1; rw [hpz₀, hpy₀] at p2
          exact False.elim ((by decide : ∀ x y : Fin 5,
            ((4 = x ∧ 1 = y) ∨ (4 = y ∧ 1 = x)) → ((0 = x ∧ 1 = y) ∨ (0 = y ∧ 1 = x)) → False) a b p1 p2)
        · rfl
      have hc : (crossEdges (A a) (A b) ∩ E_used).card = 0 ∨
          (crossEdges (A a) (A b) ∩ E_used).card = 1 := by omega
      rcases hc with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0]; exact isEdgeMatching_empty
      · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hc1
        rw [he_eq]; exact isEdgeMatching_singleton e
    let E_R (i : Fin 5) : Finset (Sym2 V) :=
      crossEdges (A i) (A (i + 1)) \ (crossEdges (A i) (A (i + 1)) ∩ E_used)
    let E_B (j : Fin 5) : Finset (Sym2 V) :=
      crossEdges (A (2 * j)) (A (2 * (j + 1))) \
        (crossEdges (A (2 * j)) (A (2 * (j + 1))) ∩ E_used)
    have hexR : ∀ i : Fin 5, ∃ w, IsCrossHalfPacking (A i) (A (i + 1)) (E_R i) w := fun i ↦
      prop_AB_matching (hA_disj i (i + 1) (fin5_ne_add_one i))
        (h1_ge3 i) (h1_ge3 (i + 1)) (h1_le6 i) (h1_le6 (i + 1))
        (h1_diff1 i (i + 1)) (h1_diff1 (i + 1) i) inter_subset_left
        (hused_match (fin5_ne_add_one i))
    have hexB : ∀ j : Fin 5, ∃ w, IsCrossHalfPacking (A (2 * j)) (A (2 * (j + 1))) (E_B j) w := fun j ↦
      prop_AB_matching (hA_disj _ _ (doubleEquivFin5.injective.ne (fin5_ne_add_one j)))
        (h1_ge3 _) (h1_ge3 _) (h1_le6 _) (h1_le6 _)
        (h1_diff1 _ _) (h1_diff1 _ _) inter_subset_left
        (hused_match (doubleEquivFin5.injective.ne (fin5_ne_add_one j)))
    let w_Ri (i : Fin 5) := Classical.choose (hexR i)
    let w_Bj (j : Fin 5) := Classical.choose (hexB j)
    have hwR0 : IsFiveCycleCrossPacking A E_R (fun T ↦ ∑ i : Fin 5, w_Ri i T) :=
      fiveCyclePacking_of_pairwise hA_disj (fun _ ↦ sdiff_subset)
        (fun i ↦ Classical.choose_spec (hexR i))
    have hwB0 : IsFiveCycleCrossPacking (fun j ↦ A (2 * j)) E_B (fun T ↦ ∑ j : Fin 5, w_Bj j T) :=
      fiveCyclePacking_of_pairwise
        (fun j₁ j₂ hne ↦ hA_disj _ _ (doubleEquivFin5.injective.ne hne))
        (fun _ ↦ sdiff_subset) (fun j ↦ Classical.choose_spec (hexB j))
    have hlow := fpack_pentagon_gluing_lower G₁ A hA_disj P_R ∅
      (fun T hT ↦ by rw [mem_singleton.mp hT]; exact hT₀_clq)
      (by simp)
      (fun T₁ h₁ T₂ h₂ hne ↦ False.elim (hne ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)))
      (by simp)
      hno_intra E_R E_B
      (fun i e he ↦ by
        rcases mem_sdiff.mp he with ⟨hec, hnot⟩
        have hnot_u : e ∉ E_used := fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)
        refine ⟨hec, ?_, hnot_u⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases (mem_crossEdges_iff (hA_disj i (i + 1) (fin5_ne_add_one i))).mp hec with
            ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact hred14 u v (Or.inl (by
              rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; exact fin5_add_one_sub i))
          · exact hred14 u v (Or.inr (by
              rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]; exact fin5_sub_add_one i)))
      (fun j e he ↦ by
        rcases mem_sdiff.mp he with ⟨hec, hnot⟩
        have hnot_u : e ∉ E_used := fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)
        have hne_xy : e ≠ s(x₀, y₀) := fun hEq ↦ hnot_u (by rw [hE_used_eq, hEq]; simp)
        refine ⟨hec, ?_, hnot_u⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hjj : 2 * j ≠ 2 * (j + 1) := doubleEquivFin5.injective.ne (fin5_ne_add_one j)
          rcases (mem_crossEdges_iff (hA_disj _ _ hjj)).mp hec with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have hpu := (mem_filter.mp hu).2; have hpv := (mem_filter.mp hv).2
            have hne : u ≠ v := fun h ↦ by subst h; exact hjj (hpu.symm.trans hpv)
            exact (compl_adj G₁ u v).mpr ⟨hne, hblue23 u v (Or.inl (by
              rw [hpu, hpv]; exact fin5_two_mul_add_one_sub j)) hne_xy⟩
          · have hpu := (mem_filter.mp hu).2; have hpv := (mem_filter.mp hv).2
            have hne : u ≠ v := fun h ↦ by subst h; exact hjj (hpv.symm.trans hpu)
            exact (compl_adj G₁ u v).mpr ⟨hne, hblue23 u v (Or.inr (by
              rw [hpu, hpv]; exact fin5_two_mul_sub_add_one j)) hne_xy⟩)
      hwR0 hwB0
    have hPR_card : P_R.card = 1 := card_singleton T₀
    rw [hPR_card, card_empty] at hlow
    push_cast at hlow ⊢
    linarith

end TwoThreeBlobPackings

end Erdos76
