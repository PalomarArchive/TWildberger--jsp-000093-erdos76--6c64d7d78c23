module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Erdos76.AlmostBipartite
public import Erdos76.PentagonBase

/-!
# Pentagon Blow-Up Extensions, Table 1, and Lemma 2.11 (`arXiv:2008.05311` Section 5 & Appendix B)

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).
-/

@[expose] public section

open Finset SimpleGraph
open scoped NNReal BigOperators

namespace Erdos76

/-! ### 6. Sub-Pentagon Partitions, Proposition 5.11 (`t = 1`), and Extension Lemmas 5.5–5.7 -/

private lemma fin5_64_one_bad_config :
    ∀ c00 c01 c10 c20 c30 c40 : Bool,
      let col (i : Fin 5) (b : Bool) : Bool :=
        match i.val, b with
        | 0, false => c00 | 0, true => c01
        | 1, false => c10 | 1, true => true
        | 2, false => c20 | 2, true => false
        | 3, false => c30 | 3, true => false
        | _, false => c40 | _, true => true
      hasPentagonBadConfig (fun i ↦ col i false) →
      (∃ b : Fin 5 → Bool,
        hasPentagonBadConfig (fun i ↦ col i (b i)) ∧
        hasPentagonBadConfig (fun i ↦ col i (!b i))) ∨
      ((c10 == false && c40 == true && c20 == false && c30 == false) ||
       (c10 == true && c40 == false && c20 == false && c30 == false) ||
       (c10 == true && c40 == true && c20 == true && c30 == false) ||
       (c10 == true && c40 == true && c20 == false && c30 == true)) = true := by
  decide

private lemma fin5_diff_cases :
    ∀ a b : Fin 5, a = b ∨ (b - a = 1 ∨ b - a = 4) ∨ (b - a = 2 ∨ b - a = 3) := by
  decide

private lemma fin5_offset_cases :
    ∀ i₀ j : Fin 5, j = i₀ ∨ j = i₀ + 1 ∨ j = i₀ + 2 ∨ j = i₀ + 3 ∨ j = i₀ + 4 := by
  decide

private lemma fin5_avoid_pair_14 :
    ∀ i₀ bad : Fin 5, i₀ + 1 ≠ bad ∨ i₀ + 4 ≠ bad := by
  decide

private lemma fin5_avoid_pair_23 :
    ∀ i₀ bad : Fin 5, i₀ + 2 ≠ bad ∨ i₀ + 3 ≠ bad := by
  decide

section SubPentagonExtensions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A : Fin 5 → Finset V` partitions `V \ {u}` into 5 non-empty pairwise disjoint blobs. -/
def IsSubPartition (u : V) (A : Fin 5 → Finset V) : Prop :=
  (∀ i : Fin 5, (A i).Nonempty) ∧
  (∀ i : Fin 5, u ∉ A i) ∧
  (∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j)) ∧
  Finset.univ.biUnion A = Finset.univ.erase u

/-- `A : Fin 5 → Finset V` induces a pentagon blow-up on `V \ {u}` inside `G`. -/
def IsSubPentagon (G : SimpleGraph V) (u : V) (A : Fin 5 → Finset V) : Prop :=
  IsSubPartition u A ∧
  (∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) → ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y) ∧
  (∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj x y)

/-- `A : Fin 5 → Finset V` induces a normalized strict 1-flip pentagon blow-up on `V \ {u}`
inside `G`, with single flipped red chord `G.Adj x₀ y₀` (`x₀ ∈ A 4`, `y₀ ∈ A 1`). -/
def IsSubStrictOneFlip (G : SimpleGraph V) (u : V) (A : Fin 5 → Finset V) (x₀ y₀ : V) : Prop :=
  IsSubPartition u A ∧
  x₀ ∈ A 4 ∧ y₀ ∈ A 1 ∧ G.Adj x₀ y₀ ∧
  (∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) → ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y) ∧
  (∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) → ∀ x ∈ A i, ∀ y ∈ A j,
    s(x, y) ≠ s(x₀, y₀) → ¬ G.Adj x y)

/-- Extends a sub-partition `A` of `V \ {u}` to `V → Fin 5` by placing `u` into blob `i₀`. -/
noncomputable def extendPart (A : Fin 5 → Finset V) (i₀ : Fin 5) (v : V) : Fin 5 :=
  if h : ∃ i : Fin 5, v ∈ A i then Classical.choose h else i₀

lemma extendPart_of_mem {u : V} {A : Fin 5 → Finset V} (hA : IsSubPartition u A)
    (i₀ : Fin 5) {i : Fin 5} {v : V} (hv : v ∈ A i) :
    extendPart A i₀ v = i := by
  have hex : ∃ k : Fin 5, v ∈ A k := ⟨i, hv⟩
  unfold extendPart
  simp only [hex, ↓reduceDIte]
  by_contra hne
  exact Finset.disjoint_left.mp (hA.2.2.1 _ i hne) (Classical.choose_spec hex) hv

lemma extendPart_apex {u : V} {A : Fin 5 → Finset V} (hA : IsSubPartition u A) (i₀ : Fin 5) :
    extendPart A i₀ u = i₀ := by
  have hnot : ¬ ∃ k : Fin 5, u ∈ A k := fun ⟨k, hk⟩ ↦ hA.2.1 k hk
  unfold extendPart
  simp [hnot]

lemma extendPart_surjective {u : V} {A : Fin 5 → Finset V} (hA : IsSubPartition u A)
    (i₀ : Fin 5) : Function.Surjective (extendPart A i₀) := by
  intro j
  obtain ⟨v, hv⟩ := hA.1 j
  exact ⟨v, extendPart_of_mem hA i₀ hv⟩

lemma blobSet_extendPart {u : V} {A : Fin 5 → Finset V} (hA : IsSubPartition u A)
    (i₀ j : Fin 5) :
    blobSet (extendPart A i₀) j = if j = i₀ then insert u (A i₀) else A j := by
  ext v
  simp only [blobSet, mem_filter, mem_univ, true_and]
  by_cases hvu : v = u
  · subst hvu
    rw [extendPart_apex hA i₀]
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj, Ne.symm hj, hA.2.1 j]
  · have hv_bi : v ∈ Finset.univ.biUnion A := by
      rw [hA.2.2.2]; exact mem_erase.mpr ⟨hvu, mem_univ v⟩
    obtain ⟨k, _, hvk⟩ := mem_biUnion.mp hv_bi
    rw [extendPart_of_mem hA i₀ hvk]
    by_cases hj : j = i₀
    · subst hj
      simp only [↓reduceIte, mem_insert, hvu, false_or]
      exact ⟨fun h ↦ h ▸ hvk, fun h ↦ by
        by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 k j hne) hvk h⟩
    · simp only [hj, ↓reduceIte]
      exact ⟨fun h ↦ h ▸ hvk, fun h ↦ by
        by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 k j hne) hvk h⟩

lemma card_blobSet_extendPart {u : V} {A : Fin 5 → Finset V} (hA : IsSubPartition u A)
    (i₀ j : Fin 5) :
    (blobSet (extendPart A i₀) j).card = if j = i₀ then (A j).card + 1 else (A j).card := by
  rw [blobSet_extendPart hA i₀ j]
  by_cases hj : j = i₀
  · subst hj; simp [card_insert_of_notMem (hA.2.1 j)]
  · simp [hj]

lemma isPentagonBlowup_extendPart {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A) {i₀ : Fin 5}
    (hred : ∀ x ∈ A (i₀ + 1) ∪ A (i₀ + 4), G.Adj u x)
    (hblue : ∀ x ∈ A (i₀ + 2) ∪ A (i₀ + 3), ¬ G.Adj u x) :
    IsPentagonBlowup G (extendPart A i₀) := by
  refine ⟨extendPart_surjective hsub.1 i₀, fun x y h14 ↦ ?_, fun x y h23 ↦ ?_⟩
  · by_cases hxu : x = u
    · subst hxu
      have hyu : y ≠ x := fun h ↦ by
        subst h; rw [sub_self] at h14; rcases h14 with h | h <;> exact absurd h (by decide)
      obtain ⟨j, _, hyj⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hyu, mem_univ y⟩)
      rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ hyj] at h14
      have hj14 : j = i₀ + 1 ∨ j = i₀ + 4 := by
        clear * - h14; revert i₀ j h14; decide
      rcases hj14 with rfl | rfl
      · exact hred y (mem_union_left _ hyj)
      · exact hred y (mem_union_right _ hyj)
    · by_cases hyu : y = u
      · subst hyu
        obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hxu, mem_univ x⟩)
        rw [extendPart_of_mem hsub.1 i₀ hxi, extendPart_apex hsub.1 i₀] at h14
        have hi14 : i = i₀ + 1 ∨ i = i₀ + 4 := by
          clear * - h14; revert i₀ i h14; decide
        rcases hi14 with rfl | rfl
        · exact (hred x (mem_union_left _ hxi)).symm
        · exact (hred x (mem_union_right _ hxi)).symm
      · obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hxu, mem_univ x⟩)
        obtain ⟨j, _, hyj⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hyu, mem_univ y⟩)
        rw [extendPart_of_mem hsub.1 i₀ hxi, extendPart_of_mem hsub.1 i₀ hyj] at h14
        exact hsub.2.1 i j h14 x hxi y hyj
  · by_cases hxu : x = u
    · subst hxu
      have hyu : y ≠ x := fun h ↦ by
        subst h; rw [sub_self] at h23; rcases h23 with h | h <;> exact absurd h (by decide)
      obtain ⟨j, _, hyj⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hyu, mem_univ y⟩)
      rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ hyj] at h23
      have hj23 : j = i₀ + 2 ∨ j = i₀ + 3 := by
        clear * - h23; revert i₀ j h23; decide
      rcases hj23 with rfl | rfl
      · exact hblue y (mem_union_left _ hyj)
      · exact hblue y (mem_union_right _ hyj)
    · by_cases hyu : y = u
      · subst hyu
        obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hxu, mem_univ x⟩)
        rw [extendPart_of_mem hsub.1 i₀ hxi, extendPart_apex hsub.1 i₀] at h23
        have hi23 : i = i₀ + 2 ∨ i = i₀ + 3 := by
          clear * - h23; revert i₀ i h23; decide
        intro hadj
        rcases hi23 with rfl | rfl
        · exact hblue x (mem_union_left _ hxi) hadj.symm
        · exact hblue x (mem_union_right _ hxi) hadj.symm
      · obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hxu, mem_univ x⟩)
        obtain ⟨j, _, hyj⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hyu, mem_univ y⟩)
        rw [extendPart_of_mem hsub.1 i₀ hxi, extendPart_of_mem hsub.1 i₀ hyj] at h23
        exact hsub.2.2 i j h23 x hxi y hyj

lemma isOneFlip_extendPart_of_subPentagon {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A) {i₀ : Fin 5} {x_err : V} (hx_ne_u : u ≠ x_err)
    (hred : ∀ x ∈ (A (i₀ + 1) ∪ A (i₀ + 4)).erase x_err, G.Adj u x)
    (hblue : ∀ x ∈ (A (i₀ + 2) ∪ A (i₀ + 3)).erase x_err, ¬ G.Adj u x) :
    IsOneFlipPentagonBlowup G (extendPart A i₀) := by
  classical
  let p := extendPart A i₀
  -- Define `G'` to agree with `G` everywhere except forcing `s(u, x_err)` to match `p`:
  let wantRed : Prop := p x_err - i₀ = 1 ∨ p x_err - i₀ = 4
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ if s(a, b) = s(u, x_err) then wantRed else G.Adj a b
      symm := ⟨fun a b h ↦ by
        rw [Sym2.eq_swap]
        split_ifs with heq
        · simpa only [heq, ↓reduceIte] using h
        · exact (by simpa only [heq, ↓reduceIte] using h : G.Adj a b).symm⟩
      loopless := ⟨fun a h ↦ by
        have hne : s(a, a) ≠ s(u, x_err) := by
          intro hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hx_ne_u (h1.symm.trans h2)
          · exact hx_ne_u (h2.symm.trans h1)
        simp only [hne, ↓reduceIte] at h
        exact G.loopless.irrefl a h⟩ }
  have hsub' : IsSubPentagon G' u A := by
    refine ⟨hsub.1, fun i j h14 x hx y hy ↦ ?_, fun i j h23 x hx y hy ↦ ?_⟩
    · have hne : s(x, y) ≠ s(u, x_err) := by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hsub.1.2.1 i hx
        · exact hsub.1.2.1 j hy
      change (if s(x, y) = s(u, x_err) then wantRed else G.Adj x y)
      simp only [hne, ↓reduceIte]; exact hsub.2.1 i j h14 x hx y hy
    · have hne : s(x, y) ≠ s(u, x_err) := by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hsub.1.2.1 i hx
        · exact hsub.1.2.1 j hy
      change ¬ (if s(x, y) = s(u, x_err) then wantRed else G.Adj x y)
      simp only [hne, ↓reduceIte]; exact hsub.2.2 i j h23 x hx y hy
  have hp' : IsPentagonBlowup G' p := by
    refine isPentagonBlowup_extendPart hsub' (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · change (if s(u, x) = s(u, x_err) then wantRed else G.Adj u x)
      by_cases hxe : x = x_err
      · subst hxe
        simp only [↓reduceIte, wantRed, p]
        rcases mem_union.mp hx with h1 | h4
        · rw [extendPart_of_mem hsub.1 i₀ h1]; left; exact fin5_add_one_sub i₀
        · rw [extendPart_of_mem hsub.1 i₀ h4]; right; clear * -; revert i₀; decide
      · have hne : s(u, x) ≠ s(u, x_err) := by
          intro hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact hxe h
          · exact hx_ne_u (h2.symm ▸ h1)
        simp only [hne, ↓reduceIte]; exact hred x (mem_erase.mpr ⟨hxe, hx⟩)
    · change ¬ (if s(u, x) = s(u, x_err) then wantRed else G.Adj u x)
      by_cases hxe : x = x_err
      · subst hxe
        simp only [↓reduceIte, wantRed, p]
        rcases mem_union.mp hx with h2 | h3
        · rw [extendPart_of_mem hsub.1 i₀ h2]; clear * -; revert i₀; decide
        · rw [extendPart_of_mem hsub.1 i₀ h3]; clear * -; revert i₀; decide
      · have hne : s(u, x) ≠ s(u, x_err) := by
          intro hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact hxe h
          · exact hx_ne_u (h2.symm ▸ h1)
        simp only [hne, ↓reduceIte]; exact hblue x (mem_erase.mpr ⟨hxe, hx⟩)
  refine ⟨G', hp', u, x_err, hx_ne_u, fun a b ↦ ?_⟩
  by_cases heq : s(a, b) = s(u, x_err)
  · exact Or.inr heq
  · left; change G.Adj a b ↔ (if s(a, b) = s(u, x_err) then wantRed else G.Adj a b)
    simp [heq]

lemma isOneFlip_extendPart_of_subStrictOneFlip {G : SimpleGraph V} {u x₀ y₀ : V}
    {A : Fin 5 → Finset V} (hsub : IsSubStrictOneFlip G u A x₀ y₀) {i₀ : Fin 5}
    (hred : ∀ x ∈ A (i₀ + 1) ∪ A (i₀ + 4), G.Adj u x)
    (hblue : ∀ x ∈ A (i₀ + 2) ∪ A (i₀ + 3), ¬ G.Adj u x) :
    IsOneFlipPentagonBlowup G (extendPart A i₀) := by
  classical
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ G.Adj a b ∧ s(a, b) ≠ s(x₀, y₀)
      symm := ⟨fun a b h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun a h ↦ G.loopless.irrefl a h.1⟩ }
  have hxy_ne : x₀ ≠ y₀ := G.ne_of_adj hsub.2.2.2.1
  have hsub' : IsSubPentagon G' u A := by
    refine ⟨hsub.1, fun i j h14 x hx y hy ↦ ⟨hsub.2.2.2.2.1 i j h14 x hx y hy, ?_⟩,
      fun i j h23 x hx y hy h' ↦ hsub.2.2.2.2.2 i j h23 x hx y hy h'.2 h'.1⟩
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi : i = 4 := by
        by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i 4 hne) hx hsub.2.1
      have hj : j = 1 := by
        by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j 1 hne) hy hsub.2.2.1
      subst hi hj; rcases h14 with h | h <;> exact absurd h (by decide)
    · have hi : i = 1 := by
        by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i 1 hne) hx hsub.2.2.1
      have hj : j = 4 := by
        by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j 4 hne) hy hsub.2.1
      subst hi hj; rcases h14 with h | h <;> exact absurd h (by decide)
  have hu_ne_xy : ∀ x, s(u, x) ≠ s(x₀, y₀) := by
    intro x heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hsub.1.2.1 4 hsub.2.1
    · exact hsub.1.2.1 1 hsub.2.2.1
  have hp' : IsPentagonBlowup G' (extendPart A i₀) :=
    isPentagonBlowup_extendPart hsub'
      (fun x hx ↦ ⟨hred x hx, hu_ne_xy x⟩)
      (fun x hx h' ↦ hblue x hx h'.1)
  refine ⟨G', hp', x₀, y₀, hxy_ne, fun a b ↦ ?_⟩
  by_cases heq : s(a, b) = s(x₀, y₀)
  · exact Or.inr heq
  · exact Or.inl ⟨fun h ↦ ⟨h, heq⟩, fun h ↦ h.1⟩

omit [Fintype V] in
/-- Set-family version of `prop_no_bad_configs` (`Proposition 5.10`) for ANY 5 non-empty pairwise
disjoint blobs `B : Fin 5 → Finset V` (not required to cover `V \ {u}`!). -/
lemma prop_no_bad_configs_sets (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (B : Fin 5 → Finset V)
    (hB_ne : ∀ i : Fin 5, (B i).Nonempty)
    (hB_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (B i) (B j))
    (hno : ¬ ∃ S : Fin 5 → V, (∀ i : Fin 5, S i ∈ B i) ∧
      hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S i)))) :
    ∃ i₀ : Fin 5,
      (∀ x ∈ B (i₀ + 1) ∪ B (i₀ + 4), G.Adj u x) ∧
      (∀ x ∈ B (i₀ + 2) ∪ B (i₀ + 3), ¬ G.Adj u x) := by
  classical
  let U : Finset V := Finset.univ.biUnion B
  let partU (x : {v : V // v ∈ U}) : Fin 5 :=
    Classical.choose (mem_biUnion.mp x.2)
  have hpartU_eq : ∀ {i : Fin 5} {v : V} (hv : v ∈ B i),
      partU ⟨v, mem_biUnion.mpr ⟨i, mem_univ i, hv⟩⟩ = i := by
    intro i v hv
    have hspec := (Classical.choose_spec (mem_biUnion.mp (mem_biUnion.mpr ⟨i, mem_univ i, hv⟩))).2
    by_contra hne
    exact Finset.disjoint_left.mp (hB_disj _ i hne) hspec hv
  have hsurj : Function.Surjective partU := by
    intro i
    obtain ⟨v, hv⟩ := hB_ne i
    exact ⟨⟨v, mem_biUnion.mpr ⟨i, mem_univ i, hv⟩⟩, hpartU_eq hv⟩
  let colU (x : {v : V // v ∈ U}) : Bool := decide (G.Adj u x.1)
  have hno_U : ¬ HasBlobBadConfig partU colU := by
    rintro ⟨k, ⟨x, y, z, hx, hy, hz, cx, cy, cz⟩ | ⟨x, y, z, hx, hy, hz, cx, cy, cz⟩⟩
    · apply hno
      have hxB : x.1 ∈ B k := hx ▸ (Classical.choose_spec (mem_biUnion.mp x.2)).2
      have hyB : y.1 ∈ B (k + 2) := hy ▸ (Classical.choose_spec (mem_biUnion.mp y.2)).2
      have hzB : z.1 ∈ B (k + 3) := hz ▸ (Classical.choose_spec (mem_biUnion.mp z.2)).2
      let S (i : Fin 5) : V :=
        if i = k then x.1 else if i = k + 2 then y.1 else if i = k + 3 then z.1
        else (hB_ne i).choose
      have hk2 : k + 2 ≠ k := by clear * -; revert k; decide
      have hk3 : k + 3 ≠ k ∧ k + 3 ≠ k + 2 := by clear * -; revert k; decide
      refine ⟨S, fun i ↦ ?_, k, Or.inl ?_⟩
      · dsimp only [S]
        by_cases h1 : i = k
        · subst h1; simp [hxB]
        · by_cases h2 : i = k + 2
          · subst h2; simp [h1, hyB]
          · by_cases h3 : i = k + 3
            · subst h3; simp [h1, h2, hzB]
            · simp [h1, h2, h3, (hB_ne i).choose_spec]
      · refine ⟨by dsimp only [S]; simp only [↓reduceIte]; exact of_decide_eq_true cx,
          by dsimp only [S]; simp only [hk2, ↓reduceIte]; exact of_decide_eq_true cy,
          by dsimp only [S]; simp only [hk3.1, hk3.2, ↓reduceIte]; exact of_decide_eq_true cz⟩
    · apply hno
      have hxB : x.1 ∈ B k := hx ▸ (Classical.choose_spec (mem_biUnion.mp x.2)).2
      have hyB : y.1 ∈ B (k + 1) := hy ▸ (Classical.choose_spec (mem_biUnion.mp y.2)).2
      have hzB : z.1 ∈ B (k + 2) := hz ▸ (Classical.choose_spec (mem_biUnion.mp z.2)).2
      let S (i : Fin 5) : V :=
        if i = k then x.1 else if i = k + 1 then y.1 else if i = k + 2 then z.1
        else (hB_ne i).choose
      have hk1 : k + 1 ≠ k := by clear * -; revert k; decide
      have hk2 : k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by clear * -; revert k; decide
      refine ⟨S, fun i ↦ ?_, k, Or.inr ?_⟩
      · dsimp only [S]
        by_cases h1 : i = k
        · subst h1; simp [hxB]
        · by_cases h2 : i = k + 1
          · subst h2; simp [h1, hyB]
          · by_cases h3 : i = k + 2
            · subst h3; simp [h1, h2, hzB]
            · simp [h1, h2, h3, (hB_ne i).choose_spec]
      · refine ⟨by dsimp only [S]; simp only [↓reduceIte]; exact cx,
          by dsimp only [S]; simp only [hk1, ↓reduceIte]; exact cy,
          by dsimp only [S]; simp only [hk2.1, hk2.2, ↓reduceIte]; exact cz⟩
  obtain ⟨i₀, hredU, hblueU⟩ := prop_no_bad_configs hsurj hno_U
  refine ⟨i₀, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rcases mem_union.mp hv with hv1 | hv4
    · exact of_decide_eq_true (hredU ⟨v, mem_biUnion.mpr ⟨_, mem_univ _, hv1⟩⟩
        (Or.inl (hpartU_eq hv1)))
    · exact of_decide_eq_true (hredU ⟨v, mem_biUnion.mpr ⟨_, mem_univ _, hv4⟩⟩
        (Or.inr (hpartU_eq hv4)))
  · rcases mem_union.mp hv with hv2 | hv3
    · exact of_decide_eq_false (hblueU ⟨v, mem_biUnion.mpr ⟨_, mem_univ _, hv2⟩⟩
        (Or.inl (hpartU_eq hv2)))
    · exact of_decide_eq_false (hblueU ⟨v, mem_biUnion.mpr ⟨_, mem_univ _, hv3⟩⟩
        (Or.inr (hpartU_eq hv3)))

/-- **Proposition 5.11 for $t = 1$ (`prop:exactly-t-bad-configs`, `arXiv:2008.05311` L1099–L1108,
`0` `sorry`s)**:
In any `IsSubPentagon G u A` with `∀ i, 2 ≤ (A i).card`, either:
1. There is no bad transversal (`∃ i₀, IsPentagonBlowup G (extendPart A i₀)`),
2. There exist two vertex-disjoint bad transversals `S₁, S₂`, or
3. There exist `i₀ : Fin 5`, a single exception vertex `x_err`, and a partner `y_part` such that
   `IsOneFlipPentagonBlowup G (extendPart A i₀)` holds, `T₀ = {u, x_err, y_part}` is a
   monochromatic 3-clique in `G` or `Gᶜ` hitting two distinct blobs `j_R ∈ {i₀+1, i₀+4}` and
   `j_B ∈ {i₀+2, i₀+3}`, and every remaining vertex in `(A (i₀+1) ∪ A (i₀+4)) \ {x_err, y_part}`
   is RED to `u` while every remaining vertex in `(A (i₀+2) ∪ A (i₀+3)) \ {x_err, y_part}` is
   BLUE to `u`! -/
theorem prop_exactly_one_bad_config {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A) (hge2 : ∀ i : Fin 5, 2 ≤ (A i).card) :
    (∃ i₀ : Fin 5, IsPentagonBlowup G (extendPart A i₀)) ∨
    (∃ S₁ S₂ : Fin 5 → V,
      (∀ i : Fin 5, S₁ i ∈ A i ∧ S₂ i ∈ A i ∧ S₁ i ≠ S₂ i) ∧
      hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₁ i))) ∧
      hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₂ i)))) ∨
    (∃ (i₀ j_R j_B : Fin 5) (v_R v_B : V),
      IsOneFlipPentagonBlowup G (extendPart A i₀) ∧
      (j_R = i₀ + 1 ∨ j_R = i₀ + 4) ∧ (j_B = i₀ + 2 ∨ j_B = i₀ + 3) ∧
      v_R ∈ A j_R ∧ v_B ∈ A j_B ∧
      (G.IsNClique 3 ({u, v_R, v_B} : Finset V) ∨ Gᶜ.IsNClique 3 ({u, v_R, v_B} : Finset V)) ∧
      (∀ x ∈ (A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R, G.Adj u x) ∧
      (∀ x ∈ (A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B, ¬ G.Adj u x)) := by
  classical
  by_cases hex1 : ∃ S₁ : Fin 5 → V, (∀ i : Fin 5, S₁ i ∈ A i) ∧
      hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₁ i)))
  · obtain ⟨S₁, hS₁_mem, hS₁_bad⟩ := hex1
    by_cases hex2 : ∃ T₁ T₂ : Fin 5 → V,
        (∀ i : Fin 5, T₁ i ∈ A i ∧ T₂ i ∈ A i ∧ T₁ i ≠ T₂ i) ∧
        hasPentagonBadConfig (fun i ↦ decide (G.Adj u (T₁ i))) ∧
        hasPentagonBadConfig (fun i ↦ decide (G.Adj u (T₂ i)))
    · exact Or.inr (Or.inl hex2)
    · -- `A' i := (A i).erase (S₁ i)` is non-empty and has NO bad transversal!
      let A' (i : Fin 5) : Finset V := (A i).erase (S₁ i)
      have hA'_ne : ∀ i : Fin 5, (A' i).Nonempty := fun i ↦
        Finset.card_pos.mp (by rw [card_erase_of_mem (hS₁_mem i)]; have := hge2 i; omega)
      have hA'_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A' i) (A' j) := fun i j hij ↦
        (hsub.1.2.2.1 i j hij).mono (erase_subset _ _) (erase_subset _ _)
      have hA'_nobad : ¬ ∃ S₂ : Fin 5 → V, (∀ i : Fin 5, S₂ i ∈ A' i) ∧
          hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₂ i))) := by
        rintro ⟨S₂, hS₂_mem, hS₂_bad⟩
        exact hex2 ⟨S₁, S₂, fun i ↦ ⟨hS₁_mem i, (mem_erase.mp (hS₂_mem i)).2,
          (mem_erase.mp (hS₂_mem i)).1.symm⟩, hS₁_bad, hS₂_bad⟩
      obtain ⟨i₀, hred', hblue'⟩ := prop_no_bad_configs_sets G u A' hA'_ne hA'_disj hA'_nobad
      -- Pick one representative `rep' i ∈ A' i` (`rep' i ≠ S₁ i`):
      let rep' (i : Fin 5) : V := (hA'_ne i).choose
      have hrep'_mem : ∀ i : Fin 5, rep' i ∈ A' i := fun i ↦ (hA'_ne i).choose_spec
      have hrep'_A : ∀ i : Fin 5, rep' i ∈ A i := fun i ↦ (mem_erase.mp (hrep'_mem i)).2
      have hrep'_ne : ∀ i : Fin 5, S₁ i ≠ rep' i := fun i ↦ (mem_erase.mp (hrep'_mem i)).1.symm
      -- Rotate by `i₀` (`k ↦ i₀ + k`) to invoke `fin5_64_one_bad_config`:
      have hbad_rot : hasPentagonBadConfig (fun k : Fin 5 ↦ decide (G.Adj u (S₁ (i₀ + k)))) := by
        obtain ⟨k, hk⟩ := hS₁_bad
        refine ⟨k - i₀, ?_⟩
        have e0 : i₀ + (k - i₀) = k := by clear * -; revert i₀ k; decide
        have e1 : i₀ + (k - i₀ + 1) = k + 1 := by clear * -; revert i₀ k; decide
        have e2 : i₀ + (k - i₀ + 2) = k + 2 := by clear * -; revert i₀ k; decide
        have e3 : i₀ + (k - i₀ + 3) = k + 3 := by clear * -; revert i₀ k; decide
        simpa only [e0, e1, e2, e3] using hk
      let c00 := decide (G.Adj u (S₁ (i₀ + 0)))
      let c01 := decide (G.Adj u (rep' (i₀ + 0)))
      let c10 := decide (G.Adj u (S₁ (i₀ + 1)))
      let c20 := decide (G.Adj u (S₁ (i₀ + 2)))
      let c30 := decide (G.Adj u (S₁ (i₀ + 3)))
      let c40 := decide (G.Adj u (S₁ (i₀ + 4)))
      have hcol_eq : ∀ (k : Fin 5) (b : Bool),
          (match k.val, b with
           | 0, false => c00 | 0, true => c01
           | 1, false => c10 | 1, true => true
           | 2, false => c20 | 2, true => false
           | 3, false => c30 | 3, true => false
           | _, false => c40 | _, true => true) =
          decide (G.Adj u (if b then rep' (i₀ + k) else S₁ (i₀ + k))) := by
        intro k b
        fin_cases k <;> cases b
        · rfl
        · rfl
        · rfl
        · symm; exact decide_eq_true (hred' _ (mem_union_left _ (hrep'_mem (i₀ + 1))))
        · rfl
        · symm; exact decide_eq_false (hblue' _ (mem_union_left _ (hrep'_mem (i₀ + 2))))
        · rfl
        · symm; exact decide_eq_false (hblue' _ (mem_union_right _ (hrep'_mem (i₀ + 3))))
        · rfl
        · symm; exact decide_eq_true (hred' _ (mem_union_right _ (hrep'_mem (i₀ + 4))))
      have hcol_false : ∀ k : Fin 5,
          (match k.val, false with
           | 0, false => c00 | 0, true => c01
           | 1, false => c10 | 1, true => true
           | 2, false => c20 | 2, true => false
           | 3, false => c30 | 3, true => false
           | _, false => c40 | _, true => true) = decide (G.Adj u (S₁ (i₀ + k))) :=
        fun k ↦ by rw [hcol_eq k false]; rfl
      have h64 := fin5_64_one_bad_config c00 c01 c10 c20 c30 c40
        (by simpa only [hcol_false] using hbad_rot)
      rcases h64 with ⟨b, hb1, hb2⟩ | hone
      · -- Two disjoint bad transversals, contradicting `hex2`!
        exfalso; apply hex2
        let T₁ (i : Fin 5) : V := if b (i - i₀) then rep' i else S₁ i
        let T₂ (i : Fin 5) : V := if !(b (i - i₀)) then rep' i else S₁ i
        have hrot_id : ∀ k : Fin 5, i₀ + k - i₀ = k := by clear * -; revert i₀; decide
        refine ⟨T₁, T₂, fun i ↦ ?_, ?_, ?_⟩
        · dsimp only [T₁, T₂]
          cases b (i - i₀) <;> simp [hS₁_mem i, hrep'_A i, hrep'_ne i, (hrep'_ne i).symm]
        · obtain ⟨k, hk⟩ := hb1
          refine ⟨i₀ + k, ?_⟩
          simp only [hcol_eq] at hk
          have e1 : i₀ + k + 1 - i₀ = k + 1 := by clear * -; revert i₀ k; decide
          have e2 : i₀ + k + 2 - i₀ = k + 2 := by clear * -; revert i₀ k; decide
          have e3 : i₀ + k + 3 - i₀ = k + 3 := by clear * -; revert i₀ k; decide
          have a1 : i₀ + (k + 1) = i₀ + k + 1 := by clear * -; revert i₀ k; decide
          have a2 : i₀ + (k + 2) = i₀ + k + 2 := by clear * -; revert i₀ k; decide
          have a3 : i₀ + (k + 3) = i₀ + k + 3 := by clear * -; revert i₀ k; decide
          dsimp only [T₁]
          simpa only [hrot_id, e1, e2, e3, a1, a2, a3] using hk
        · obtain ⟨k, hk⟩ := hb2
          refine ⟨i₀ + k, ?_⟩
          simp only [hcol_eq] at hk
          have e1 : i₀ + k + 1 - i₀ = k + 1 := by clear * -; revert i₀ k; decide
          have e2 : i₀ + k + 2 - i₀ = k + 2 := by clear * -; revert i₀ k; decide
          have e3 : i₀ + k + 3 - i₀ = k + 3 := by clear * -; revert i₀ k; decide
          have a1 : i₀ + (k + 1) = i₀ + k + 1 := by clear * -; revert i₀ k; decide
          have a2 : i₀ + (k + 2) = i₀ + k + 2 := by clear * -; revert i₀ k; decide
          have a3 : i₀ + (k + 3) = i₀ + k + 3 := by clear * -; revert i₀ k; decide
          dsimp only [T₂]
          simpa only [hrot_id, e1, e2, e3, a1, a2, a3] using hk
      · -- Exactly ONE of `(c10=false, c40=false, c20=true, c30=true)` holds!
        right; right
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hone
        have hall14 : ∀ j : Fin 5, (j = i₀ + 1 ∨ j = i₀ + 4) →
            (G.Adj u (S₁ j)) → ∀ x ∈ A j, G.Adj u x := by
          intro j hj hSj x hx
          by_cases hxs : x = S₁ j
          · exact hxs ▸ hSj
          · rcases hj with rfl | rfl
            · exact hred' x (mem_union_left _ (mem_erase.mpr ⟨hxs, hx⟩))
            · exact hred' x (mem_union_right _ (mem_erase.mpr ⟨hxs, hx⟩))
        have hall23 : ∀ j : Fin 5, (j = i₀ + 2 ∨ j = i₀ + 3) →
            (¬ G.Adj u (S₁ j)) → ∀ x ∈ A j, ¬ G.Adj u x := by
          intro j hj hSj x hx
          by_cases hxs : x = S₁ j
          · exact hxs ▸ hSj
          · rcases hj with rfl | rfl
            · exact hblue' x (mem_union_left _ (mem_erase.mpr ⟨hxs, hx⟩))
            · exact hblue' x (mem_union_right _ (mem_erase.mpr ⟨hxs, hx⟩))
        rcases hone with ((⟨⟨⟨hc1, hc4⟩, hc2⟩, hc3⟩ | ⟨⟨⟨hc1, hc4⟩, hc2⟩, hc3⟩) |
                         ⟨⟨⟨hc1, hc4⟩, hc2⟩, hc3⟩) | ⟨⟨⟨hc1, hc4⟩, hc2⟩, hc3⟩
        · -- `S₁ (i₀ + 1)` is BLUE (`c10 = false`), partner `rep' (i₀ + 3)` is BLUE!
          let v_R := S₁ (i₀ + 1)
          let v_B := rep' (i₀ + 3)
          have hR_all : ∀ x ∈ (A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R, G.Adj u x := by
            intro x hx; rcases mem_erase.mp hx with ⟨hne, hxU⟩
            rcases mem_union.mp hxU with h1 | h4
            · exact hred' x (mem_union_left _ (mem_erase.mpr ⟨hne, h1⟩))
            · exact hall14 (i₀ + 4) (Or.inr rfl) (of_decide_eq_true hc4) x h4
          have hB_all : ∀ x ∈ A (i₀ + 2) ∪ A (i₀ + 3), ¬ G.Adj u x := by
            intro x hx; rcases mem_union.mp hx with h2 | h3
            · exact hall23 (i₀ + 2) (Or.inl rfl) (of_decide_eq_false hc2) x h2
            · exact hall23 (i₀ + 3) (Or.inr rfl) (of_decide_eq_false hc3) x h3
          have hu_ne : u ≠ v_R := fun h ↦ hsub.1.2.1 (i₀ + 1) (h ▸ hS₁_mem (i₀ + 1))
          have huB_ne : u ≠ v_B := fun h ↦ hsub.1.2.1 (i₀ + 3) (h ▸ hrep'_A (i₀ + 3))
          have hRB_ne : v_R ≠ v_B := fun h ↦ by
            dsimp only [v_R, v_B] at h
            exact Finset.disjoint_left.mp
              (hsub.1.2.2.1 (i₀ + 1) (i₀ + 3) (by clear * -; revert i₀; decide))
              (hS₁_mem (i₀ + 1)) (h ▸ hrep'_A (i₀ + 3))
          refine ⟨i₀, i₀ + 1, i₀ + 3, v_R, v_B,
            isOneFlip_extendPart_of_subPentagon hsub hu_ne hR_all (fun x hx ↦ hB_all x (erase_subset _ _ hx)),
            Or.inl rfl, Or.inr rfl, hS₁_mem (i₀ + 1), hrep'_A (i₀ + 3),
            Or.inr (is3Clique_iff.mpr ⟨u, v_R, v_B,
              (compl_adj G u v_R).mpr ⟨hu_ne, of_decide_eq_false hc1⟩,
              (compl_adj G u v_B).mpr ⟨huB_ne, hB_all v_B (mem_union_right _ (hrep'_A (i₀ + 3)))⟩,
              (compl_adj G v_R v_B).mpr ⟨hRB_ne, hsub.2.2 (i₀ + 1) (i₀ + 3)
                (Or.inl (by clear * -; revert i₀; decide)) _ (hS₁_mem _) _ (hrep'_A _)⟩, rfl⟩),
            hR_all, fun x hx ↦ hB_all x (erase_subset _ _ hx)⟩
        · -- `S₁ (i₀ + 4)` is BLUE (`c40 = false`), partner `rep' (i₀ + 2)` is BLUE!
          let v_R := S₁ (i₀ + 4)
          let v_B := rep' (i₀ + 2)
          have hR_all : ∀ x ∈ (A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R, G.Adj u x := by
            intro x hx; rcases mem_erase.mp hx with ⟨hne, hxU⟩
            rcases mem_union.mp hxU with h1 | h4
            · exact hall14 (i₀ + 1) (Or.inl rfl) (of_decide_eq_true hc1) x h1
            · exact hred' x (mem_union_right _ (mem_erase.mpr ⟨hne, h4⟩))
          have hB_all : ∀ x ∈ A (i₀ + 2) ∪ A (i₀ + 3), ¬ G.Adj u x := by
            intro x hx; rcases mem_union.mp hx with h2 | h3
            · exact hall23 (i₀ + 2) (Or.inl rfl) (of_decide_eq_false hc2) x h2
            · exact hall23 (i₀ + 3) (Or.inr rfl) (of_decide_eq_false hc3) x h3
          have hu_ne : u ≠ v_R := fun h ↦ hsub.1.2.1 (i₀ + 4) (h ▸ hS₁_mem (i₀ + 4))
          have huB_ne : u ≠ v_B := fun h ↦ hsub.1.2.1 (i₀ + 2) (h ▸ hrep'_A (i₀ + 2))
          have hRB_ne : v_R ≠ v_B := fun h ↦ by
            dsimp only [v_R, v_B] at h
            exact Finset.disjoint_left.mp
              (hsub.1.2.2.1 (i₀ + 4) (i₀ + 2) (by clear * -; revert i₀; decide))
              (hS₁_mem (i₀ + 4)) (h ▸ hrep'_A (i₀ + 2))
          refine ⟨i₀, i₀ + 4, i₀ + 2, v_R, v_B,
            isOneFlip_extendPart_of_subPentagon hsub hu_ne hR_all (fun x hx ↦ hB_all x (erase_subset _ _ hx)),
            Or.inr rfl, Or.inl rfl, hS₁_mem (i₀ + 4), hrep'_A (i₀ + 2),
            Or.inr (is3Clique_iff.mpr ⟨u, v_R, v_B,
              (compl_adj G u v_R).mpr ⟨hu_ne, of_decide_eq_false hc4⟩,
              (compl_adj G u v_B).mpr ⟨huB_ne, hB_all v_B (mem_union_left _ (hrep'_A (i₀ + 2)))⟩,
              (compl_adj G v_R v_B).mpr ⟨hRB_ne, hsub.2.2 (i₀ + 4) (i₀ + 2)
                (Or.inr (by clear * -; revert i₀; decide)) _ (hS₁_mem _) _ (hrep'_A _)⟩, rfl⟩),
            hR_all, fun x hx ↦ hB_all x (erase_subset _ _ hx)⟩
        · -- `S₁ (i₀ + 2)` is RED (`c20 = true`), partner `rep' (i₀ + 1)` is RED!
          let v_R := rep' (i₀ + 1)
          let v_B := S₁ (i₀ + 2)
          have hR_all : ∀ x ∈ A (i₀ + 1) ∪ A (i₀ + 4), G.Adj u x := by
            intro x hx; rcases mem_union.mp hx with h1 | h4
            · exact hall14 (i₀ + 1) (Or.inl rfl) (of_decide_eq_true hc1) x h1
            · exact hall14 (i₀ + 4) (Or.inr rfl) (of_decide_eq_true hc4) x h4
          have hB_all : ∀ x ∈ (A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B, ¬ G.Adj u x := by
            intro x hx; rcases mem_erase.mp hx with ⟨hne, hxU⟩
            rcases mem_union.mp hxU with h2 | h3
            · exact hblue' x (mem_union_left _ (mem_erase.mpr ⟨hne, h2⟩))
            · exact hall23 (i₀ + 3) (Or.inr rfl) (of_decide_eq_false hc3) x h3
          have huB_ne : u ≠ v_B := fun h ↦ hsub.1.2.1 (i₀ + 2) (h ▸ hS₁_mem (i₀ + 2))
          refine ⟨i₀, i₀ + 1, i₀ + 2, v_R, v_B,
            isOneFlip_extendPart_of_subPentagon hsub huB_ne (fun x hx ↦ hR_all x (erase_subset _ _ hx)) hB_all,
            Or.inl rfl, Or.inl rfl, hrep'_A (i₀ + 1), hS₁_mem (i₀ + 2),
            Or.inl (is3Clique_iff.mpr ⟨u, v_R, v_B,
              hR_all v_R (mem_union_left _ (hrep'_A (i₀ + 1))),
              of_decide_eq_true hc2,
              hsub.2.1 (i₀ + 1) (i₀ + 2) (Or.inl (by clear * -; revert i₀; decide))
                _ (hrep'_A _) _ (hS₁_mem _), rfl⟩),
            fun x hx ↦ hR_all x (erase_subset _ _ hx), hB_all⟩
        · -- `S₁ (i₀ + 3)` is RED (`c30 = true`), partner `rep' (i₀ + 4)` is RED!
          let v_R := rep' (i₀ + 4)
          let v_B := S₁ (i₀ + 3)
          have hR_all : ∀ x ∈ A (i₀ + 1) ∪ A (i₀ + 4), G.Adj u x := by
            intro x hx; rcases mem_union.mp hx with h1 | h4
            · exact hall14 (i₀ + 1) (Or.inl rfl) (of_decide_eq_true hc1) x h1
            · exact hall14 (i₀ + 4) (Or.inr rfl) (of_decide_eq_true hc4) x h4
          have hB_all : ∀ x ∈ (A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B, ¬ G.Adj u x := by
            intro x hx; rcases mem_erase.mp hx with ⟨hne, hxU⟩
            rcases mem_union.mp hxU with h2 | h3
            · exact hall23 (i₀ + 2) (Or.inl rfl) (of_decide_eq_false hc2) x h2
            · exact hblue' x (mem_union_right _ (mem_erase.mpr ⟨hne, h3⟩))
          have huB_ne : u ≠ v_B := fun h ↦ hsub.1.2.1 (i₀ + 3) (h ▸ hS₁_mem (i₀ + 3))
          refine ⟨i₀, i₀ + 4, i₀ + 3, v_R, v_B,
            isOneFlip_extendPart_of_subPentagon hsub huB_ne (fun x hx ↦ hR_all x (erase_subset _ _ hx)) hB_all,
            Or.inr rfl, Or.inr rfl, hrep'_A (i₀ + 4), hS₁_mem (i₀ + 3),
            Or.inl (is3Clique_iff.mpr ⟨u, v_R, v_B,
              hR_all v_R (mem_union_right _ (hrep'_A (i₀ + 4))),
              of_decide_eq_true hc3,
              hsub.2.1 (i₀ + 4) (i₀ + 3) (Or.inr (by clear * -; revert i₀; decide))
                _ (hrep'_A _) _ (hS₁_mem _), rfl⟩),
            fun x hx ↦ hR_all x (erase_subset _ _ hx), hB_all⟩
  · -- Zero bad transversals:
    obtain ⟨i₀, hred, hblue⟩ := prop_no_bad_configs_sets G u A hsub.1.1 hsub.1.2.2.1 hex1
    exact Or.inl ⟨i₀, isPentagonBlowup_extendPart hsub hred hblue⟩

/-- Reusable Observation 5.9 (`obs:quintuple`) transversal triangle extractor (`1` or `2`
edge-disjoint monochromatic triangles through `u` inside `insert u (image S)`). -/
lemma obs_quintuple_transversal_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {A : Fin 5 → Finset V}
    (hA : IsSubPartition u A)
    (hred : ∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) → ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y)
    (hblue : ∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj x y)
    {S : Fin 5 → V} (hS : ∀ i : Fin 5, S i ∈ A i) :
    ∃ T : Finset V,
      u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      T ⊆ insert u (Finset.univ.image S) ∧
      ∀ k : Fin 5, (T ∩ A k).card ≤ 1 := by
  obtain ⟨i, j, hij, hmp⟩ := (obs_quintuple_fin5 (fun k ↦ decide (G.Adj u (S k)))).1
  have hSi_ne_Sj : S i ≠ S j := fun h ↦
    Finset.disjoint_left.mp (hA.2.2.1 i j hij) (hS i) (h ▸ hS j)
  have hu_ne_i : u ≠ S i := fun h ↦ hA.2.1 i (h ▸ hS i)
  have hu_ne_j : u ≠ S j := fun h ↦ hA.2.1 j (h ▸ hS j)
  refine ⟨{u, S i, S j}, by simp, ?_, ?_, fun k ↦ ?_⟩
  · rcases hmp with ⟨h14, ci, cj⟩ | ⟨h23, ci, cj⟩
    · exact Or.inl (is3Clique_iff.mpr ⟨u, S i, S j, of_decide_eq_true ci, of_decide_eq_true cj,
        hred i j h14 _ (hS i) _ (hS j), rfl⟩)
    · exact Or.inr (is3Clique_iff.mpr ⟨u, S i, S j,
        (compl_adj G _ _).mpr ⟨hu_ne_i, of_decide_eq_false ci⟩,
        (compl_adj G _ _).mpr ⟨hu_ne_j, of_decide_eq_false cj⟩,
        (compl_adj G _ _).mpr ⟨hSi_ne_Sj, hblue i j h23 _ (hS i) _ (hS j)⟩, rfl⟩)
  · intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ i))
    · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ j))
  · refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hxT, hxA⟩
    rcases mem_inter.mp hy with ⟨hyT, hyA⟩
    simp only [mem_insert, mem_singleton] at hxT hyT
    have hxk : (x = S i ∧ i = k) ∨ (x = S j ∧ j = k) := by
      rcases hxT with rfl | rfl | rfl
      · exact False.elim (hA.2.1 k hxA)
      · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 i k hne) (hS i) hxA⟩
      · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 j k hne) (hS j) hxA⟩
    have hyk : (y = S i ∧ i = k) ∨ (y = S j ∧ j = k) := by
      rcases hyT with rfl | rfl | rfl
      · exact False.elim (hA.2.1 k hyA)
      · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 i k hne) (hS i) hyA⟩
      · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 j k hne) (hS j) hyA⟩
    rcases hxk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyk with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rfl
    · exact False.elim (hij h.symm)
    · exact False.elim (hij h)
    · rfl

lemma obs_quintuple_transversal_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {A : Fin 5 → Finset V}
    (hA : IsSubPartition u A)
    (hred : ∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) → ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y)
    (hblue : ∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj x y)
    {S : Fin 5 → V} (hS : ∀ i : Fin 5, S i ∈ A i)
    (hbad : hasPentagonBadConfig (fun k ↦ decide (G.Adj u (S k)))) :
    ∃ T₁ T₂ : Finset V,
      T₁ ≠ T₂ ∧ (T₁ ∩ T₂ ⊆ {u}) ∧
      u ∈ T₁ ∧ u ∈ T₂ ∧
      (G.IsNClique 3 T₁ ∨ Gᶜ.IsNClique 3 T₁) ∧
      (G.IsNClique 3 T₂ ∨ Gᶜ.IsNClique 3 T₂) ∧
      T₁ ⊆ insert u (Finset.univ.image S) ∧
      T₂ ⊆ insert u (Finset.univ.image S) ∧
      (∀ k : Fin 5, (T₁ ∩ A k).card ≤ 1) ∧
      (∀ k : Fin 5, (T₂ ∩ A k).card ≤ 1) := by
  obtain ⟨i₁, j₁, i₂, j₂, hij1, hij2, h12, h12', h21, h22, hmp1, hmp2⟩ :=
    (obs_quintuple_fin5 (fun k ↦ decide (G.Adj u (S k)))).2 hbad
  have hS_inj : ∀ {a b : Fin 5}, a ≠ b → S a ≠ S b := fun {a b} hab h ↦
    Finset.disjoint_left.mp (hA.2.2.1 a b hab) (hS a) (h ▸ hS b)
  have hu_ne : ∀ a : Fin 5, u ≠ S a := fun a h ↦ hA.2.1 a (h ▸ hS a)
  have hclq : ∀ {a b : Fin 5}, a ≠ b → isPentagonMonoPair (fun k ↦ decide (G.Adj u (S k))) a b →
      (G.IsNClique 3 ({u, S a, S b} : Finset V) ∨ Gᶜ.IsNClique 3 ({u, S a, S b} : Finset V)) ∧
      ({u, S a, S b} : Finset V) ⊆ insert u (Finset.univ.image S) ∧
      (∀ k : Fin 5, (({u, S a, S b} : Finset V) ∩ A k).card ≤ 1) := by
    intro a b hab hmp
    refine ⟨?_, ?_, fun k ↦ ?_⟩
    · rcases hmp with ⟨h14, ca, cb⟩ | ⟨h23, ca, cb⟩
      · exact Or.inl (is3Clique_iff.mpr ⟨u, S a, S b, of_decide_eq_true ca, of_decide_eq_true cb,
          hred a b h14 _ (hS a) _ (hS b), rfl⟩)
      · exact Or.inr (is3Clique_iff.mpr ⟨u, S a, S b,
          (compl_adj G _ _).mpr ⟨hu_ne a, of_decide_eq_false ca⟩,
          (compl_adj G _ _).mpr ⟨hu_ne b, of_decide_eq_false cb⟩,
          (compl_adj G _ _).mpr ⟨hS_inj hab, hblue a b h23 _ (hS a) _ (hS b)⟩, rfl⟩)
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ a))
      · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ b))
    · refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rcases mem_inter.mp hx with ⟨hxT, hxA⟩
      rcases mem_inter.mp hy with ⟨hyT, hyA⟩
      simp only [mem_insert, mem_singleton] at hxT hyT
      have hxk : (x = S a ∧ a = k) ∨ (x = S b ∧ b = k) := by
        rcases hxT with rfl | rfl | rfl
        · exact False.elim (hA.2.1 k hxA)
        · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 a k hne) (hS a) hxA⟩
        · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 b k hne) (hS b) hxA⟩
      have hyk : (y = S a ∧ a = k) ∨ (y = S b ∧ b = k) := by
        rcases hyT with rfl | rfl | rfl
        · exact False.elim (hA.2.1 k hyA)
        · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 a k hne) (hS a) hyA⟩
        · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 b k hne) (hS b) hyA⟩
      rcases hxk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyk with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rfl
      · exact False.elim (hab h.symm)
      · exact False.elim (hab h)
      · rfl
  obtain ⟨hc1, hs1, hk1⟩ := hclq hij1 hmp1
  obtain ⟨hc2, hs2, hk2⟩ := hclq hij2 hmp2
  have hinter : ({u, S i₁, S j₁} : Finset V) ∩ {u, S i₂, S j₂} ⊆ {u} := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hz1, hz2⟩
    simp only [mem_insert, mem_singleton] at hz1 hz2 ⊢
    rcases hz1 with rfl | rfl | rfl
    · rfl
    · rcases hz2 with rfl | h | h
      · rfl
      · exact False.elim (hS_inj h12 h)
      · exact False.elim (hS_inj h12' h)
    · rcases hz2 with rfl | h | h
      · rfl
      · exact False.elim (hS_inj h21 h)
      · exact False.elim (hS_inj h22 h)
  have hne_T : ({u, S i₁, S j₁} : Finset V) ≠ {u, S i₂, S j₂} := by
    intro hEq
    have hmem : S i₁ ∈ ({u, S i₁, S j₁} : Finset V) ∩ {u, S i₂, S j₂} :=
      mem_inter.mpr ⟨by simp, hEq ▸ by simp⟩
    exact (hu_ne i₁) (mem_singleton.mp (hinter hmem)).symm
  exact ⟨{u, S i₁, S j₁}, {u, S i₂, S j₂}, hne_T, hinter, by simp, by simp,
    hc1, hc2, hs1, hs2, hk1, hk2⟩

omit [Fintype V] in
lemma disjoint_triangleEdges_of_inter_le_one {T₁ T₂ : Finset V} (h : (T₁ ∩ T₂).card ≤ 1) :
    Disjoint (triangleEdges T₁) (triangleEdges T₂) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ x y =>
    rcases mem_triangleEdges_iff.mp he1 with ⟨hxy, hx1, hy1⟩
    rcases mem_triangleEdges_iff.mp he2 with ⟨_, hx2, hy2⟩
    exact hxy (Finset.card_le_one.mp h x (mem_inter.mpr ⟨hx1, hx2⟩) y (mem_inter.mpr ⟨hy1, hy2⟩))

lemma disjoint_triangleEdges_intraEdges_of_inter_le_one {T S : Finset V}
    (h : (T ∩ S).card ≤ 1) :
    Disjoint (triangleEdges T) (intraEdges S) := by
  rw [Finset.disjoint_left]
  intro e heT heS
  induction e using Sym2.ind with
  | _ x y =>
    rcases mem_triangleEdges_iff.mp heT with ⟨hxy, hxT, hyT⟩
    rcases mem_intraEdges_iff.mp heS with ⟨_, hxS, hyS⟩
    exact hxy (Finset.card_le_one.mp h x (mem_inter.mpr ⟨hxT, hxS⟩) y (mem_inter.mpr ⟨hyT, hyS⟩))

omit [Fintype V] in
/-- Uniform apex-star triangle builder: pairs `V₀_R := V₀.filter (G.Adj u ·)` injectively into `W_R`
(all red to `u`) and `V₀_B := V₀.filter (¬ G.Adj u ·)` injectively into `W_B` (all blue to `u`),
producing `V₀.card` pairwise `{u}`-disjoint monochromatic triangles through `u` inside
`insert u (V₀ ∪ W_R ∪ W_B)`! -/
lemma exists_apex_star_packing (G : SimpleGraph V) (u : V) (V₀ W_R W_B : Finset V)
    (hu_not : u ∉ V₀ ∪ W_R ∪ W_B)
    (hdisj_VR : Disjoint V₀ W_R) (hdisj_VB : Disjoint V₀ W_B) (hdisj_RB : Disjoint W_R W_B)
    (hu_adj_R : ∀ w ∈ W_R, G.Adj u w)
    (hu_adj_B : ∀ w ∈ W_B, ¬ G.Adj u w)
    (hadj_R : ∀ v ∈ V₀, ∀ w ∈ W_R, G.Adj v w)
    (hadj_B : ∀ v ∈ V₀, ∀ w ∈ W_B, ¬ G.Adj v w)
    (hcap_R : V₀.card ≤ W_R.card)
    (hcap_B : V₀.card ≤ W_B.card) :
    ∃ P : Finset (Finset V),
      P.card = V₀.card ∧
      (∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
        T ⊆ insert u (V₀ ∪ W_R ∪ W_B) ∧
        (T ∩ V₀).card = 1 ∧ (T ∩ (W_R ∪ W_B)).card = 1) ∧
      (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) := by
  classical
  let V_R := V₀.filter (fun v ↦ G.Adj u v)
  let V_B := V₀.filter (fun v ↦ ¬ G.Adj u v)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq
      ((Finset.card_le_card (filter_subset (fun v ↦ G.Adj u v) V₀)).trans hcap_R)
  obtain ⟨U_B, hUB_sub, hUB_card⟩ :=
    Finset.exists_subset_card_eq
      ((Finset.card_le_card (filter_subset (fun v ↦ ¬ G.Adj u v) V₀)).trans hcap_B)
  let f_R : {v // v ∈ V_R} ≃ {w // w ∈ U_R} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hUR_card])
  let f_B : {v // v ∈ V_B} ≃ {w // w ∈ U_B} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hUB_card])
  let mkR (x : {v // v ∈ V_R}) : Finset V := {u, x.1, (f_R x).1}
  let mkB (x : {v // v ∈ V_B}) : Finset V := {u, x.1, (f_B x).1}
  let P_R := V_R.attach.image mkR
  let P_B := V_B.attach.image mkB
  have huV : u ∉ V₀ := fun h ↦ hu_not (mem_union_left _ (mem_union_left _ h))
  have huR : u ∉ W_R := fun h ↦ hu_not (mem_union_left _ (mem_union_right _ h))
  have huB : u ∉ W_B := fun h ↦ hu_not (mem_union_right _ h)
  have hmkR_V : ∀ x : {v // v ∈ V_R}, mkR x ∩ V₀ = {x.1} := by
    intro x; ext z; simp only [mkR, mem_inter, mem_insert, mem_singleton]
    have hxV : x.1 ∈ V₀ := (mem_filter.mp x.2).1
    have hw_not : (f_R x).1 ∉ V₀ := Finset.disjoint_right.mp hdisj_VR (hUR_sub (f_R x).2)
    constructor
    · rintro ⟨rfl | rfl | rfl, hzV⟩
      · exact False.elim (huV hzV)
      · rfl
      · exact False.elim (hw_not hzV)
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hxV⟩
  have hmkB_V : ∀ x : {v // v ∈ V_B}, mkB x ∩ V₀ = {x.1} := by
    intro x; ext z; simp only [mkB, mem_inter, mem_insert, mem_singleton]
    have hxV : x.1 ∈ V₀ := (mem_filter.mp x.2).1
    have hw_not : (f_B x).1 ∉ V₀ := Finset.disjoint_right.mp hdisj_VB (hUB_sub (f_B x).2)
    constructor
    · rintro ⟨rfl | rfl | rfl, hzV⟩
      · exact False.elim (huV hzV)
      · rfl
      · exact False.elim (hw_not hzV)
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hxV⟩
  have hmkR_W : ∀ x : {v // v ∈ V_R}, mkR x ∩ (W_R ∪ W_B) = {(f_R x).1} := by
    intro x; ext z; simp only [mkR, mem_inter, mem_insert, mem_singleton]
    have hx_not : x.1 ∉ W_R ∪ W_B := fun h ↦ (mem_union.mp h).elim
      (Finset.disjoint_left.mp hdisj_VR (mem_filter.mp x.2).1)
      (Finset.disjoint_left.mp hdisj_VB (mem_filter.mp x.2).1)
    have hu_notW : u ∉ W_R ∪ W_B := fun h ↦ (mem_union.mp h).elim huR huB
    have hwW : (f_R x).1 ∈ W_R ∪ W_B := mem_union_left _ (hUR_sub (f_R x).2)
    constructor
    · rintro ⟨rfl | rfl | rfl, hzW⟩
      · exact False.elim (hu_notW hzW)
      · exact False.elim (hx_not hzW)
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hwW⟩
  have hmkB_W : ∀ x : {v // v ∈ V_B}, mkB x ∩ (W_R ∪ W_B) = {(f_B x).1} := by
    intro x; ext z; simp only [mkB, mem_inter, mem_insert, mem_singleton]
    have hx_not : x.1 ∉ W_R ∪ W_B := fun h ↦ (mem_union.mp h).elim
      (Finset.disjoint_left.mp hdisj_VR (mem_filter.mp x.2).1)
      (Finset.disjoint_left.mp hdisj_VB (mem_filter.mp x.2).1)
    have hu_notW : u ∉ W_R ∪ W_B := fun h ↦ (mem_union.mp h).elim huR huB
    have hwW : (f_B x).1 ∈ W_R ∪ W_B := mem_union_right _ (hUB_sub (f_B x).2)
    constructor
    · rintro ⟨rfl | rfl | rfl, hzW⟩
      · exact False.elim (hu_notW hzW)
      · exact False.elim (hx_not hzW)
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hwW⟩
  have hinjR : Function.Injective mkR := fun x₁ x₂ hEq ↦ by
    have hV : ({x₁.1} : Finset V) = {x₂.1} := by rw [← hmkR_V x₁, ← hmkR_V x₂, hEq]
    exact Subtype.ext (mem_singleton.mp (hV ▸ mem_singleton_self x₁.1))
  have hinjB : Function.Injective mkB := fun x₁ x₂ hEq ↦ by
    have hV : ({x₁.1} : Finset V) = {x₂.1} := by rw [← hmkB_V x₁, ← hmkB_V x₂, hEq]
    exact Subtype.ext (mem_singleton.mp (hV ▸ mem_singleton_self x₁.1))
  have hdisj_PRB : Disjoint P_R P_B := by
    rw [Finset.disjoint_left]
    intro T hTR hTB
    obtain ⟨x, _, rfl⟩ := mem_image.mp hTR
    obtain ⟨y, _, hEq⟩ := mem_image.mp hTB
    have hV : ({y.1} : Finset V) = {x.1} := by rw [← hmkB_V y, ← hmkR_V x, hEq]
    have hyx : y.1 = x.1 := mem_singleton.mp (hV ▸ mem_singleton_self y.1)
    exact (mem_filter.mp y.2).2 (hyx ▸ (mem_filter.mp x.2).2)
  refine ⟨P_R ∪ P_B, ?_, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩
  · rw [card_union_of_disjoint hdisj_PRB, card_image_of_injective _ hinjR,
      card_image_of_injective _ hinjB, card_attach, card_attach,
      ← card_union_of_disjoint (disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp)]
    congr 1; ext v; simp only [mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hv ↦ (Classical.em (G.Adj u v)).imp (fun h ↦ ⟨hv, h⟩) (fun h ↦ ⟨hv, h⟩)⟩
  · rcases mem_union.mp hT with hTR | hTB
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hTR
      have hxV := (mem_filter.mp x.2).1
      have hwR := hUR_sub (f_R x).2
      refine ⟨by simp [mkR], Or.inl (is3Clique_iff.mpr ⟨u, x.1, (f_R x).1,
        (mem_filter.mp x.2).2, hu_adj_R _ hwR, hadj_R x.1 hxV (f_R x).1 hwR, rfl⟩), ?_, ?_, ?_⟩
      · intro z hz; simp only [mkR, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ hxV))
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ hwR))
      · rw [hmkR_V x, card_singleton]
      · rw [hmkR_W x, card_singleton]
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hTB
      have hxV := (mem_filter.mp x.2).1
      have hwB := hUB_sub (f_B x).2
      have hux_ne : u ≠ x.1 := fun h ↦ huV (h ▸ hxV)
      have huw_ne : u ≠ (f_B x).1 := fun h ↦ huB (h ▸ hwB)
      have hxw_ne : x.1 ≠ (f_B x).1 := fun h ↦
        Finset.disjoint_left.mp hdisj_VB hxV (h ▸ hwB)
      refine ⟨by simp [mkB], Or.inr (is3Clique_iff.mpr ⟨u, x.1, (f_B x).1,
        (compl_adj G _ _).mpr ⟨hux_ne, (mem_filter.mp x.2).2⟩,
        (compl_adj G _ _).mpr ⟨huw_ne, hu_adj_B _ hwB⟩,
        (compl_adj G _ _).mpr ⟨hxw_ne, hadj_B x.1 hxV (f_B x).1 hwB⟩, rfl⟩), ?_, ?_, ?_⟩
      · intro z hz; simp only [mkB, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ hxV))
        · exact mem_insert_of_mem (mem_union_right _ hwB)
      · rw [hmkB_V x, card_singleton]
      · rw [hmkB_W x, card_singleton]
  · intro z hz
    rcases mem_inter.mp hz with ⟨hz1, hz2⟩
    rcases mem_union.mp h₁ with h1R | h1B <;> rcases mem_union.mp h₂ with h2R | h2B
    · obtain ⟨x₁, _, rfl⟩ := mem_image.mp h1R
      obtain ⟨x₂, _, rfl⟩ := mem_image.mp h2R
      have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg mkR h)
      have hw_ne : (f_R x₁).1 ≠ (f_R x₂).1 := fun h ↦ hx_ne (f_R.injective (Subtype.ext h))
      simp only [mkR, mem_insert, mem_singleton] at hz1 hz2 ⊢
      rcases hz1 with h1 | h1 | h1
      · exact h1
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (hx_ne (Subtype.ext (h1.symm.trans h2)))
        · exact False.elim (Finset.disjoint_left.mp hdisj_VR (mem_filter.mp x₁.2).1
            ((h1.symm.trans h2) ▸ hUR_sub (f_R x₂).2))
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (Finset.disjoint_right.mp hdisj_VR (hUR_sub (f_R x₁).2)
            ((h1.symm.trans h2) ▸ (mem_filter.mp x₂.2).1))
        · exact False.elim (hw_ne (h1.symm.trans h2))
    · obtain ⟨x₁, _, rfl⟩ := mem_image.mp h1R
      obtain ⟨x₂, _, rfl⟩ := mem_image.mp h2B
      have hv_ne : x₁.1 ≠ x₂.1 := fun h ↦ (mem_filter.mp x₂.2).2 (h ▸ (mem_filter.mp x₁.2).2)
      simp only [mkR, mkB, mem_insert, mem_singleton] at hz1 hz2 ⊢
      rcases hz1 with h1 | h1 | h1
      · exact h1
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (hv_ne (h1.symm.trans h2))
        · exact False.elim (Finset.disjoint_left.mp hdisj_VB (mem_filter.mp x₁.2).1
            ((h1.symm.trans h2) ▸ hUB_sub (f_B x₂).2))
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (Finset.disjoint_right.mp hdisj_VR (hUR_sub (f_R x₁).2)
            ((h1.symm.trans h2) ▸ (mem_filter.mp x₂.2).1))
        · exact False.elim (Finset.disjoint_left.mp hdisj_RB (hUR_sub (f_R x₁).2)
            ((h1.symm.trans h2) ▸ hUB_sub (f_B x₂).2))
    · obtain ⟨x₁, _, rfl⟩ := mem_image.mp h1B
      obtain ⟨x₂, _, rfl⟩ := mem_image.mp h2R
      have hv_ne : x₁.1 ≠ x₂.1 := fun h ↦ (mem_filter.mp x₁.2).2 (h ▸ (mem_filter.mp x₂.2).2)
      simp only [mkR, mkB, mem_insert, mem_singleton] at hz1 hz2 ⊢
      rcases hz1 with h1 | h1 | h1
      · exact h1
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (hv_ne (h1.symm.trans h2))
        · exact False.elim (Finset.disjoint_left.mp hdisj_VR (mem_filter.mp x₁.2).1
            ((h1.symm.trans h2) ▸ hUR_sub (f_R x₂).2))
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (Finset.disjoint_right.mp hdisj_VB (hUB_sub (f_B x₁).2)
            ((h1.symm.trans h2) ▸ (mem_filter.mp x₂.2).1))
        · exact False.elim (Finset.disjoint_right.mp hdisj_RB (hUB_sub (f_B x₁).2)
            ((h1.symm.trans h2) ▸ hUR_sub (f_R x₂).2))
    · obtain ⟨x₁, _, rfl⟩ := mem_image.mp h1B
      obtain ⟨x₂, _, rfl⟩ := mem_image.mp h2B
      have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg mkB h)
      have hw_ne : (f_B x₁).1 ≠ (f_B x₂).1 := fun h ↦ hx_ne (f_B.injective (Subtype.ext h))
      simp only [mkB, mem_insert, mem_singleton] at hz1 hz2 ⊢
      rcases hz1 with h1 | h1 | h1
      · exact h1
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (hx_ne (Subtype.ext (h1.symm.trans h2)))
        · exact False.elim (Finset.disjoint_left.mp hdisj_VB (mem_filter.mp x₁.2).1
            ((h1.symm.trans h2) ▸ hUB_sub (f_B x₂).2))
      · rcases hz2 with h2 | h2 | h2
        · exact h2
        · exact False.elim (Finset.disjoint_right.mp hdisj_VB (hUB_sub (f_B x₁).2)
            ((h1.symm.trans h2) ▸ (mem_filter.mp x₂.2).1))
        · exact False.elim (hw_ne (h1.symm.trans h2))

omit [Fintype V] [DecidableEq V] in
/-- Helper: given any subset `S` and `c : ℕ`, extracts `C ⊆ S` with `C.card = min c S.card`. -/
lemma exists_capped_subset (S : Finset V) (c : ℕ) :
    ∃ C : Finset V, C ⊆ S ∧ C.card = min c S.card := by
  by_cases hle : c ≤ S.card
  · obtain ⟨C, hCS, hc⟩ := Finset.exists_subset_card_eq hle
    exact ⟨C, hCS, by rw [hc, Nat.min_eq_left hle]⟩
  · exact ⟨S, Subset.refl _, by rw [Nat.min_eq_right (by omega)]⟩

/-- Cardinality bound on cross-edges of `P.biUnion triangleEdges` in `crossEdges X Y`:
if every `T ∈ P` has `T.card = 3`, `u ∈ T`, `u ∉ X ∪ Y` (`Disjoint X Y`), `T₁ ∩ T₂ ⊆ {u}` for
`T₁ ≠ T₂ ∈ P`, and `T ∩ Y ⊆ W` for some `W ⊆ Y`, then
`(crossEdges X Y ∩ P.biUnion triangleEdges).card ≤ W.card`! -/
lemma card_cross_used_le_of_target_subset {u : V} {X Y W : Finset V}
    (hXY : Disjoint X Y) (huX : u ∉ X) (huY : u ∉ Y) (_hWY : W ⊆ Y)
    {P : Finset (Finset V)}
    (hcard3 : ∀ T ∈ P, T.card = 3)
    (hapex : ∀ T ∈ P, u ∈ T)
    (hinter_u : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u})
    (hTW : ∀ T ∈ P, T ∩ Y ⊆ W) :
    (crossEdges X Y ∩ P.biUnion triangleEdges).card ≤ W.card := by
  classical
  -- Map each `e ∈ crossEdges X Y ∩ P.biUnion triangleEdges` to its unique `Y`-endpoint, which lies in `W`!
  let yOf (e : Sym2 V) : V :=
    if h : ∃ y ∈ W, y ∈ e then Classical.choose h else u
  refine Finset.card_le_card_of_injOn yOf (fun e he ↦ ?_) (fun e₁ h₁ e₂ h₂ hEq ↦ ?_)
  · rcases mem_inter.mp he with ⟨hec, hebi⟩
    obtain ⟨T, hTP, heT⟩ := mem_biUnion.mp hebi
    have hex : ∃ y ∈ W, y ∈ e := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases mem_triangleEdges_iff.mp heT with ⟨_, haT, hbT⟩
        rcases (mem_crossEdges_iff hXY).mp hec with ⟨_, hbY⟩ | ⟨haY, _⟩
        · exact ⟨b, hTW T hTP (mem_inter.mpr ⟨hbT, hbY⟩), by simp⟩
        · exact ⟨a, hTW T hTP (mem_inter.mpr ⟨haT, haY⟩), by simp⟩
    dsimp only [yOf]; simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).1
  · rcases mem_inter.mp h₁ with ⟨hec₁, hebi₁⟩
    rcases mem_inter.mp h₂ with ⟨hec₂, hebi₂⟩
    obtain ⟨T₁, hT₁, heT₁⟩ := mem_biUnion.mp hebi₁
    obtain ⟨T₂, hT₂, heT₂⟩ := mem_biUnion.mp hebi₂
    have hex₁ : ∃ y ∈ W, y ∈ e₁ := by
      induction e₁ using Sym2.ind with
      | _ a b =>
        rcases mem_triangleEdges_iff.mp heT₁ with ⟨_, haT, hbT⟩
        rcases (mem_crossEdges_iff hXY).mp hec₁ with ⟨_, hbY⟩ | ⟨haY, _⟩
        · exact ⟨b, hTW T₁ hT₁ (mem_inter.mpr ⟨hbT, hbY⟩), by simp⟩
        · exact ⟨a, hTW T₁ hT₁ (mem_inter.mpr ⟨haT, haY⟩), by simp⟩
    have hex₂ : ∃ y ∈ W, y ∈ e₂ := by
      induction e₂ using Sym2.ind with
      | _ a b =>
        rcases mem_triangleEdges_iff.mp heT₂ with ⟨_, haT, hbT⟩
        rcases (mem_crossEdges_iff hXY).mp hec₂ with ⟨_, hbY⟩ | ⟨haY, _⟩
        · exact ⟨b, hTW T₂ hT₂ (mem_inter.mpr ⟨hbT, hbY⟩), by simp⟩
        · exact ⟨a, hTW T₂ hT₂ (mem_inter.mpr ⟨haT, haY⟩), by simp⟩
    dsimp only [yOf] at hEq
    simp only [hex₁, hex₂, ↓reduceDIte] at hEq
    let y₀ := Classical.choose hex₁
    have hy₀1 : y₀ ∈ e₁ := (Classical.choose_spec hex₁).2
    have hy₀2 : y₀ ∈ e₂ := by
      dsimp only [y₀]; rw [hEq]; exact (Classical.choose_spec hex₂).2
    have hu_not1 : u ∉ e₁ := by
      induction e₁ using Sym2.ind with
      | _ a b =>
        intro hu_e
        rcases (mem_crossEdges_iff hXY).mp hec₁ with ⟨haX, hbY⟩ | ⟨haY, hbX⟩ <;>
        rcases Sym2.mem_iff.mp hu_e with rfl | rfl
        · exact huX haX
        · exact huY hbY
        · exact huY haY
        · exact huX hbX
    have hu_not2 : u ∉ e₂ := by
      induction e₂ using Sym2.ind with
      | _ a b =>
        intro hu_e
        rcases (mem_crossEdges_iff hXY).mp hec₂ with ⟨haX, hbY⟩ | ⟨haY, hbX⟩ <;>
        rcases Sym2.mem_iff.mp hu_e with rfl | rfl
        · exact huX haX
        · exact huY hbY
        · exact huY haY
        · exact huX hbX
    have hm := isEdgeMatching_of_apex_triangles hcard3 hapex
      (fun A₁ hA₁ A₂ hA₂ hne ↦ disjoint_triangleEdges_of_inter_le_one
        ((Finset.card_le_card (hinter_u A₁ hA₁ A₂ hA₂ hne)).trans (le_of_eq (card_singleton u))))
    by_contra hne_e
    exact hm e₁ (mem_filter.mpr ⟨hebi₁, hu_not1⟩) e₂ (mem_filter.mpr ⟨hebi₂, hu_not2⟩) hne_e y₀
      ⟨hy₀1, hy₀2⟩

/-- Reusable sub-pentagon gluing caller 1 (balanced blobs $3 \le |A_i| \le 6$, $||A_i| - |A_j|| \le 1$):
any `{u}`-disjoint collection `P` of monochromatic 3-cliques through `u` hitting each `A i` in
at most 1 vertex yields `fpack G ≥ 3 * ∑ ((A i).card).choose 2 + 3 * P.card`! -/
lemma fpack_subPentagon_matching_lower {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A)
    (hge3 : ∀ i : Fin 5, 3 ≤ (A i).card) (hle6 : ∀ i : Fin 5, (A i).card ≤ 6)
    (hdiff1 : ∀ i j : Fin 5, (A i).card ≤ (A j).card + 1)
    {P : Finset (Finset V)}
    (hP_mono : ∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      ∀ i : Fin 5, (T ∩ A i).card ≤ 1)
    (hP_inter : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) :
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * (P.card : ℝ) ≤ fpack G := by
  classical
  have hcard3 : ∀ T ∈ P, T.card = 3 := fun T hT ↦
    (hP_mono T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2)
  have hP_edisj : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂) :=
    fun T₁ h₁ T₂ h₂ hne ↦ disjoint_triangleEdges_of_inter_le_one
      ((Finset.card_le_card (hP_inter T₁ h₁ T₂ h₂ hne)).trans (le_of_eq (card_singleton u)))
  let P_R := P.filter (fun T ↦ G.IsNClique 3 T)
  let P_B := P.filter (fun T ↦ Gᶜ.IsNClique 3 T)
  have hPRB_union : P_R ∪ P_B = P := by
    ext T; simp only [P_R, P_B, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hT ↦ (hP_mono T hT).2.1.elim (fun h ↦ Or.inl ⟨hT, h⟩) (fun h ↦ Or.inr ⟨hT, h⟩)⟩
  have hPRB_disj : Disjoint P_R P_B := by
    rw [Finset.disjoint_left]
    intro T hR hB
    obtain ⟨a, b, _, hab, _, _, rfl⟩ := is3Clique_iff.mp (mem_filter.mp hR).2
    have hclB := (mem_filter.mp hB).2
    exact ((compl_adj G a b).mp (hclB.1 (by simp) (by simp) (G.ne_of_adj hab))).2 hab
  have hPRB_card : P_R.card + P_B.card = P.card := by
    rw [← card_union_of_disjoint hPRB_disj, hPRB_union]
  let E_used := (P_R ∪ P_B).biUnion triangleEdges
  have hmatch_global : IsEdgeMatching (E_used.filter (fun e ↦ u ∉ e)) := by
    dsimp only [E_used]; rw [hPRB_union]
    exact isEdgeMatching_of_apex_triangles hcard3 (fun T hT ↦ (hP_mono T hT).1) hP_edisj
  have hmatch_pair : ∀ {a b : Fin 5} (hab : a ≠ b),
      IsEdgeMatching (crossEdges (A a) (A b) ∩ E_used) := by
    intro a b hab
    refine hmatch_global.mono fun e he ↦ ?_
    rcases mem_inter.mp he with ⟨hec, heu⟩
    refine mem_filter.mpr ⟨heu, fun hu_in ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases Sym2.mem_iff.mp hu_in with rfl | rfl
      · exact hsub.1.2.1 a hx
      · exact hsub.1.2.1 b hy
      · exact hsub.1.2.1 b hx
      · exact hsub.1.2.1 a hy
  let E_R (i : Fin 5) := crossEdges (A i) (A (i + 1)) \ (crossEdges (A i) (A (i + 1)) ∩ E_used)
  let E_B (j : Fin 5) := crossEdges (A (2 * j)) (A (2 * (j + 1))) \
    (crossEdges (A (2 * j)) (A (2 * (j + 1))) ∩ E_used)
  have hexR : ∀ i : Fin 5, ∃ w, IsCrossHalfPacking (A i) (A (i + 1)) (E_R i) w := fun i ↦
    prop_AB_matching (hsub.1.2.2.1 i (i + 1) (fin5_ne_add_one i))
      (hge3 i) (hge3 (i + 1)) (hle6 i) (hle6 (i + 1))
      (hdiff1 i (i + 1)) (hdiff1 (i + 1) i) inter_subset_left (hmatch_pair (fin5_ne_add_one i))
  have hexB : ∀ j : Fin 5, ∃ w, IsCrossHalfPacking (A (2 * j)) (A (2 * (j + 1))) (E_B j) w := fun j ↦
    prop_AB_matching (hsub.1.2.2.1 _ _ (doubleEquivFin5.injective.ne (fin5_ne_add_one j)))
      (hge3 _) (hge3 _) (hle6 _) (hle6 _)
      (hdiff1 _ _) (hdiff1 _ _) inter_subset_left
      (hmatch_pair (doubleEquivFin5.injective.ne (fin5_ne_add_one j)))
  have hwR0 := fiveCyclePacking_of_pairwise hsub.1.2.2.1 (fun _ ↦ sdiff_subset)
    (fun i ↦ Classical.choose_spec (hexR i))
  have hwB0 := fiveCyclePacking_of_pairwise
    (fun j₁ j₂ hne ↦ hsub.1.2.2.1 _ _ (doubleEquivFin5.injective.ne hne))
    (fun _ ↦ sdiff_subset) (fun j ↦ Classical.choose_spec (hexB j))
  have hlow := fpack_pentagon_gluing_lower G A hsub.1.2.2.1 P_R P_B
    (fun T hT ↦ (mem_filter.mp hT).2)
    (fun T hT ↦ (mem_filter.mp hT).2)
    (fun T₁ h₁ T₂ h₂ hne ↦ hP_edisj T₁ (mem_filter.mp h₁).1 T₂ (mem_filter.mp h₂).1 hne)
    (fun T₁ h₁ T₂ h₂ hne ↦ hP_edisj T₁ (mem_filter.mp h₁).1 T₂ (mem_filter.mp h₂).1 hne)
    (fun T hT i ↦ disjoint_triangleEdges_intraEdges_of_inter_le_one
      ((hP_mono T (hPRB_union ▸ hT)).2.2 i))
    E_R E_B
    (fun i e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      refine ⟨hec, ?_, fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 i (i + 1) (fin5_ne_add_one i))).mp hec with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hsub.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) x hx y hy
        · exact (hsub.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) y hy x hx).symm)
    (fun j e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      refine ⟨hec, ?_, fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hjj : 2 * j ≠ 2 * (j + 1) := doubleEquivFin5.injective.ne (fin5_ne_add_one j)
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 _ _ hjj)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne, hsub.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) x hx y hy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_right.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne, fun hadj ↦
            hsub.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) y hy x hx hadj.symm⟩)
    hwR0 hwB0
  rw [hPRB_card] at hlow
  push_cast at hlow ⊢
  linarith

/-- Reusable sub-pentagon gluing caller 2 (`lem_pentagon_two_to_five` and
`lem_pentagon_three_four_four_four_five`): handles BOTH sizes in `{3, 4, 5}` (requiring `≤ 2`
used edges between any `(3, 5)` pair) AND sizes in `{2, 3, 4}` with a unique `2`-blob (requiring
`≤ 2` used edges between every pair)! -/
lemma fpack_subPentagon_bounded2_lower {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A)
    {P : Finset (Finset V)}
    (hP_mono : ∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      ∀ i : Fin 5, (T ∩ A i).card ≤ 1)
    (hP_inter : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u})
    (hregime :
      ((∀ i : Fin 5, 3 ≤ (A i).card ∧ (A i).card ≤ 5) ∧
        (∀ a b : Fin 5, (A a).card = 3 → (A b).card = 5 →
          (crossEdges (A a) (A b) ∩ P.biUnion triangleEdges).card ≤ 2)) ∨
      (∃ i₂ : Fin 5, (A i₂).card = 2 ∧
        (∀ j : Fin 5, j ≠ i₂ → 3 ≤ (A j).card ∧ (A j).card ≤ 4) ∧
        (∀ a b : Fin 5, a ≠ b → (crossEdges (A a) (A b) ∩ P.biUnion triangleEdges).card ≤ 2))) :
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * (P.card : ℝ) ≤ fpack G := by
  classical
  have hcard3 : ∀ T ∈ P, T.card = 3 := fun T hT ↦
    (hP_mono T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2)
  have hP_edisj : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂) :=
    fun T₁ h₁ T₂ h₂ hne ↦ disjoint_triangleEdges_of_inter_le_one
      ((Finset.card_le_card (hP_inter T₁ h₁ T₂ h₂ hne)).trans (le_of_eq (card_singleton u)))
  let P_R := P.filter (fun T ↦ G.IsNClique 3 T)
  let P_B := P.filter (fun T ↦ Gᶜ.IsNClique 3 T)
  have hPRB_union : P_R ∪ P_B = P := by
    ext T; simp only [P_R, P_B, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hT ↦ (hP_mono T hT).2.1.elim (fun h ↦ Or.inl ⟨hT, h⟩) (fun h ↦ Or.inr ⟨hT, h⟩)⟩
  have hPRB_disj : Disjoint P_R P_B := by
    rw [Finset.disjoint_left]
    intro T hR hB
    obtain ⟨a, b, _, hab, _, _, rfl⟩ := is3Clique_iff.mp (mem_filter.mp hR).2
    have hclB := (mem_filter.mp hB).2
    exact ((compl_adj G a b).mp (hclB.1 (by simp) (by simp) (G.ne_of_adj hab))).2 hab
  have hPRB_card : P_R.card + P_B.card = P.card := by
    rw [← card_union_of_disjoint hPRB_disj, hPRB_union]
  let E_used := (P_R ∪ P_B).biUnion triangleEdges
  have hE_used_eq : E_used = P.biUnion triangleEdges := by dsimp only [E_used]; rw [hPRB_union]
  have hmatch_global : IsEdgeMatching (E_used.filter (fun e ↦ u ∉ e)) := by
    rw [hE_used_eq]
    exact isEdgeMatching_of_apex_triangles hcard3 (fun T hT ↦ (hP_mono T hT).1) hP_edisj
  have hsub_nonu : ∀ {a b : Fin 5} (hab : a ≠ b),
      crossEdges (A a) (A b) ∩ E_used ⊆ E_used.filter (fun e ↦ u ∉ e) := by
    intro a b hab e he
    rcases mem_inter.mp he with ⟨hec, heu⟩
    refine mem_filter.mpr ⟨heu, fun hu_in ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases Sym2.mem_iff.mp hu_in with rfl | rfl
      · exact hsub.1.2.1 a hx
      · exact hsub.1.2.1 b hy
      · exact hsub.1.2.1 b hx
      · exact hsub.1.2.1 a hy
  let E_R (i : Fin 5) := crossEdges (A i) (A (i + 1)) \ (crossEdges (A i) (A (i + 1)) ∩ E_used)
  let E_B (j : Fin 5) := crossEdges (A (2 * j)) (A (2 * (j + 1))) \
    (crossEdges (A (2 * j)) (A (2 * (j + 1))) ∩ E_used)
  -- Build `IsFiveCycleCrossPacking` uniformly for any permutation `σ : Fin 5 ≃ Fin 5`:
  have hbuild_cycle : ∀ (σ : Fin 5 ≃ Fin 5),
      ∃ w0, IsFiveCycleCrossPacking (fun k ↦ A (σ k))
        (fun k ↦ crossEdges (A (σ k)) (A (σ (k + 1))) \
          (crossEdges (A (σ k)) (A (σ (k + 1))) ∩ E_used)) w0 := by
    intro σ
    have hB_disj : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → Disjoint (A (σ k₁)) (A (σ k₂)) :=
      fun k₁ k₂ hne ↦ hsub.1.2.2.1 _ _ (σ.injective.ne hne)
    rcases hregime with ⟨h35, hcap35⟩ | ⟨i₂, hi₂_card, hrest34, hcap_all⟩
    · -- Regime A: sizes in `{3, 4, 5}`, pairwise `prop_AB_matching` or `prop_AB_three_five`:
      have hex_pair : ∀ k : Fin 5, ∃ w, IsCrossHalfPacking (A (σ k)) (A (σ (k + 1)))
          (crossEdges (A (σ k)) (A (σ (k + 1))) \
            (crossEdges (A (σ k)) (A (σ (k + 1))) ∩ E_used)) w := by
        intro k
        have hne_k : σ k ≠ σ (k + 1) := σ.injective.ne (fin5_ne_add_one k)
        have hm_k : IsEdgeMatching (crossEdges (A (σ k)) (A (σ (k + 1))) ∩ E_used) :=
          hmatch_global.mono (hsub_nonu hne_k)
        have hk1 := h35 (σ k); have hk2 := h35 (σ (k + 1))
        by_cases h35_pair : ((A (σ k)).card = 3 ∧ (A (σ (k + 1))).card = 5) ∨
            ((A (σ k)).card = 5 ∧ (A (σ (k + 1))).card = 3)
        · rcases h35_pair with ⟨c3, c5⟩ | ⟨c5, c3⟩
          · exact prop_AB_three_five (hB_disj k (k + 1) (fin5_ne_add_one k)) c3 c5
              inter_subset_left hm_k (by rw [hE_used_eq]; exact hcap35 _ _ c3 c5)
          · have hm_swap : IsEdgeMatching (crossEdges (A (σ (k + 1))) (A (σ k)) ∩ E_used) := by
              rw [crossEdges_comm]; exact hm_k
            obtain ⟨w, hw⟩ := prop_AB_three_five (hB_disj (k + 1) k (fin5_ne_add_one k).symm) c3 c5
              inter_subset_left hm_swap (by rw [hE_used_eq]; exact hcap35 _ _ c3 c5)
            rw [crossEdges_comm] at hw
            exact ⟨w, hw.symm⟩
        · exact prop_AB_matching (hB_disj k (k + 1) (fin5_ne_add_one k))
            hk1.1 hk2.1 (by omega) (by omega) (by omega) (by omega) inter_subset_left hm_k
      exact ⟨_, fiveCyclePacking_of_pairwise hB_disj (fun _ ↦ sdiff_subset)
        (fun k ↦ Classical.choose_spec (hex_pair k))⟩
    · -- Regime B: unique `2`-blob at `k₀ := σ.symm i₂`, `2 + 2 + 1 = 5` via `prop_ABC`:
      generalize hk₀_def : σ.symm i₂ = k₀
      have hk₀_eq : σ k₀ = i₂ := by rw [← hk₀_def]; exact σ.apply_symm_apply i₂
      have hk₀_card : (A (σ k₀)).card = 2 := by rw [hk₀_eq]; exact hi₂_card
      have hk_ne : ∀ k : Fin 5, k ≠ k₀ → (A (σ k)).card = 3 ∨ (A (σ k)).card = 4 := by
        intro k hk
        have := hrest34 (σ k) (fun h ↦ hk (σ.injective (h.trans hk₀_eq.symm)))
        omega
      let Ek (k : Fin 5) := crossEdges (A (σ k)) (A (σ (k + 1))) \
        (crossEdges (A (σ k)) (A (σ (k + 1))) ∩ E_used)
      -- Left 3-blob `(B k₀, B (k₀ - 1), B (k₀ - 2))` using `Ek (k₀ - 1)` and `Ek (k₀ - 2)`:
      have hm1 : k₀ - 1 + 1 = k₀ := fin5_sub_one_add_one k₀
      have hm2 : k₀ - 2 + 1 = k₀ - 1 := fin5_sub_two_add_one k₀
      have hp1 : k₀ + 1 + 1 = k₀ + 2 := fin5_add_one_add_one k₀
      have hp2 : k₀ + 2 + 1 = k₀ - 2 := fin5_add_two_add_one k₀
      -- Build `wL` on `(A (σ k₀), A (σ (k₀ - 1)), A (σ (k₀ - 2)))`:
      obtain ⟨wL, hwL⟩ : ∃ wL, IsThreeBlobPacking (A (σ k₀)) (A (σ (k₀ - 1))) (A (σ (k₀ - 2)))
          (Ek (k₀ - 1)) (Ek (k₀ - 2)) wL := by
        let F_AB := crossEdges (A (σ k₀)) (A (σ (k₀ - 1))) ∩ E_used
        let F_BC := crossEdges (A (σ (k₀ - 1))) (A (σ (k₀ - 2))) ∩ E_used
        have hne1 : k₀ ≠ k₀ - 1 := fin5_ne_sub_one k₀
        have hne2 : k₀ - 1 ≠ k₀ - 2 := by clear * -; revert k₀; decide
        have hne3 : k₀ ≠ k₀ - 2 := by clear * -; revert k₀; decide
        have hm_union : IsEdgeMatching (F_AB ∪ F_BC) :=
          hmatch_global.mono (union_subset (hsub_nonu (σ.injective.ne hne1))
            (hsub_nonu (σ.injective.ne hne2)))
        have hFBC_le2 : F_BC.card ≤ 2 := by
          dsimp only [F_BC]; rw [hE_used_eq]; exact hcap_all _ _ (σ.injective.ne hne2)
        obtain ⟨wL, hwL⟩ := prop_ABC (hB_disj _ _ hne1) (hB_disj _ _ hne2) (hB_disj _ _ hne3)
          hk₀_card (hk_ne _ hne1.symm) (hk_ne _ hne3.symm)
          inter_subset_left inter_subset_left hm_union hFBC_le2
        have hEq1 : crossEdges (A (σ k₀)) (A (σ (k₀ - 1))) \ F_AB = Ek (k₀ - 1) := by
          dsimp only [F_AB, Ek]; rw [hm1, crossEdges_comm (A (σ k₀)) (A (σ (k₀ - 1)))]
        have hEq2 : crossEdges (A (σ (k₀ - 1))) (A (σ (k₀ - 2))) \ F_BC = Ek (k₀ - 2) := by
          dsimp only [F_BC, Ek]; rw [hm2, crossEdges_comm (A (σ (k₀ - 1))) (A (σ (k₀ - 2)))]
        rw [hEq1, hEq2] at hwL
        exact ⟨wL, hwL⟩
      -- Build `wR` on `(A (σ k₀), A (σ (k₀ + 1)), A (σ (k₀ + 2)))`:
      obtain ⟨wR, hwR⟩ : ∃ wR, IsThreeBlobPacking (A (σ k₀)) (A (σ (k₀ + 1))) (A (σ (k₀ + 2)))
          (Ek k₀) (Ek (k₀ + 1)) wR := by
        let F_AB := crossEdges (A (σ k₀)) (A (σ (k₀ + 1))) ∩ E_used
        let F_BC := crossEdges (A (σ (k₀ + 1))) (A (σ (k₀ + 2))) ∩ E_used
        have hne1 : k₀ ≠ k₀ + 1 := fin5_ne_add_one k₀
        have hne2 : k₀ + 1 ≠ k₀ + 2 := by clear * -; revert k₀; decide
        have hne3 : k₀ ≠ k₀ + 2 := by clear * -; revert k₀; decide
        have hm_union : IsEdgeMatching (F_AB ∪ F_BC) :=
          hmatch_global.mono (union_subset (hsub_nonu (σ.injective.ne hne1))
            (hsub_nonu (σ.injective.ne hne2)))
        have hFBC_le2 : F_BC.card ≤ 2 := by
          dsimp only [F_BC]; rw [hE_used_eq]; exact hcap_all _ _ (σ.injective.ne hne2)
        obtain ⟨wR, hwR⟩ := prop_ABC (hB_disj _ _ hne1) (hB_disj _ _ hne2) (hB_disj _ _ hne3)
          hk₀_card (hk_ne _ hne1.symm) (hk_ne _ hne3.symm)
          inter_subset_left inter_subset_left hm_union hFBC_le2
        have hEq2 : crossEdges (A (σ (k₀ + 1))) (A (σ (k₀ + 2))) \ F_BC = Ek (k₀ + 1) := by
          dsimp only [F_BC, Ek]; rw [hp1]
        rw [hEq2] at hwR
        exact ⟨wR, hwR⟩
      -- Build `wOpp` on `(A (σ (k₀ + 2)), A (σ (k₀ - 2)))`:
      obtain ⟨wOpp, hwOpp⟩ : ∃ wOpp, IsCrossHalfPacking (A (σ (k₀ + 2))) (A (σ (k₀ - 2)))
          (Ek (k₀ + 2)) wOpp := by
        have hneO : k₀ + 2 ≠ k₀ - 2 := by clear * -; revert k₀; decide
        have hc1 := hk_ne _ (show k₀ + 2 ≠ k₀ by clear * -; revert k₀; decide)
        have hc2 := hk_ne _ (show k₀ - 2 ≠ k₀ by clear * -; revert k₀; decide)
        obtain ⟨wO, hwO⟩ := prop_AB_matching (hB_disj _ _ hneO)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (F := crossEdges (A (σ (k₀ + 2))) (A (σ (k₀ - 2))) ∩ E_used)
          inter_subset_left (hmatch_global.mono (hsub_nonu (σ.injective.ne hneO)))
        have hEqO : crossEdges (A (σ (k₀ + 2))) (A (σ (k₀ - 2))) \
            (crossEdges (A (σ (k₀ + 2))) (A (σ (k₀ - 2))) ∩ E_used) = Ek (k₀ + 2) := by
          dsimp only [Ek]; rw [hp2]
        rw [hEqO] at hwO
        exact ⟨wO, hwO⟩
      exact ⟨_, fiveCyclePacking_of_two_three_one hB_disj (fun _ ↦ sdiff_subset) k₀ hwL hwR hwOpp⟩
  obtain ⟨w_R0, hwR0⟩ := hbuild_cycle (Equiv.refl (Fin 5))
  obtain ⟨w_B0, hwB0⟩ := hbuild_cycle doubleEquivFin5
  have hlow := fpack_pentagon_gluing_lower G A hsub.1.2.2.1 P_R P_B
    (fun T hT ↦ (mem_filter.mp hT).2)
    (fun T hT ↦ (mem_filter.mp hT).2)
    (fun T₁ h₁ T₂ h₂ hne ↦ hP_edisj T₁ (mem_filter.mp h₁).1 T₂ (mem_filter.mp h₂).1 hne)
    (fun T₁ h₁ T₂ h₂ hne ↦ hP_edisj T₁ (mem_filter.mp h₁).1 T₂ (mem_filter.mp h₂).1 hne)
    (fun T hT i ↦ disjoint_triangleEdges_intraEdges_of_inter_le_one
      ((hP_mono T (hPRB_union ▸ hT)).2.2 i))
    E_R E_B
    (fun i e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      refine ⟨hec, ?_, fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 i (i + 1) (fin5_ne_add_one i))).mp hec with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hsub.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) x hx y hy
        · exact (hsub.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) y hy x hx).symm)
    (fun j e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      refine ⟨hec, ?_, fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hjj : 2 * j ≠ 2 * (j + 1) := doubleEquivFin5.injective.ne (fin5_ne_add_one j)
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 _ _ hjj)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne, hsub.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) x hx y hy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_right.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne, fun hadj ↦
            hsub.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) y hy x hx hadj.symm⟩)
    (by simpa [E_R] using hwR0)
    (by simpa [E_B, doubleEquivFin5] using hwB0)
  rw [hPRB_card] at hlow
  push_cast at hlow ⊢
  linarith

/-- Helper turning `2` disjoint bad transversals `S₁, S₂` + `m` extra disjoint transversals in
`(A i) \ {S₁ i, S₂ i}` into `4 + m` `{u}`-disjoint monochromatic triangles through `u`! -/
lemma pack_of_two_bad_and_extra_transversals {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {A : Fin 5 → Finset V}
    (hA : IsSubPartition u A)
    (hred : ∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) → ∀ x ∈ A i, ∀ y ∈ A j, G.Adj x y)
    (hblue : ∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) → ∀ x ∈ A i, ∀ y ∈ A j, ¬ G.Adj x y)
    {S₁ S₂ : Fin 5 → V}
    (hS12 : ∀ i : Fin 5, S₁ i ∈ A i ∧ S₂ i ∈ A i ∧ S₁ i ≠ S₂ i)
    (hbad1 : hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₁ i))))
    (hbad2 : hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₂ i))))
    (m : ℕ) (hcard_rem : ∀ i : Fin 5, m + 2 ≤ (A i).card) :
    ∃ P : Finset (Finset V),
      P.card = m + 4 ∧
      (∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
        T ⊆ insert u (Finset.univ.biUnion A) ∧
        ∀ i : Fin 5, (T ∩ A i).card ≤ 1) ∧
      (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) ∧
      (m = 0 → (∀ T ∈ P, T ⊆ insert u (Finset.univ.image S₁ ∪ Finset.univ.image S₂)) ∧
        ∀ a b : Fin 5, a ≠ b →
          (crossEdges (A a) (A b) ∩ P.biUnion triangleEdges).card ≤ 2) := by
  classical
  -- Choose `m`-subsets `R i ⊆ (A i) \ {S₁ i, S₂ i}` and enumerations `eR i : Fin m ≃ R i`:
  have hrem_ge : ∀ i : Fin 5, m ≤ ((A i) \ {S₁ i, S₂ i}).card := by
    intro i
    have hsub2 : ({S₁ i, S₂ i} : Finset V) ⊆ A i := by
      intro z hz; simp at hz; rcases hz with rfl | rfl
      · exact (hS12 i).1
      · exact (hS12 i).2.1
    rw [Finset.card_sdiff_of_subset hsub2, card_pair (hS12 i).2.2]
    have := hcard_rem i; omega
  choose R hR_sub hR_card using fun i ↦ Finset.exists_subset_card_eq (hrem_ge i)
  let eR (i : Fin 5) : Fin m ≃ {v // v ∈ R i} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card i])).symm
  let S_ext (r : Fin m) (i : Fin 5) : V := (eR i r).1
  have hS_ext_A : ∀ (r : Fin m) (i : Fin 5), S_ext r i ∈ A i := fun r i ↦
    (mem_sdiff.mp (hR_sub i (eR i r).2)).1
  have hS_ext_ne12 : ∀ (r : Fin m) (i : Fin 5), S_ext r i ≠ S₁ i ∧ S_ext r i ≠ S₂ i := by
    intro r i
    have hnot := (mem_sdiff.mp (hR_sub i (eR i r).2)).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact hnot
  obtain ⟨T1a, T1b, h1_ne, h1_int, hu1a, hu1b, hc1a, hc1b, hs1a, hs1b, hk1a, hk1b⟩ :=
    obs_quintuple_transversal_two hA hred hblue (fun i ↦ (hS12 i).1) hbad1
  obtain ⟨T2a, T2b, h2_ne, h2_int, hu2a, hu2b, hc2a, hc2b, hs2a, hs2b, hk2a, hk2b⟩ :=
    obs_quintuple_transversal_two hA hred hblue (fun i ↦ (hS12 i).2.1) hbad2
  choose Text hText using fun r : Fin m ↦
    obs_quintuple_transversal_one hA hred hblue (hS_ext_A r)
  -- Disjointness of vertex pools `U_1 := image S₁`, `U_2 := image S₂`, `U_ext r := image (S_ext r)`:
  have hdisj_pools : ∀ {f g : Fin 5 → V},
      (∀ i, f i ∈ A i) → (∀ i, g i ∈ A i) → (∀ i, f i ≠ g i) →
      Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    intro f g hf hg hfg
    rw [Finset.disjoint_left]
    intro z hzf hzg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hzf
    obtain ⟨j, _, hEq⟩ := mem_image.mp hzg
    by_cases hij : i = j
    · subst hij; exact hfg i hEq.symm
    · exact Finset.disjoint_left.mp (hA.2.2.1 i j hij) (hf i) (hEq ▸ hg j)
  have hpool_12 := hdisj_pools (fun i ↦ (hS12 i).1) (fun i ↦ (hS12 i).2.1) (fun i ↦ (hS12 i).2.2)
  have hpool_1r : ∀ r : Fin m, Disjoint (Finset.univ.image S₁) (Finset.univ.image (S_ext r)) :=
    fun r ↦ hdisj_pools (fun i ↦ (hS12 i).1) (hS_ext_A r) (fun i ↦ (hS_ext_ne12 r i).1.symm)
  have hpool_2r : ∀ r : Fin m, Disjoint (Finset.univ.image S₂) (Finset.univ.image (S_ext r)) :=
    fun r ↦ hdisj_pools (fun i ↦ (hS12 i).2.1) (hS_ext_A r) (fun i ↦ (hS_ext_ne12 r i).2.symm)
  have hpool_rr : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ →
      Disjoint (Finset.univ.image (S_ext r₁)) (Finset.univ.image (S_ext r₂)) :=
    fun {r₁ r₂} hne ↦ hdisj_pools (hS_ext_A r₁) (hS_ext_A r₂) fun i h ↦
      hne ((eR i).injective (Subtype.ext h))
  have hinter_of_disj : ∀ {X₁ X₂ U₁ U₂ : Finset V},
      X₁ ⊆ insert u U₁ → X₂ ⊆ insert u U₂ → Disjoint U₁ U₂ → X₁ ∩ X₂ ⊆ {u} := by
    intro X₁ X₂ U₁ U₂ h1 h2 hd z hz
    rcases mem_inter.mp hz with ⟨z1, z2⟩
    rcases mem_insert.mp (h1 z1) with rfl | u1
    · exact mem_singleton_self _
    · rcases mem_insert.mp (h2 z2) with rfl | u2
      · exact mem_singleton_self _
      · exact False.elim (Finset.disjoint_left.mp hd u1 u2)
  -- Notice every `T` with `G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T` has `T.card = 3`, so `T ⊈ {u}`!
  have hnot_sub_u : ∀ {T : Finset V}, (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) → ¬ (T ⊆ {u}) := by
    intro T hcl hsub
    have hc3 : T.card = 3 := hcl.elim (fun h ↦ h.2) (fun h ↦ h.2)
    have hle1 : T.card ≤ ({u} : Finset V).card := Finset.card_le_card hsub
    rw [card_singleton] at hle1
    omega
  let P12 : Finset (Finset V) := {T1a, T1b} ∪ {T2a, T2b}
  have hdisj_1_2 : Disjoint ({T1a, T1b} : Finset (Finset V)) {T2a, T2b} := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    have hs1 : T ⊆ insert u (Finset.univ.image S₁) := by
      simp at hT1; rcases hT1 with rfl | rfl <;> assumption
    have hs2 : T ⊆ insert u (Finset.univ.image S₂) := by
      simp at hT2; rcases hT2 with rfl | rfl <;> assumption
    have hc : G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T := by
      simp at hT1; rcases hT1 with rfl | rfl <;> assumption
    have hsub_u : T ⊆ {u} := by
      have := hinter_of_disj hs1 hs2 hpool_12; simpa using this
    exact hnot_sub_u hc hsub_u
  have hP12_card : P12.card = 4 := by
    dsimp only [P12]
    rw [card_union_of_disjoint hdisj_1_2, card_pair h1_ne, card_pair h2_ne]
  let P_ext : Finset (Finset V) := Finset.univ.image Text
  have hText_inj : Function.Injective Text := by
    intro r₁ r₂ hEq
    by_contra hne
    have hsub_u : Text r₁ ⊆ {u} := by
      have := hinter_of_disj (hText r₁).2.2.1 (hEq ▸ (hText r₂).2.2.1) (hpool_rr hne)
      simpa using this
    exact hnot_sub_u (hText r₁).2.1 hsub_u
  have hPext_card : P_ext.card = m := by
    rw [card_image_of_injective _ hText_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj_12_ext : Disjoint P12 P_ext := by
    rw [Finset.disjoint_left]
    intro T h12 hE
    obtain ⟨r, _, rfl⟩ := mem_image.mp hE
    rcases mem_union.mp h12 with h1 | h2
    · have hs1 : Text r ⊆ insert u (Finset.univ.image S₁) := by
        simp at h1; rcases h1 with h | h <;> rwa [h]
      have hsub_u : Text r ⊆ {u} := by
        have := hinter_of_disj hs1 (hText r).2.2.1 (hpool_1r r); simpa using this
      exact hnot_sub_u (hText r).2.1 hsub_u
    · have hs2 : Text r ⊆ insert u (Finset.univ.image S₂) := by
        simp at h2; rcases h2 with h | h <;> rwa [h]
      have hsub_u : Text r ⊆ {u} := by
        have := hinter_of_disj hs2 (hText r).2.2.1 (hpool_2r r); simpa using this
      exact hnot_sub_u (hText r).2.1 hsub_u
  let P := P12 ∪ P_ext
  have hP_props : ∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      T ⊆ insert u (Finset.univ.biUnion A) ∧ ∀ i : Fin 5, (T ∩ A i).card ≤ 1 := by
    intro T hT
    have himg_sub : ∀ {f : Fin 5 → V}, (∀ i, f i ∈ A i) →
        insert u (Finset.univ.image f) ⊆ insert u (Finset.univ.biUnion A) := by
      intro f hf z hz
      rcases mem_insert.mp hz with rfl | hzf
      · exact mem_insert_self _ _
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hzf
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ i, hf i⟩)
    rcases mem_union.mp hT with h12 | hE
    · rcases mem_union.mp h12 with h1 | h2
      · simp only [mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact ⟨hu1a, hc1a, hs1a.trans (himg_sub fun i ↦ (hS12 i).1), hk1a⟩
        · exact ⟨hu1b, hc1b, hs1b.trans (himg_sub fun i ↦ (hS12 i).1), hk1b⟩
      · simp only [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl
        · exact ⟨hu2a, hc2a, hs2a.trans (himg_sub fun i ↦ (hS12 i).2.1), hk2a⟩
        · exact ⟨hu2b, hc2b, hs2b.trans (himg_sub fun i ↦ (hS12 i).2.1), hk2b⟩
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hE
      exact ⟨(hText r).1, (hText r).2.1, (hText r).2.2.1.trans (himg_sub (hS_ext_A r)),
        (hText r).2.2.2⟩
  have hP_int : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u} := by
    intro T₁ h₁ T₂ h₂ hne
    -- Tag each `T ∈ P` with which pool (`0` = S₁, `1` = S₂, `2 + r` = S_ext r) it lives in!
    rcases mem_union.mp h₁ with h1_12 | h1E <;> rcases mem_union.mp h₂ with h2_12 | h2E
    · rcases mem_union.mp h1_12 with h1a | h1b <;> rcases mem_union.mp h2_12 with h2a | h2b
      · simp only [mem_insert, mem_singleton] at h1a h2a
        rcases h1a with rfl | rfl <;> rcases h2a with rfl | rfl
        · exact False.elim (hne rfl)
        · exact h1_int
        · rw [inter_comm]; exact h1_int
        · exact False.elim (hne rfl)
      · have s1 : T₁ ⊆ insert u (Finset.univ.image S₁) := by
          simp at h1a; rcases h1a with rfl | rfl <;> assumption
        have s2 : T₂ ⊆ insert u (Finset.univ.image S₂) := by
          simp at h2b; rcases h2b with rfl | rfl <;> assumption
        exact hinter_of_disj s1 s2 hpool_12
      · have s1 : T₁ ⊆ insert u (Finset.univ.image S₂) := by
          simp at h1b; rcases h1b with rfl | rfl <;> assumption
        have s2 : T₂ ⊆ insert u (Finset.univ.image S₁) := by
          simp at h2a; rcases h2a with rfl | rfl <;> assumption
        exact hinter_of_disj s1 s2 hpool_12.symm
      · simp only [mem_insert, mem_singleton] at h1b h2b
        rcases h1b with rfl | rfl <;> rcases h2b with rfl | rfl
        · exact False.elim (hne rfl)
        · exact h2_int
        · rw [inter_comm]; exact h2_int
        · exact False.elim (hne rfl)
    · obtain ⟨r, _, rfl⟩ := mem_image.mp h2E
      rcases mem_union.mp h1_12 with h1a | h1b
      · have s1 : T₁ ⊆ insert u (Finset.univ.image S₁) := by
          simp at h1a; rcases h1a with rfl | rfl <;> assumption
        exact hinter_of_disj s1 (hText r).2.2.1 (hpool_1r r)
      · have s1 : T₁ ⊆ insert u (Finset.univ.image S₂) := by
          simp at h1b; rcases h1b with rfl | rfl <;> assumption
        exact hinter_of_disj s1 (hText r).2.2.1 (hpool_2r r)
    · obtain ⟨r, _, rfl⟩ := mem_image.mp h1E
      rcases mem_union.mp h2_12 with h2a | h2b
      · have s2 : T₂ ⊆ insert u (Finset.univ.image S₁) := by
          simp at h2a; rcases h2a with rfl | rfl <;> assumption
        exact hinter_of_disj (hText r).2.2.1 s2 (hpool_1r r).symm
      · have s2 : T₂ ⊆ insert u (Finset.univ.image S₂) := by
          simp at h2b; rcases h2b with rfl | rfl <;> assumption
        exact hinter_of_disj (hText r).2.2.1 s2 (hpool_2r r).symm
    · obtain ⟨r₁, _, rfl⟩ := mem_image.mp h1E
      obtain ⟨r₂, _, rfl⟩ := mem_image.mp h2E
      exact hinter_of_disj (hText r₁).2.2.1 (hText r₂).2.2.1
        (hpool_rr (fun h ↦ hne (congrArg Text h)))
  refine ⟨P, ?_, hP_props, hP_int, fun hm0 ↦ ⟨fun T hT ↦ ?_, fun a b hab ↦ ?_⟩⟩
  · dsimp only [P]
    rw [card_union_of_disjoint hdisj_12_ext, hP12_card, hPext_card]; omega
  · have hPext_empty : P_ext = ∅ := Finset.card_eq_zero.mp (hPext_card.trans hm0)
    have hT12 : T ∈ P12 := by
      dsimp only [P] at hT; rw [hPext_empty, union_empty] at hT; exact hT
    rcases mem_union.mp hT12 with h1 | h2
    · have hs : T ⊆ insert u (Finset.univ.image S₁) := by
        simp at h1; rcases h1 with rfl | rfl <;> assumption
      exact hs.trans (insert_subset_insert u subset_union_left)
    · have hs : T ⊆ insert u (Finset.univ.image S₂) := by
        simp at h2; rcases h2 with rfl | rfl <;> assumption
      exact hs.trans (insert_subset_insert u subset_union_right)
  · -- When `m = 0`, every `T ∈ P` has `T ∩ A b ⊆ {S₁ b, S₂ b}` (card `2`)!
    have hPext_empty : P_ext = ∅ := Finset.card_eq_zero.mp (hPext_card.trans hm0)
    refine (card_cross_used_le_of_target_subset (hA.2.2.1 a b hab) (hA.2.1 a) (hA.2.1 b)
      (W := {S₁ b, S₂ b})
      (by intro z hz; simp at hz; rcases hz with rfl | rfl; exact (hS12 b).1; exact (hS12 b).2.1)
      (fun T hT ↦ (hP_props T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
      (fun T hT ↦ (hP_props T hT).1)
      hP_int fun T hT z hz ↦ ?_).trans (le_of_eq (card_pair (hS12 b).2.2))
    rcases mem_inter.mp hz with ⟨hzT, hzB⟩
    have hT12 : T ∈ P12 := by
      dsimp only [P] at hT; rw [hPext_empty, union_empty] at hT; exact hT
    rcases mem_union.mp hT12 with h1 | h2
    · have hs : T ⊆ insert u (Finset.univ.image S₁) := by
        simp at h1; rcases h1 with rfl | rfl <;> assumption
      rcases mem_insert.mp (hs hzT) with rfl | hzi
      · exact False.elim (hA.2.1 b hzB)
      · obtain ⟨k, _, rfl⟩ := mem_image.mp hzi
        have hkb : k = b := by
          by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 k b hne) (hS12 k).1 hzB
        subst hkb; simp
    · have hs : T ⊆ insert u (Finset.univ.image S₂) := by
        simp at h2; rcases h2 with rfl | rfl <;> assumption
      rcases mem_insert.mp (hs hzT) with rfl | hzi
      · exact False.elim (hA.2.1 b hzB)
      · obtain ⟨k, _, rfl⟩ := mem_image.mp hzi
        have hkb : k = b := by
          by_contra hne; exact Finset.disjoint_left.mp (hA.2.2.1 k b hne) (hS12 k).2.1 hzB
        subst hkb; simp

/-- Helper combining the 1-bad-config triangle `T₀ = {u, v_R, v_B}` with an apex-star packing
`P_star` on `V₀ ⊆ A i₀` over capped pools `W_R ⊆ (A (i₀+1) ∪ A (i₀+4)).erase v_R` and
`W_B ⊆ (A (i₀+2) ∪ A (i₀+3)).erase v_B` into `1 + V₀.card` `{u}`-disjoint monochromatic triangles! -/
lemma combine_partner_and_star {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A)
    {i₀ j_R j_B : Fin 5}
    (hjR : j_R = i₀ + 1 ∨ j_R = i₀ + 4) (hjB : j_B = i₀ + 2 ∨ j_B = i₀ + 3)
    {v_R v_B : V} (hvR : v_R ∈ A j_R) (hvB : v_B ∈ A j_B)
    (hT0_clq : G.IsNClique 3 ({u, v_R, v_B} : Finset V) ∨ Gᶜ.IsNClique 3 ({u, v_R, v_B} : Finset V))
    (hR_u : ∀ x ∈ (A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R, G.Adj u x)
    (hB_u : ∀ x ∈ (A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B, ¬ G.Adj u x)
    {V₀ W_R W_B : Finset V}
    (hV0_sub : V₀ ⊆ A i₀)
    (hWR_sub : W_R ⊆ (A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R)
    (hWB_sub : W_B ⊆ (A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B)
    (hcapR : V₀.card ≤ W_R.card) (hcapB : V₀.card ≤ W_B.card) :
    ∃ P : Finset (Finset V),
      P.card = V₀.card + 1 ∧
      (∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
        (∀ i : Fin 5, (T ∩ A i).card ≤ 1) ∧
        (T = {u, v_R, v_B} ∨ (T ⊆ insert u (V₀ ∪ W_R ∪ W_B) ∧ (T ∩ V₀).card = 1))) ∧
      (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) := by
  classical
  have h14_disj_0 : Disjoint (A i₀) (A (i₀ + 1) ∪ A (i₀ + 4)) :=
    Finset.disjoint_union_right.mpr
      ⟨hsub.1.2.2.1 i₀ (i₀ + 1) (fin5_ne_add_one i₀),
       hsub.1.2.2.1 i₀ (i₀ + 4) (by clear * -; revert i₀; decide)⟩
  have h23_disj_0 : Disjoint (A i₀) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
    Finset.disjoint_union_right.mpr
      ⟨hsub.1.2.2.1 i₀ (i₀ + 2) (by clear * -; revert i₀; decide),
       hsub.1.2.2.1 i₀ (i₀ + 3) (by clear * -; revert i₀; decide)⟩
  have h14_disj_23 : Disjoint (A (i₀ + 1) ∪ A (i₀ + 4)) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
         hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩,
       Finset.disjoint_union_right.mpr
        ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
         hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩⟩
  have hu_not : u ∉ V₀ ∪ W_R ∪ W_B := by
    intro hu
    rcases mem_union.mp hu with h1 | hWB
    · rcases mem_union.mp h1 with hV | hWR
      · exact hsub.1.2.1 i₀ (hV0_sub hV)
      · rcases mem_union.mp (erase_subset _ _ (hWR_sub hWR)) with h | h <;> exact hsub.1.2.1 _ h
    · rcases mem_union.mp (erase_subset _ _ (hWB_sub hWB)) with h | h <;> exact hsub.1.2.1 _ h
  obtain ⟨P_star, hPs_card, hPs_prop, hPs_int⟩ := exists_apex_star_packing G u V₀ W_R W_B
    hu_not
    (h14_disj_0.mono hV0_sub (hWR_sub.trans (erase_subset _ _)))
    (h23_disj_0.mono hV0_sub (hWB_sub.trans (erase_subset _ _)))
    (h14_disj_23.mono (hWR_sub.trans (erase_subset _ _)) (hWB_sub.trans (erase_subset _ _)))
    (fun w hw ↦ hR_u w (hWR_sub hw))
    (fun w hw ↦ hB_u w (hWB_sub hw))
    (fun v hv w hw ↦ by
      rcases mem_union.mp (erase_subset _ _ (hWR_sub hw)) with h1 | h4
      · exact hsub.2.1 i₀ (i₀ + 1) (Or.inl (fin5_add_one_sub i₀)) v (hV0_sub hv) w h1
      · exact hsub.2.1 i₀ (i₀ + 4) (Or.inr (by clear * -; revert i₀; decide)) v (hV0_sub hv) w h4)
    (fun v hv w hw ↦ by
      rcases mem_union.mp (erase_subset _ _ (hWB_sub hw)) with h2 | h3
      · exact hsub.2.2 i₀ (i₀ + 2) (Or.inl (by clear * -; revert i₀; decide)) v (hV0_sub hv) w h2
      · exact hsub.2.2 i₀ (i₀ + 3) (Or.inr (by clear * -; revert i₀; decide)) v (hV0_sub hv) w h3)
    hcapR hcapB
  let T₀ : Finset V := {u, v_R, v_B}
  have hT0_disj_pool : Disjoint ({v_R, v_B} : Finset V) (V₀ ∪ W_R ∪ W_B) := by
    rw [Finset.disjoint_left]
    intro z hz hpool
    have hvR_U : v_R ∈ A (i₀ + 1) ∪ A (i₀ + 4) := by
      rcases hjR with rfl | rfl
      · exact mem_union_left _ hvR
      · exact mem_union_right _ hvR
    have hvB_U : v_B ∈ A (i₀ + 2) ∪ A (i₀ + 3) := by
      rcases hjB with rfl | rfl
      · exact mem_union_left _ hvB
      · exact mem_union_right _ hvB
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · rcases mem_union.mp hpool with h1 | hWB
      · rcases mem_union.mp h1 with hV | hWR
        · exact Finset.disjoint_left.mp h14_disj_0 (hV0_sub hV) hvR_U
        · exact (mem_erase.mp (hWR_sub hWR)).1 rfl
      · exact Finset.disjoint_left.mp h14_disj_23 hvR_U (erase_subset _ _ (hWB_sub hWB))
    · rcases mem_union.mp hpool with h1 | hWB
      · rcases mem_union.mp h1 with hV | hWR
        · exact Finset.disjoint_left.mp h23_disj_0 (hV0_sub hV) hvB_U
        · exact Finset.disjoint_right.mp h14_disj_23 hvB_U (erase_subset _ _ (hWR_sub hWR))
      · exact (mem_erase.mp (hWB_sub hWB)).1 rfl
  have hT0_inter_star : ∀ T ∈ P_star, T₀ ∩ T ⊆ {u} := by
    intro T hT z hz
    rcases mem_inter.mp hz with ⟨hz0, hzT⟩
    simp only [T₀, mem_insert, mem_singleton] at hz0 ⊢
    rcases hz0 with rfl | rfl | rfl
    · rfl
    · rcases mem_insert.mp ((hPs_prop T hT).2.2.1 hzT) with rfl | hp
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hT0_disj_pool (mem_insert_self _ _) hp)
    · rcases mem_insert.mp ((hPs_prop T hT).2.2.1 hzT) with rfl | hp
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hT0_disj_pool
          (mem_insert_of_mem (mem_singleton_self _)) hp)
  have hT0_notMem : T₀ ∉ P_star := by
    intro hmem
    have hsub_u : T₀ ⊆ {u} := by simpa using hT0_inter_star T₀ hmem
    have hc3 : T₀.card = 3 := hT0_clq.elim (fun h ↦ h.2) (fun h ↦ h.2)
    have hle1 : T₀.card ≤ ({u} : Finset V).card := Finset.card_le_card hsub_u
    rw [card_singleton] at hle1
    omega
  refine ⟨insert T₀ P_star, ?_, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩
  · rw [card_insert_of_notMem hT0_notMem, hPs_card]
  · rcases mem_insert.mp hT with rfl | hTs
    · refine ⟨by simp [T₀], hT0_clq, fun i ↦ ?_, Or.inl rfl⟩
      have hjR_ne_jB : j_R ≠ j_B := by
        clear * - hjR hjB; revert i₀ j_R j_B hjR hjB; decide
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rcases mem_inter.mp hx with ⟨hx0, hxi⟩
      rcases mem_inter.mp hy with ⟨hy0, hyi⟩
      simp only [T₀, mem_insert, mem_singleton] at hx0 hy0
      have hxi_case : (x = v_R ∧ j_R = i) ∨ (x = v_B ∧ j_B = i) := by
        rcases hx0 with rfl | rfl | rfl
        · exact False.elim (hsub.1.2.1 i hxi)
        · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_R i hne) hvR hxi⟩
        · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_B i hne) hvB hxi⟩
      have hyi_case : (y = v_R ∧ j_R = i) ∨ (y = v_B ∧ j_B = i) := by
        rcases hy0 with rfl | rfl | rfl
        · exact False.elim (hsub.1.2.1 i hyi)
        · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_R i hne) hvR hyi⟩
        · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_B i hne) hvB hyi⟩
      rcases hxi_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyi_case with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rfl
      · exact False.elim (hjR_ne_jB h.symm)
      · exact False.elim (hjR_ne_jB h)
      · rfl
    · obtain ⟨huT, hclT, hsubT, hTV, hTW⟩ := hPs_prop T hTs
      refine ⟨huT, hclT, fun i ↦ ?_, Or.inr ⟨hsubT, hTV⟩⟩
      by_cases hi : i = i₀
      · subst hi
        have hsub' : T ∩ A i ⊆ T ∩ V₀ := by
          intro z hz
          rcases mem_inter.mp hz with ⟨hzT, hzi⟩
          rcases mem_insert.mp (hsubT hzT) with rfl | hp
          · exact False.elim (hsub.1.2.1 i hzi)
          · rcases mem_union.mp hp with h1 | hWB
            · rcases mem_union.mp h1 with hV | hWR
              · exact mem_inter.mpr ⟨hzT, hV⟩
              · exact False.elim (Finset.disjoint_left.mp h14_disj_0 hzi
                  (erase_subset _ _ (hWR_sub hWR)))
            · exact False.elim (Finset.disjoint_left.mp h23_disj_0 hzi
                (erase_subset _ _ (hWB_sub hWB)))
        exact (Finset.card_le_card hsub').trans (le_of_eq hTV)
      · have hsub' : T ∩ A i ⊆ T ∩ (W_R ∪ W_B) := by
          intro z hz
          rcases mem_inter.mp hz with ⟨hzT, hzi⟩
          rcases mem_insert.mp (hsubT hzT) with rfl | hp
          · exact False.elim (hsub.1.2.1 i hzi)
          · rcases mem_union.mp hp with h1 | hWB
            · rcases mem_union.mp h1 with hV | hWR
              · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 i i₀ hi) hzi (hV0_sub hV))
              · exact mem_inter.mpr ⟨hzT, mem_union_left _ hWR⟩
            · exact mem_inter.mpr ⟨hzT, mem_union_right _ hWB⟩
        exact (Finset.card_le_card hsub').trans (le_of_eq hTW)
  · rcases mem_insert.mp h₁ with rfl | h1s <;> rcases mem_insert.mp h₂ with rfl | h2s
    · exact False.elim (hne rfl)
    · exact hT0_inter_star T₂ h2s
    · rw [inter_comm]; exact hT0_inter_star T₁ h1s
    · exact hPs_int T₁ h1s T₂ h2s hne

/-- **Lemma 5.5 (`lem:pentagon-balanced`, `arXiv:2008.05311` L976–L987 & L1112–L1145, `0` `sorry`s)**:
Extending a balanced pentagon blow-up (`t ≤ |A_i| ≤ t + 1` with `3 ≤ t ≤ 5`). -/
theorem lem_pentagon_balanced {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A) {t : ℕ} (ht3 : 3 ≤ t) (ht5 : t ≤ 5)
    (hbal : ∀ i : Fin 5, t ≤ (A i).card ∧ (A i).card ≤ t + 1) :
    (∃ i₀ : Fin 5, IsPentagonBlowup G (extendPart A i₀)) ∨
    (∃ i₀ : Fin 5, (A i₀).card = t ∧ IsOneFlipPentagonBlowup G (extendPart A i₀)) ∨
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
  classical
  have hge2 : ∀ i : Fin 5, 2 ≤ (A i).card := fun i ↦ le_trans (by omega) (hbal i).1
  rcases prop_exactly_one_bad_config hsub hge2 with
    ⟨i₀, hp⟩ | ⟨S₁, S₂, hS12, hb1, hb2⟩ |
    ⟨i₀, j_R, j_B, v_R, v_B, h1flip, hjR, hjB, hvR, hvB, hT0, hR_u, hB_u⟩
  · exact Or.inl ⟨i₀, hp⟩
  · right; right
    obtain ⟨P, hP_card, hP_prop, hP_int, _⟩ := pack_of_two_bad_and_extra_transversals
      hsub.1 hsub.2.1 hsub.2.2 hS12 hb1 hb2 (t - 2)
      (fun i ↦ by have := (hbal i).1; omega)
    have hcard_eq : P.card = t + 2 := by rw [hP_card]; omega
    have hlow := fpack_subPentagon_matching_lower hsub
      (fun i ↦ le_trans ht3 (hbal i).1)
      (fun i ↦ le_trans (hbal i).2 (by omega))
      (fun i j ↦ by have := (hbal i).2; have := (hbal j).1; omega)
      (fun T hT ↦ ⟨(hP_prop T hT).1, (hP_prop T hT).2.1, (hP_prop T hT).2.2.2⟩)
      hP_int
    rw [hcard_eq] at hlow; push_cast at hlow ⊢; linarith
  · by_cases hi₀_t : (A i₀).card = t
    · exact Or.inr (Or.inl ⟨i₀, hi₀_t, h1flip⟩)
    · right; right
      have hi₀_t1 : (A i₀).card = t + 1 := by have := hbal i₀; omega
      have hWR_card : t + 1 ≤ ((A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R).card := by
        have hvR_mem : v_R ∈ A (i₀ + 1) ∪ A (i₀ + 4) := by
          rcases hjR with rfl | rfl
          · exact mem_union_left _ hvR
          · exact mem_union_right _ hvR
        rw [card_erase_of_mem hvR_mem, card_union_of_disjoint
          (hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide))]
        have := (hbal (i₀ + 1)).1; have := (hbal (i₀ + 4)).1; omega
      have hWB_card : t + 1 ≤ ((A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B).card := by
        have hvB_mem : v_B ∈ A (i₀ + 2) ∪ A (i₀ + 3) := by
          rcases hjB with rfl | rfl
          · exact mem_union_left _ hvB
          · exact mem_union_right _ hvB
        rw [card_erase_of_mem hvB_mem, card_union_of_disjoint
          (hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide))]
        have := (hbal (i₀ + 2)).1; have := (hbal (i₀ + 3)).1; omega
      obtain ⟨P, hP_card, hP_prop, hP_int⟩ := combine_partner_and_star hsub hjR hjB hvR hvB
        hT0 hR_u hB_u (Subset.refl (A i₀)) (Subset.refl _) (Subset.refl _)
        (by rw [hi₀_t1]; exact hWR_card) (by rw [hi₀_t1]; exact hWB_card)
      have hlow := fpack_subPentagon_matching_lower hsub
        (fun i ↦ le_trans ht3 (hbal i).1)
        (fun i ↦ le_trans (hbal i).2 (by omega))
        (fun i j ↦ by have := (hbal i).2; have := (hbal j).1; omega)
        (fun T hT ↦ ⟨(hP_prop T hT).1, (hP_prop T hT).2.1, (hP_prop T hT).2.2.1⟩)
        hP_int
      rw [hP_card, hi₀_t1] at hlow; push_cast at hlow ⊢; linarith

/-- **Lemma 5.6 (`lem:pentagon-two-to-five`, `arXiv:2008.05311` L989–L998 & L1268–L1286, `0` `sorry`s)**:
Extending a pentagon blow-up with blob sizes in `{3, 4, 5}`, or in `{2, 3, 4}` with at most one
blob of size `2`. -/
theorem lem_pentagon_two_to_five {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A)
    (hsizes : (∀ i : Fin 5, 3 ≤ (A i).card ∧ (A i).card ≤ 5) ∨
      (∃ i₂ : Fin 5, (A i₂).card = 2 ∧ ∀ j : Fin 5, j ≠ i₂ → 3 ≤ (A j).card ∧ (A j).card ≤ 4)) :
    (∃ i₀ : Fin 5, (A i₀).card ≤ 3 ∧ IsPentagonBlowup G (extendPart A i₀)) ∨
    (∃ i₀ : Fin 5, (A i₀).card = 2 ∧ IsOneFlipPentagonBlowup G (extendPart A i₀)) ∨
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 12 ≤ fpack G := by
  classical
  have hge2 : ∀ i : Fin 5, 2 ≤ (A i).card := by
    intro i; rcases hsizes with h35 | ⟨i₂, hi₂, h34⟩
    · have := (h35 i).1; omega
    · by_cases h : i = i₂
      · subst h; omega
      · have := (h34 i h).1; omega
  have hat_most_one_two : ∀ i j : Fin 5, i ≠ j → 3 ≤ (A i).card ∨ 3 ≤ (A j).card := by
    intro i j hij; rcases hsizes with h35 | ⟨i₂, _, h34⟩
    · exact Or.inl (h35 i).1
    · by_cases hi : i = i₂
      · subst hi; exact Or.inr (h34 j hij.symm).1
      · exact Or.inl (h34 i hi).1
  -- Helper dispatching any `P` with `P.card = 4` and `∀ a ≠ b, |cross ∩ used| ≤ 2`:
  have hfinish : ∀ {P : Finset (Finset V)} (hPc : P.card = 4)
      (hPm : ∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧ ∀ i, (T ∩ A i).card ≤ 1)
      (hPi : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u})
      (hcap2 : ∀ a b : Fin 5, a ≠ b → (crossEdges (A a) (A b) ∩ P.biUnion triangleEdges).card ≤ 2),
      3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 12 ≤ fpack G := by
    intro P hPc hPm hPi hcap2
    have hlow := fpack_subPentagon_bounded2_lower hsub hPm hPi (by
      rcases hsizes with h35 | ⟨i₂, hi₂, h34⟩
      · exact Or.inl ⟨h35, fun a b ha3 hb5 ↦ hcap2 a b (fun h ↦ by subst h; omega)⟩
      · exact Or.inr ⟨i₂, hi₂, h34, hcap2⟩)
    rw [hPc] at hlow; push_cast at hlow ⊢; linarith
  rcases prop_exactly_one_bad_config hsub hge2 with
    ⟨i₀, hp⟩ | ⟨S₁, S₂, hS12, hb1, hb2⟩ |
    ⟨i₀, j_R, j_B, v_R, v_B, h1flip, hjR, hjB, hvR, hvB, hT0, hR_u, hB_u⟩
  · by_cases hle3 : (A i₀).card ≤ 3
    · exact Or.inl ⟨i₀, hle3, hp⟩
    · -- `4 ≤ (A i₀).card`: cap each `A j` (`j ≠ i₀`) to `2` vertices (`2 + 2 = 4`)!
      right; right
      obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := Finset.exists_subset_card_eq (show 4 ≤ (A i₀).card by omega)
      choose C hC_sub hC_card using fun j : Fin 5 ↦ Finset.exists_subset_card_eq (hge2 j)
      let W_R := C (i₀ + 1) ∪ C (i₀ + 4)
      let W_B := C (i₀ + 2) ∪ C (i₀ + 3)
      have h14_disj_0 : Disjoint (A i₀) (A (i₀ + 1) ∪ A (i₀ + 4)) :=
        Finset.disjoint_union_right.mpr
          ⟨hsub.1.2.2.1 _ _ (fin5_ne_add_one i₀),
           hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩
      have h23_disj_0 : Disjoint (A i₀) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
        Finset.disjoint_union_right.mpr
          ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
           hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩
      have h14_disj_23 : Disjoint (A (i₀ + 1) ∪ A (i₀ + 4)) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
             hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩,
           Finset.disjoint_union_right.mpr
            ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
             hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩⟩
      have hWR_sub : W_R ⊆ A (i₀ + 1) ∪ A (i₀ + 4) :=
        union_subset_union (hC_sub _) (hC_sub _)
      have hWB_sub : W_B ⊆ A (i₀ + 2) ∪ A (i₀ + 3) :=
        union_subset_union (hC_sub _) (hC_sub _)
      have hWR_card : W_R.card = 4 := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          (hC_sub _) (hC_sub _)), hC_card, hC_card]
      have hWB_card : W_B.card = 4 := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          (hC_sub _) (hC_sub _)), hC_card, hC_card]
      -- Extract red/blue from `hp : IsPentagonBlowup G (extendPart A i₀)`:
      have hu_red : ∀ w ∈ W_R, G.Adj u w := by
        intro w hw
        rcases mem_union.mp (hWR_sub hw) with h1 | h4
        · exact hp.2.1 u w (Or.inl (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h1]; exact fin5_add_one_sub i₀))
        · exact hp.2.1 u w (Or.inr (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h4]; clear * -; revert i₀; decide))
      have hu_blue : ∀ w ∈ W_B, ¬ G.Adj u w := by
        intro w hw
        rcases mem_union.mp (hWB_sub hw) with h2 | h3
        · exact hp.2.2 u w (Or.inl (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h2]; clear * -; revert i₀; decide))
        · exact hp.2.2 u w (Or.inr (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h3]; clear * -; revert i₀; decide))
      have hu_not : u ∉ V₀ ∪ W_R ∪ W_B := by
        intro hu
        rcases mem_union.mp hu with h1 | h2
        · rcases mem_union.mp h1 with hV | hR
          · exact hsub.1.2.1 i₀ (hV₀_sub hV)
          · rcases mem_union.mp (hWR_sub hR) with h | h <;> exact hsub.1.2.1 _ h
        · rcases mem_union.mp (hWB_sub h2) with h | h <;> exact hsub.1.2.1 _ h
      obtain ⟨P, hP_card, hP_prop, hP_int⟩ := exists_apex_star_packing G u V₀ W_R W_B
        hu_not
        (h14_disj_0.mono hV₀_sub hWR_sub)
        (h23_disj_0.mono hV₀_sub hWB_sub)
        (h14_disj_23.mono hWR_sub hWB_sub)
        hu_red hu_blue
        (fun v hv w hw ↦ by
          rcases mem_union.mp (hWR_sub hw) with h1 | h4
          · exact hsub.2.1 _ _ (Or.inl (fin5_add_one_sub i₀)) v (hV₀_sub hv) w h1
          · exact hsub.2.1 _ _ (Or.inr (by clear * -; revert i₀; decide)) v (hV₀_sub hv) w h4)
        (fun v hv w hw ↦ by
          rcases mem_union.mp (hWB_sub hw) with h2 | h3
          · exact hsub.2.2 _ _ (Or.inl (by clear * -; revert i₀; decide)) v (hV₀_sub hv) w h2
          · exact hsub.2.2 _ _ (Or.inr (by clear * -; revert i₀; decide)) v (hV₀_sub hv) w h3)
        (by rw [hV₀_card, hWR_card]) (by rw [hV₀_card, hWB_card])
      have hTA_sub : ∀ T ∈ P, ∀ j : Fin 5, j ≠ i₀ → T ∩ A j ⊆ C j := by
        intro T hT j hj z hz
        rcases mem_inter.mp hz with ⟨hzT, hzj⟩
        rcases mem_insert.mp ((hP_prop T hT).2.2.1 hzT) with rfl | hp
        · exact False.elim (hsub.1.2.1 j hzj)
        · rcases mem_union.mp hp with h1 | hB
          · rcases mem_union.mp h1 with hV | hR
            · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 j i₀ hj) hzj (hV₀_sub hV))
            · rcases mem_union.mp hR with c1 | c4
              · have hjeq : j = i₀ + 1 := by
                  by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj (hC_sub _ c1)
                subst hjeq; exact c1
              · have hjeq : j = i₀ + 4 := by
                  by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj (hC_sub _ c4)
                subst hjeq; exact c4
          · rcases mem_union.mp hB with c2 | c3
            · have hjeq : j = i₀ + 2 := by
                by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj (hC_sub _ c2)
              subst hjeq; exact c2
            · have hjeq : j = i₀ + 3 := by
                by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj (hC_sub _ c3)
              subst hjeq; exact c3
      refine hfinish (hP_card.trans hV₀_card)
        (fun T hT ↦ ⟨(hP_prop T hT).1, (hP_prop T hT).2.1, fun j ↦ by
          by_cases hj : j = i₀
          · subst hj
            have hs : T ∩ A j ⊆ T ∩ V₀ := by
              intro z hz; rcases mem_inter.mp hz with ⟨hzT, hzj⟩
              rcases mem_insert.mp ((hP_prop T hT).2.2.1 hzT) with rfl | hp
              · exact False.elim (hsub.1.2.1 j hzj)
              · simp only [mem_union] at hp
                rcases hp with (hV | hR) | hB
                · exact mem_inter.mpr ⟨hzT, hV⟩
                · exact False.elim (Finset.disjoint_left.mp h14_disj_0 hzj (hWR_sub hR))
                · exact False.elim (Finset.disjoint_left.mp h23_disj_0 hzj (hWB_sub hB))
            exact (Finset.card_le_card hs).trans (le_of_eq (hP_prop T hT).2.2.2.1)
          · have hs : T ∩ A j ⊆ T ∩ (W_R ∪ W_B) := by
              intro z hz; rcases mem_inter.mp hz with ⟨hzT, hzj⟩
              rcases mem_insert.mp ((hP_prop T hT).2.2.1 hzT) with rfl | hp
              · exact False.elim (hsub.1.2.1 j hzj)
              · simp only [mem_union] at hp
                rcases hp with (hV | hR) | hB
                · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 j i₀ hj) hzj (hV₀_sub hV))
                · exact mem_inter.mpr ⟨hzT, mem_union_left _ hR⟩
                · exact mem_inter.mpr ⟨hzT, mem_union_right _ hB⟩
            exact (Finset.card_le_card hs).trans (le_of_eq (hP_prop T hT).2.2.2.2)⟩)
        hP_int fun a b hab ↦ ?_
      by_cases hb : b ≠ i₀
      · exact (card_cross_used_le_of_target_subset (hsub.1.2.2.1 a b hab)
          (hsub.1.2.1 a) (hsub.1.2.1 b) (hC_sub b)
          (fun T hT ↦ (hP_prop T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
          (fun T hT ↦ (hP_prop T hT).1) hP_int (fun T hT ↦ hTA_sub T hT b hb)).trans
          (le_of_eq (hC_card b))
      · simp only [not_not] at hb; subst hb
        rw [crossEdges_comm]
        exact (card_cross_used_le_of_target_subset (hsub.1.2.2.1 b a hab.symm)
          (hsub.1.2.1 b) (hsub.1.2.1 a) (hC_sub a)
          (fun T hT ↦ (hP_prop T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
          (fun T hT ↦ (hP_prop T hT).1) hP_int (fun T hT ↦ hTA_sub T hT a hab)).trans
          (le_of_eq (hC_card a))
  · -- Two disjoint bad transversals:
    right; right
    obtain ⟨P, hPc, hPp, hPi, hcap2⟩ := pack_of_two_bad_and_extra_transversals
      hsub.1 hsub.2.1 hsub.2.2 hS12 hb1 hb2 0 hge2
    exact hfinish hPc (fun T hT ↦ ⟨(hPp T hT).1, (hPp T hT).2.1, (hPp T hT).2.2.2⟩) hPi
      (hcap2 rfl).2
  · -- One bad config (`L1281–L1282`):
    by_cases hi₀_2 : (A i₀).card = 2
    · exact Or.inr (Or.inl ⟨i₀, hi₀_2, h1flip⟩)
    · right; right
      have hi₀_3 : 3 ≤ (A i₀).card := by have := hge2 i₀; omega
      obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := Finset.exists_subset_card_eq hi₀_3
      -- Cap `(A (i₀+1)).erase v_R`, `(A (i₀+4)).erase v_R`, `(A (i₀+2)).erase v_B`, `(A (i₀+3)).erase v_B` to `2`!
      obtain ⟨C1, hC1_sub, hC1_card⟩ := exists_capped_subset ((A (i₀ + 1)).erase v_R) 2
      obtain ⟨C4, hC4_sub, hC4_card⟩ := exists_capped_subset ((A (i₀ + 4)).erase v_R) 2
      obtain ⟨C2, hC2_sub, hC2_card⟩ := exists_capped_subset ((A (i₀ + 2)).erase v_B) 2
      obtain ⟨C3, hC3_sub, hC3_card⟩ := exists_capped_subset ((A (i₀ + 3)).erase v_B) 2
      have hWR_sub : C1 ∪ C4 ⊆ (A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R := by
        intro z hz
        rcases mem_union.mp hz with h1 | h4
        · rcases mem_erase.mp (hC1_sub h1) with ⟨hne, hz1⟩
          exact mem_erase.mpr ⟨hne, mem_union_left _ hz1⟩
        · rcases mem_erase.mp (hC4_sub h4) with ⟨hne, hz4⟩
          exact mem_erase.mpr ⟨hne, mem_union_right _ hz4⟩
      have hWB_sub : C2 ∪ C3 ⊆ (A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B := by
        intro z hz
        rcases mem_union.mp hz with h2 | h3
        · rcases mem_erase.mp (hC2_sub h2) with ⟨hne, hz2⟩
          exact mem_erase.mpr ⟨hne, mem_union_left _ hz2⟩
        · rcases mem_erase.mp (hC3_sub h3) with ⟨hne, hz3⟩
          exact mem_erase.mpr ⟨hne, mem_union_right _ hz3⟩
      have hWR_ge3 : 3 ≤ (C1 ∪ C4).card := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          (hC1_sub.trans (erase_subset _ _)) (hC4_sub.trans (erase_subset _ _))),
          hC1_card, hC4_card]
        have h3_14 := hat_most_one_two (i₀ + 1) (i₀ + 4) (by clear * -; revert i₀; decide)
        rcases hjR with hR1 | hR4
        · have hvR1 : v_R ∈ A (i₀ + 1) := hR1 ▸ hvR
          have hvR4 : v_R ∉ A (i₀ + 4) :=
            Finset.disjoint_left.mp (hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)) hvR1
          rw [card_erase_of_mem hvR1, erase_eq_of_notMem hvR4]
          have := hge2 (i₀ + 1); have := hge2 (i₀ + 4); omega
        · have hvR4 : v_R ∈ A (i₀ + 4) := hR4 ▸ hvR
          have hvR1 : v_R ∉ A (i₀ + 1) :=
            Finset.disjoint_right.mp (hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)) hvR4
          rw [erase_eq_of_notMem hvR1, card_erase_of_mem hvR4]
          have := hge2 (i₀ + 1); have := hge2 (i₀ + 4); omega
      have hWB_ge3 : 3 ≤ (C2 ∪ C3).card := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          (hC2_sub.trans (erase_subset _ _)) (hC3_sub.trans (erase_subset _ _))),
          hC2_card, hC3_card]
        have h3_23 := hat_most_one_two (i₀ + 2) (i₀ + 3) (by clear * -; revert i₀; decide)
        rcases hjB with hB2 | hB3
        · have hvB2 : v_B ∈ A (i₀ + 2) := hB2 ▸ hvB
          have hvB3 : v_B ∉ A (i₀ + 3) :=
            Finset.disjoint_left.mp (hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)) hvB2
          rw [card_erase_of_mem hvB2, erase_eq_of_notMem hvB3]
          have := hge2 (i₀ + 2); have := hge2 (i₀ + 3); omega
        · have hvB3 : v_B ∈ A (i₀ + 3) := hB3 ▸ hvB
          have hvB2 : v_B ∉ A (i₀ + 2) :=
            Finset.disjoint_right.mp (hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)) hvB3
          rw [erase_eq_of_notMem hvB2, card_erase_of_mem hvB3]
          have := hge2 (i₀ + 2); have := hge2 (i₀ + 3); omega
      obtain ⟨P, hPc, hPp, hPi⟩ := combine_partner_and_star hsub hjR hjB hvR hvB
        hT0 hR_u hB_u hV₀_sub hWR_sub hWB_sub
        (by rw [hV₀_card]; exact hWR_ge3) (by rw [hV₀_card]; exact hWB_ge3)
      refine hfinish (by rw [hPc, hV₀_card])
        (fun T hT ↦ ⟨(hPp T hT).1, (hPp T hT).2.1, (hPp T hT).2.2.1⟩) hPi fun a b hab ↦ ?_
      -- If neither `a` nor `b` is `i₀`, ONLY `T₀ = {u, v_R, v_B}` can contribute an edge (`≤ 1 ≤ 2`)!
      -- If `a = i₀` (or `b = i₀`), `T₀` contributes `0` edges (since `v_R, v_B ∉ A i₀`), and
      -- `P \ {T₀}` hits `A j` (`j ≠ i₀`) inside `C_j` of card `≤ 2`!
      let T₀ : Finset V := {u, v_R, v_B}
      let C_of (j : Fin 5) : Finset V :=
        if j = i₀ + 1 then C1 else if j = i₀ + 4 then C4
        else if j = i₀ + 2 then C2 else C3
      have hCof_info : ∀ j : Fin 5, j ≠ i₀ →
          C_of j ⊆ A j ∧ (C_of j).card ≤ 2 ∧
          ∀ T ∈ P.erase T₀, T ∩ A j ⊆ C_of j := by
        intro j hj
        have h4 : j = i₀ + 1 ∨ j = i₀ + 4 ∨ j = i₀ + 2 ∨ j = i₀ + 3 := by
          rcases fin5_offset_cases i₀ j with rfl | h1 | h2 | h3 | h4
          · exact False.elim (hj rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inl h4)
        have hstar_in : ∀ {T : Finset V}, T ⊆ insert u (V₀ ∪ (C1 ∪ C4) ∪ (C2 ∪ C3)) →
            ∀ z ∈ T ∩ A j, z ∈ C_of j := by
          intro T hTs z hz
          rcases mem_inter.mp hz with ⟨hzT, hzj⟩
          rcases mem_insert.mp (hTs hzT) with rfl | hp
          · exact False.elim (hsub.1.2.1 j hzj)
          · simp only [mem_union] at hp
            rcases hp with (hV | (c1 | c4)) | (c2 | c3)
            · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 j i₀ hj) hzj (hV₀_sub hV))
            · have heq : j = i₀ + 1 := by
                by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj
                  (erase_subset _ _ (hC1_sub c1))
              subst heq; simp [C_of, c1]
            · have heq : j = i₀ + 4 := by
                by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj
                  (erase_subset _ _ (hC4_sub c4))
              subst heq
              have hne1 : i₀ + 4 ≠ i₀ + 1 := by clear * -; revert i₀; decide
              simp [C_of, hne1, c4]
            · have heq : j = i₀ + 2 := by
                by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj
                  (erase_subset _ _ (hC2_sub c2))
              subst heq
              have hne1 : i₀ + 2 ≠ i₀ + 1 := by clear * -; revert i₀; decide
              have hne4 : i₀ + 2 ≠ i₀ + 4 := by clear * -; revert i₀; decide
              simp [C_of, hne1, hne4, c2]
            · have heq : j = i₀ + 3 := by
                by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 j _ hne) hzj
                  (erase_subset _ _ (hC3_sub c3))
              subst heq
              have hne1 : i₀ + 3 ≠ i₀ + 1 := by clear * -; revert i₀; decide
              have hne4 : i₀ + 3 ≠ i₀ + 4 := by clear * -; revert i₀; decide
              have hne2 : i₀ + 3 ≠ i₀ + 2 := by clear * -; revert i₀; decide
              simp [C_of, hne1, hne4, hne2, c3]
        refine ⟨?_, ?_, fun T hTe z hz ↦ hstar_in
          ((((hPp T (mem_erase.mp hTe).2).2.2.2).resolve_left (mem_erase.mp hTe).1).1) z hz⟩
        · rcases h4 with rfl | rfl | rfl | rfl
          · simp [C_of]; exact hC1_sub.trans (erase_subset _ _)
          · have h1 : i₀ + 4 ≠ i₀ + 1 := by clear * -; revert i₀; decide
            simp [C_of, h1]; exact hC4_sub.trans (erase_subset _ _)
          · have h1 : i₀ + 2 ≠ i₀ + 1 := by clear * -; revert i₀; decide
            have h2 : i₀ + 2 ≠ i₀ + 4 := by clear * -; revert i₀; decide
            simp [C_of, h1, h2]; exact hC2_sub.trans (erase_subset _ _)
          · have h1 : i₀ + 3 ≠ i₀ + 1 := by clear * -; revert i₀; decide
            have h2 : i₀ + 3 ≠ i₀ + 4 := by clear * -; revert i₀; decide
            have h3 : i₀ + 3 ≠ i₀ + 2 := by clear * -; revert i₀; decide
            simp [C_of, h1, h2, h3]; exact hC3_sub.trans (erase_subset _ _)
        · rcases h4 with rfl | rfl | rfl | rfl
          · simp [C_of, hC1_card]
          · have h1 : i₀ + 4 ≠ i₀ + 1 := by clear * -; revert i₀; decide
            simp [C_of, h1, hC4_card]
          · have h1 : i₀ + 2 ≠ i₀ + 1 := by clear * -; revert i₀; decide
            have h2 : i₀ + 2 ≠ i₀ + 4 := by clear * -; revert i₀; decide
            simp [C_of, h1, h2, hC2_card]
          · have h1 : i₀ + 3 ≠ i₀ + 1 := by clear * -; revert i₀; decide
            have h2 : i₀ + 3 ≠ i₀ + 4 := by clear * -; revert i₀; decide
            have h3 : i₀ + 3 ≠ i₀ + 2 := by clear * -; revert i₀; decide
            simp [C_of, h1, h2, h3, hC3_card]
      have hT0_no_i0 : ∀ j : Fin 5, j ≠ i₀ →
          Disjoint (crossEdges (A i₀) (A j)) (triangleEdges T₀) := by
        intro j hj; rw [Finset.disjoint_left]
        intro e hec he0
        have hjR_ne : j_R ≠ i₀ := by clear * - hjR; revert i₀ j_R hjR; decide
        have hjB_ne : j_B ≠ i₀ := by clear * - hjB; revert i₀ j_B hjB; decide
        induction e using Sym2.ind with
        | _ x y =>
          rcases mem_triangleEdges_iff.mp he0 with ⟨_, hx0, hy0⟩
          rcases (mem_crossEdges_iff (hsub.1.2.2.1 i₀ j hj.symm)).mp hec with ⟨hxi0, _⟩ | ⟨_, hyi0⟩
          · simp only [T₀, mem_insert, mem_singleton] at hx0
            rcases hx0 with rfl | rfl | rfl
            · exact hsub.1.2.1 i₀ hxi0
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_R i₀ hjR_ne) hvR hxi0
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_B i₀ hjB_ne) hvB hxi0
          · simp only [T₀, mem_insert, mem_singleton] at hy0
            rcases hy0 with rfl | rfl | rfl
            · exact hsub.1.2.1 i₀ hyi0
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_R i₀ hjR_ne) hvR hyi0
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_B i₀ hjB_ne) hvB hyi0
      by_cases ha0 : a = i₀
      · subst ha0
        have hEq_er : crossEdges (A a) (A b) ∩ P.biUnion triangleEdges =
            crossEdges (A a) (A b) ∩ (P.erase T₀).biUnion triangleEdges := by
          ext e; simp only [mem_inter, mem_biUnion, mem_erase, and_congr_right_iff]
          intro hec
          refine ⟨fun ⟨T, hTP, heT⟩ ↦ ⟨T, ⟨fun hEq ↦
            Finset.disjoint_left.mp (hT0_no_i0 b hab.symm) hec (hEq ▸ heT), hTP⟩, heT⟩,
            fun ⟨T, ⟨_, hTP⟩, heT⟩ ↦ ⟨T, hTP, heT⟩⟩
        rw [hEq_er]
        obtain ⟨hCs, hCc, hCT⟩ := hCof_info b hab.symm
        exact (card_cross_used_le_of_target_subset (hsub.1.2.2.1 a b hab)
          (hsub.1.2.1 a) (hsub.1.2.1 b) hCs
          (fun T hT ↦ (hPp T (mem_erase.mp hT).2).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
          (fun T hT ↦ (hPp T (mem_erase.mp hT).2).1)
          (fun T₁ h₁ T₂ h₂ hne ↦ hPi T₁ (mem_erase.mp h₁).2 T₂ (mem_erase.mp h₂).2 hne)
          hCT).trans hCc
      · by_cases hb0 : b = i₀
        · subst hb0
          rw [crossEdges_comm]
          have hEq_er : crossEdges (A b) (A a) ∩ P.biUnion triangleEdges =
              crossEdges (A b) (A a) ∩ (P.erase T₀).biUnion triangleEdges := by
            ext e; simp only [mem_inter, mem_biUnion, mem_erase, and_congr_right_iff]
            intro hec
            refine ⟨fun ⟨T, hTP, heT⟩ ↦ ⟨T, ⟨fun hEq ↦
              Finset.disjoint_left.mp (hT0_no_i0 a ha0) hec (hEq ▸ heT), hTP⟩, heT⟩,
              fun ⟨T, ⟨_, hTP⟩, heT⟩ ↦ ⟨T, hTP, heT⟩⟩
          rw [hEq_er]
          obtain ⟨hCs, hCc, hCT⟩ := hCof_info a ha0
          exact (card_cross_used_le_of_target_subset (hsub.1.2.2.1 b a hab.symm)
            (hsub.1.2.1 b) (hsub.1.2.1 a) hCs
            (fun T hT ↦ (hPp T (mem_erase.mp hT).2).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
            (fun T hT ↦ (hPp T (mem_erase.mp hT).2).1)
            (fun T₁ h₁ T₂ h₂ hne ↦ hPi T₁ (mem_erase.mp h₁).2 T₂ (mem_erase.mp h₂).2 hne)
            hCT).trans hCc
        · -- Neither `a` nor `b` is `i₀`: EVERY `T ∈ P.erase T₀` has an endpoint in `V₀ ⊆ A i₀`,
          -- plus `u`, so its non-`u` edge touches `A i₀`, disjoint from `crossEdges (A a) (A b)`!
          have hsub_T0 : crossEdges (A a) (A b) ∩ P.biUnion triangleEdges ⊆ {s(v_R, v_B)} := by
            intro e he
            rcases mem_inter.mp he with ⟨hec, hebi⟩
            obtain ⟨T, hTP, heT⟩ := mem_biUnion.mp hebi
            rcases (hPp T hTP).2.2.2 with rfl | ⟨_, hTV⟩
            · induction e using Sym2.ind with
              | _ x y =>
                rcases mem_triangleEdges_iff.mp heT with ⟨hxy, hx0, hy0⟩
                have hxu : x ≠ u := fun h ↦ by
                  subst h
                  rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hec with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                    exact hsub.1.2.1 _ h1
                have hyu : y ≠ u := fun h ↦ by
                  subst h
                  rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hec with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
                    exact hsub.1.2.1 _ h2
                simp only [mem_insert, mem_singleton, hxu, hyu, false_or] at hx0 hy0
                rw [mem_singleton, Sym2.eq_iff]
                rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
                · exact False.elim (hxy rfl)
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact False.elim (hxy rfl)
            · exfalso
              obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ V₀).card)
              rcases mem_inter.mp hv₀ with ⟨hv₀T, hv₀V⟩
              have hv₀A : v₀ ∈ A i₀ := hV₀_sub hv₀V
              have hnot_uv0 : ∀ {z : V}, z ∈ A a ∪ A b → z ∉ ({u, v₀} : Finset V) := by
                intro z hz huv
                simp only [mem_insert, mem_singleton] at huv
                rcases mem_union.mp hz with hza | hzb <;> rcases huv with rfl | rfl
                · exact hsub.1.2.1 a hza
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 a i₀ ha0) hza hv₀A
                · exact hsub.1.2.1 b hzb
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 b i₀ hb0) hzb hv₀A
              induction e using Sym2.ind with
              | _ x y =>
                rcases mem_triangleEdges_iff.mp heT with ⟨hxy, hxT, hyT⟩
                have hxy_ab : x ∈ A a ∪ A b ∧ y ∈ A a ∪ A b := by
                  rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact ⟨mem_union_left _ h1, mem_union_right _ h2⟩
                  · exact ⟨mem_union_right _ h1, mem_union_left _ h2⟩
                have hu_ne_v0 : u ≠ v₀ := fun h ↦ hsub.1.2.1 i₀ (h ▸ hv₀A)
                have h4sub : ({u, v₀, x, y} : Finset V) ⊆ T := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl | rfl
                  · exact (hPp T hTP).1
                  · exact hv₀T
                  · exact hxT
                  · exact hyT
                have hx_not3 : x ∉ ({y, u, v₀} : Finset V) := by
                  intro hx3
                  rcases mem_insert.mp hx3 with rfl | hx2
                  · exact hxy rfl
                  · exact hnot_uv0 hxy_ab.1 hx2
                have hy_not2 : y ∉ ({u, v₀} : Finset V) := hnot_uv0 hxy_ab.2
                have h4_eq : ({u, v₀, x, y} : Finset V) = insert x (insert y {u, v₀}) := by
                  ext z; simp [or_left_comm, or_comm]
                have hcard4 : ({u, v₀, x, y} : Finset V).card = 4 := by
                  rw [h4_eq, card_insert_of_notMem hx_not3, card_insert_of_notMem hy_not2,
                    card_pair hu_ne_v0]
                have hcardT : T.card = 3 := (hPp T hTP).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2)
                have hle := Finset.card_le_card h4sub
                omega
          exact (Finset.card_le_card hsub_T0).trans (by simp)

/-- **Lemma 5.7 (`lem:pentagon-three-four-four-four-five`, `arXiv:2008.05311` L1000–L1008 &
L1290–L1310, `0` `sorry`s)**:
Extending a pentagon blow-up whose 5 blobs have sizes `3, 4, 4, 4, 5` in some order. -/
theorem lem_pentagon_three_four_four_four_five {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hsub : IsSubPentagon G u A)
    {i₃ i₅ : Fin 5} (h35_ne : i₃ ≠ i₅)
    (hi₃ : (A i₃).card = 3) (hi₅ : (A i₅).card = 5)
    (h4 : ∀ j : Fin 5, j ≠ i₃ → j ≠ i₅ → (A j).card = 4) :
    (∃ i₀ : Fin 5, (A i₀).card ≤ 4 ∧ IsPentagonBlowup G (extendPart A i₀)) ∨
    (∃ i₀ : Fin 5, (A i₀).card = 3 ∧ IsOneFlipPentagonBlowup G (extendPart A i₀)) ∨
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 15 ≤ fpack G := by
  classical
  have hbounds : ∀ i : Fin 5, 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    intro i
    by_cases h1 : i = i₃
    · subst h1; omega
    · by_cases h2 : i = i₅
      · subst h2; omega
      · have := h4 i h1 h2; omega
  have hge2 : ∀ i : Fin 5, 2 ≤ (A i).card := fun i ↦ le_trans (by omega) (hbounds i).1
  have heq_i3 : ∀ a : Fin 5, (A a).card = 3 → a = i₃ := by
    intro a ha; by_contra hne
    by_cases h5 : a = i₅
    · subst h5; omega
    · have := h4 a hne h5; omega
  have heq_i5 : ∀ b : Fin 5, (A b).card = 5 → b = i₅ := by
    intro b hb; by_contra hne
    by_cases h3 : b = i₃
    · subst h3; omega
    · have := h4 b h3 hne; omega
  have hfinish : ∀ {P : Finset (Finset V)} (hPc : P.card = 5)
      (hPm : ∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧ ∀ i, (T ∩ A i).card ≤ 1)
      (hPi : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u})
      (hcap35 : (crossEdges (A i₃) (A i₅) ∩ P.biUnion triangleEdges).card ≤ 2),
      3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 15 ≤ fpack G := by
    intro P hPc hPm hPi hcap35
    have hlow := fpack_subPentagon_bounded2_lower hsub hPm hPi (Or.inl ⟨hbounds,
      fun a b ha hb ↦ by rw [heq_i3 a ha, heq_i5 b hb]; exact hcap35⟩)
    rw [hPc] at hlow; push_cast at hlow ⊢; linarith
  rcases prop_exactly_one_bad_config hsub hge2 with
    ⟨i₀, hp⟩ | ⟨S₁, S₂, hS12, hb1, hb2⟩ |
    ⟨i₀, j_R, j_B, v_R, v_B, h1flip, hjR, hjB, hvR, hvB, hT0, hR_u, hB_u⟩
  · -- Zero bad configs (`L1308–L1310`):
    by_cases hle4 : (A i₀).card ≤ 4
    · exact Or.inl ⟨i₀, hle4, hp⟩
    · right; right
      have hi₀_5 : (A i₀).card = 5 := by have := (hbounds i₀).2; omega
      have hi₀_eq : i₀ = i₅ := heq_i5 i₀ hi₀_5
      obtain ⟨C3, hC3_sub, hC3_card⟩ := Finset.exists_subset_card_eq (show 2 ≤ (A i₃).card by omega)
      let Cj (j : Fin 5) : Finset V := if j = i₃ then C3 else A j
      have hCj_sub : ∀ j : Fin 5, Cj j ⊆ A j := fun j ↦ by
        dsimp only [Cj]; split_ifs with h
        · subst h; exact hC3_sub
        · exact Subset.refl _
      have hCj_card : ∀ j : Fin 5, j ≠ i₀ → (j = i₃ ∧ (Cj j).card = 2) ∨ (j ≠ i₃ ∧ (Cj j).card = 4) := by
        intro j hj
        by_cases h : j = i₃
        · left; refine ⟨h, ?_⟩; subst h; simp [Cj, hC3_card]
        · right; refine ⟨h, ?_⟩; simp [Cj, h, h4 j h (hi₀_eq ▸ hj)]
      let W_R := Cj (i₀ + 1) ∪ Cj (i₀ + 4)
      let W_B := Cj (i₀ + 2) ∪ Cj (i₀ + 3)
      have hWR_sub : W_R ⊆ A (i₀ + 1) ∪ A (i₀ + 4) :=
        union_subset_union (hCj_sub _) (hCj_sub _)
      have hWB_sub : W_B ⊆ A (i₀ + 2) ∪ A (i₀ + 3) :=
        union_subset_union (hCj_sub _) (hCj_sub _)
      have hWR_ge5 : 5 ≤ W_R.card := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          (hCj_sub _) (hCj_sub _))]
        have hne14 : i₀ + 1 ≠ i₀ + 4 := by clear * -; revert i₀; decide
        rcases hCj_card (i₀ + 1) (fin5_ne_add_one i₀).symm with ⟨e1, c1⟩ | ⟨_, c1⟩ <;>
        rcases hCj_card (i₀ + 4) (by clear * -; revert i₀; decide) with ⟨e4, c4⟩ | ⟨_, c4⟩
        · exact False.elim (hne14 (e1.trans e4.symm))
        · omega
        · omega
        · omega
      have hWB_ge5 : 5 ≤ W_B.card := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          (hCj_sub _) (hCj_sub _))]
        have hne23 : i₀ + 2 ≠ i₀ + 3 := by clear * -; revert i₀; decide
        rcases hCj_card (i₀ + 2) (by clear * -; revert i₀; decide) with ⟨e2, c2⟩ | ⟨_, c2⟩ <;>
        rcases hCj_card (i₀ + 3) (by clear * -; revert i₀; decide) with ⟨e3, c3⟩ | ⟨_, c3⟩
        · exact False.elim (hne23 (e2.trans e3.symm))
        · omega
        · omega
        · omega
      have h14_disj_0 : Disjoint (A i₀) (A (i₀ + 1) ∪ A (i₀ + 4)) :=
        Finset.disjoint_union_right.mpr
          ⟨hsub.1.2.2.1 _ _ (fin5_ne_add_one i₀),
           hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩
      have h23_disj_0 : Disjoint (A i₀) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
        Finset.disjoint_union_right.mpr
          ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
           hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩
      have h14_disj_23 : Disjoint (A (i₀ + 1) ∪ A (i₀ + 4)) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
             hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩,
           Finset.disjoint_union_right.mpr
            ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
             hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩⟩
      have hu_red : ∀ w ∈ W_R, G.Adj u w := by
        intro w hw
        rcases mem_union.mp (hWR_sub hw) with h1 | h4'
        · exact hp.2.1 u w (Or.inl (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h1]; exact fin5_add_one_sub i₀))
        · exact hp.2.1 u w (Or.inr (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h4']; clear * -; revert i₀; decide))
      have hu_blue : ∀ w ∈ W_B, ¬ G.Adj u w := by
        intro w hw
        rcases mem_union.mp (hWB_sub hw) with h2 | h3
        · exact hp.2.2 u w (Or.inl (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h2]; clear * -; revert i₀; decide))
        · exact hp.2.2 u w (Or.inr (by
            rw [extendPart_apex hsub.1 i₀, extendPart_of_mem hsub.1 i₀ h3]; clear * -; revert i₀; decide))
      have hu_not : u ∉ A i₀ ∪ W_R ∪ W_B := by
        intro hu
        simp only [mem_union] at hu
        rcases hu with (hV | hR) | hB
        · exact hsub.1.2.1 i₀ hV
        · rcases mem_union.mp (hWR_sub hR) with h | h <;> exact hsub.1.2.1 _ h
        · rcases mem_union.mp (hWB_sub hB) with h | h <;> exact hsub.1.2.1 _ h
      obtain ⟨P, hP_card, hP_prop, hP_int⟩ := exists_apex_star_packing G u (A i₀) W_R W_B
        hu_not (h14_disj_0.mono (Subset.refl _) hWR_sub) (h23_disj_0.mono (Subset.refl _) hWB_sub)
        (h14_disj_23.mono hWR_sub hWB_sub) hu_red hu_blue
        (fun v hv w hw ↦ by
          rcases mem_union.mp (hWR_sub hw) with h1 | h4'
          · exact hsub.2.1 _ _ (Or.inl (fin5_add_one_sub i₀)) v hv w h1
          · exact hsub.2.1 _ _ (Or.inr (by clear * -; revert i₀; decide)) v hv w h4')
        (fun v hv w hw ↦ by
          rcases mem_union.mp (hWB_sub hw) with h2 | h3
          · exact hsub.2.2 _ _ (Or.inl (by clear * -; revert i₀; decide)) v hv w h2
          · exact hsub.2.2 _ _ (Or.inr (by clear * -; revert i₀; decide)) v hv w h3)
        (by rw [hi₀_5]; exact hWR_ge5)
        (by rw [hi₀_5]; exact hWB_ge5)
      refine hfinish (hP_card.trans hi₀_5)
        (fun T hT ↦ ⟨(hP_prop T hT).1, (hP_prop T hT).2.1, fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; exact le_of_eq (hP_prop T hT).2.2.2.1
          · have hs : T ∩ A j ⊆ T ∩ (W_R ∪ W_B) := by
              intro z hz; rcases mem_inter.mp hz with ⟨hzT, hzj⟩
              rcases mem_insert.mp ((hP_prop T hT).2.2.1 hzT) with rfl | hp'
              · exact False.elim (hsub.1.2.1 j hzj)
              · simp only [mem_union] at hp'
                rcases hp' with (hV | hR) | hB
                · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 j i₀ hj) hzj hV)
                · exact mem_inter.mpr ⟨hzT, mem_union_left _ hR⟩
                · exact mem_inter.mpr ⟨hzT, mem_union_right _ hB⟩
            exact (Finset.card_le_card hs).trans (le_of_eq (hP_prop T hT).2.2.2.2)⟩)
        hP_int ?_
      rw [crossEdges_comm]
      refine (card_cross_used_le_of_target_subset (hsub.1.2.2.1 i₅ i₃ h35_ne.symm)
        (hsub.1.2.1 i₅) (hsub.1.2.1 i₃) hC3_sub
        (fun T hT ↦ (hP_prop T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
        (fun T hT ↦ (hP_prop T hT).1) hP_int fun T hT z hz ↦ ?_).trans (le_of_eq hC3_card)
      rcases mem_inter.mp hz with ⟨hzT, hz3⟩
      rcases mem_insert.mp ((hP_prop T hT).2.2.1 hzT) with rfl | hp'
      · exact False.elim (hsub.1.2.1 i₃ hz3)
      · simp only [W_R, W_B, mem_union] at hp'
        rcases hp' with (hV | (c1 | c4)) | (c2 | c3)
        · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ i₀ (hi₀_eq ▸ h35_ne)) hz3 hV)
        · have heq : i₃ = i₀ + 1 := by
            by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ _ hne) hz3 (hCj_sub _ c1)
          rw [← heq] at c1; simpa [Cj] using c1
        · have heq : i₃ = i₀ + 4 := by
            by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ _ hne) hz3 (hCj_sub _ c4)
          rw [← heq] at c4; simpa [Cj] using c4
        · have heq : i₃ = i₀ + 2 := by
            by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ _ hne) hz3 (hCj_sub _ c2)
          rw [← heq] at c2; simpa [Cj] using c2
        · have heq : i₃ = i₀ + 3 := by
            by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ _ hne) hz3 (hCj_sub _ c3)
          rw [← heq] at c3; simpa [Cj] using c3
  · -- At least 2 disjoint bad transversals `S₁, S₂` (`L1298–L1304`):
    right; right
    obtain ⟨P4, hP4_card, hP4_prop, hP4_int, hP4_0⟩ := pack_of_two_bad_and_extra_transversals
      hsub.1 hsub.2.1 hsub.2.2 hS12 hb1 hb2 0 hge2
    obtain ⟨hP4_pool, hP4_cap2⟩ := hP4_0 rfl
    let A'' (i : Fin 5) : Finset V := (A i) \ {S₁ i, S₂ i}
    have hA''_sub : ∀ i : Fin 5, A'' i ⊆ A i := fun _ ↦ sdiff_subset
    have hA''_ne : ∀ i : Fin 5, (A'' i).Nonempty := by
      intro i
      have hs2 : ({S₁ i, S₂ i} : Finset V) ⊆ A i := by
        intro z hz; simp at hz; rcases hz with rfl | rfl
        · exact (hS12 i).1
        · exact (hS12 i).2.1
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset hs2, card_pair (hS12 i).2.2]
      have := (hbounds i).1; omega
    have hA''_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A'' i) (A'' j) := fun i j hij ↦
      (hsub.1.2.2.1 i j hij).mono sdiff_subset sdiff_subset
    have hdisj_P4_A'' : Disjoint (Finset.univ.image S₁ ∪ Finset.univ.image S₂)
        (Finset.univ.biUnion A'') := by
      rw [Finset.disjoint_left]
      intro z hz12 hz''
      obtain ⟨j, _, hzj''⟩ := mem_biUnion.mp hz''
      rcases mem_sdiff.mp hzj'' with ⟨hzjA, hzj_not⟩
      rcases mem_union.mp hz12 with h1 | h2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
        have hij : i = j := by
          by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i j hne) (hS12 i).1 hzjA
        subst hij; exact hzj_not (by simp)
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h2
        have hij : i = j := by
          by_contra hne; exact Finset.disjoint_left.mp (hsub.1.2.2.1 i j hne) (hS12 i).2.1 hzjA
        subst hij; exact hzj_not (by simp)
    by_cases hbad3 : ∃ S₃ : Fin 5 → V, (∀ i : Fin 5, S₃ i ∈ A'' i) ∧
        hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₃ i)))
    · -- Subcase 2a: 3 disjoint bad transversals (`L1298–L1300`):
      obtain ⟨S₃, hS₃_mem, hS₃_bad⟩ := hbad3
      obtain ⟨T3a, T3b, h3_ne, h3_int, hu3a, hu3b, hc3a, hc3b, hs3a, hs3b, hk3a, hk3b⟩ :=
        obs_quintuple_transversal_two hsub.1 hsub.2.1 hsub.2.2
          (fun i ↦ hA''_sub i (hS₃_mem i)) hS₃_bad
      have hS₃_pool : Finset.univ.image S₃ ⊆ Finset.univ.biUnion A'' := by
        intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
        exact mem_biUnion.mpr ⟨i, mem_univ i, hS₃_mem i⟩
      have h4_inter_3 : ∀ T₄ ∈ P4, ∀ T₃ ∈ ({T3a, T3b} : Finset (Finset V)), T₄ ∩ T₃ ⊆ {u} := by
        intro T₄ h4' T₃ h3' z hz
        rcases mem_inter.mp hz with ⟨z4, z3⟩
        rcases mem_insert.mp (hP4_pool T₄ h4' z4) with rfl | zp4
        · exact mem_singleton_self _
        · have hs3 : T₃ ⊆ insert u (Finset.univ.image S₃) := by
            simp at h3'; rcases h3' with rfl | rfl <;> assumption
          rcases mem_insert.mp (hs3 z3) with rfl | zp3
          · exact mem_singleton_self _
          · exact False.elim (Finset.disjoint_left.mp hdisj_P4_A'' zp4 (hS₃_pool zp3))
      have hdisj_4_3 : Disjoint P4 {T3a, T3b} := by
        rw [Finset.disjoint_left]
        intro T h4' h3'
        have hsub_u : T ⊆ {u} := by simpa using h4_inter_3 T h4' T h3'
        have hc3 : T.card = 3 := (hP4_prop T h4').2.1.elim (fun h ↦ h.2) (fun h ↦ h.2)
        have hle1 : T.card ≤ ({u} : Finset V).card := Finset.card_le_card hsub_u
        rw [card_singleton] at hle1
        omega
      let P6 := P4 ∪ {T3a, T3b}
      have hP6_card : P6.card = 6 := by
        dsimp only [P6]; rw [card_union_of_disjoint hdisj_4_3, hP4_card, card_pair h3_ne]
      have hP6_prop : ∀ T ∈ P6, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
          ∀ i : Fin 5, (T ∩ A i).card ≤ 1 := by
        intro T hT
        rcases mem_union.mp hT with h4' | h3'
        · exact ⟨(hP4_prop T h4').1, (hP4_prop T h4').2.1, (hP4_prop T h4').2.2.2⟩
        · simp only [mem_insert, mem_singleton] at h3'
          rcases h3' with rfl | rfl
          · exact ⟨hu3a, hc3a, hk3a⟩
          · exact ⟨hu3b, hc3b, hk3b⟩
      have hP6_int : ∀ T₁ ∈ P6, ∀ T₂ ∈ P6, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u} := by
        intro T₁ h1 T₂ h2 hne
        rcases mem_union.mp h1 with h1_4 | h1_3 <;> rcases mem_union.mp h2 with h2_4 | h2_3
        · exact hP4_int T₁ h1_4 T₂ h2_4 hne
        · exact h4_inter_3 T₁ h1_4 T₂ h2_3
        · rw [inter_comm]; exact h4_inter_3 T₂ h2_4 T₁ h1_3
        · simp only [mem_insert, mem_singleton] at h1_3 h2_3
          rcases h1_3 with rfl | rfl <;> rcases h2_3 with rfl | rfl
          · exact False.elim (hne rfl)
          · exact h3_int
          · rw [inter_comm]; exact h3_int
          · exact False.elim (hne rfl)
      let B35 := crossEdges (A i₃) (A i₅) ∩ P6.biUnion triangleEdges
      have hB35_le3 : B35.card ≤ 3 := by
        dsimp only [B35]; rw [crossEdges_comm]
        exact (card_cross_used_le_of_target_subset (hsub.1.2.2.1 i₅ i₃ h35_ne.symm)
          (hsub.1.2.1 i₅) (hsub.1.2.1 i₃) (Subset.refl (A i₃))
          (fun T hT ↦ (hP6_prop T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
          (fun T hT ↦ (hP6_prop T hT).1) hP6_int (fun _ _ ↦ inter_subset_right)).trans
          (le_of_eq hi₃)
      by_cases hB_ne : B35.Nonempty
      · obtain ⟨e₀, he₀⟩ := hB_ne
        obtain ⟨T_drop, hTd_mem, he₀_T⟩ := mem_biUnion.mp (mem_inter.mp he₀).2
        refine hfinish (P := P6.erase T_drop) (by rw [card_erase_of_mem hTd_mem, hP6_card])
          (fun T hT ↦ hP6_prop T (mem_erase.mp hT).2)
          (fun T₁ h1 T₂ h2 hne ↦ hP6_int T₁ (mem_erase.mp h1).2 T₂ (mem_erase.mp h2).2 hne) ?_
        have hsub_er :
            crossEdges (A i₃) (A i₅) ∩ (P6.erase T_drop).biUnion triangleEdges ⊆ B35.erase e₀ := by
          intro e he
          rcases mem_inter.mp he with ⟨hec, hebi⟩
          obtain ⟨T, hTP, heT⟩ := mem_biUnion.mp hebi
          rcases mem_erase.mp hTP with ⟨hT_ne, hT6⟩
          refine mem_erase.mpr ⟨fun hEq ↦ ?_, mem_inter.mpr ⟨hec, mem_biUnion.mpr ⟨T, hT6, heT⟩⟩⟩
          exact Finset.disjoint_left.mp (disjoint_triangleEdges_of_inter_le_one
            ((Finset.card_le_card (hP6_int T hT6 T_drop hTd_mem hT_ne)).trans
              (le_of_eq (card_singleton u))))
            heT (hEq ▸ he₀_T)
        have hle := Finset.card_le_card hsub_er
        rw [card_erase_of_mem he₀] at hle
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
        have hT3a_mem : T3a ∈ P6 := mem_union_right _ (by simp)
        refine hfinish (P := P6.erase T3a) (by rw [card_erase_of_mem hT3a_mem, hP6_card])
          (fun T hT ↦ hP6_prop T (mem_erase.mp hT).2)
          (fun T₁ h1 T₂ h2 hne ↦ hP6_int T₁ (mem_erase.mp h1).2 T₂ (mem_erase.mp h2).2 hne) ?_
        have hsub_emp :
            crossEdges (A i₃) (A i₅) ∩ (P6.erase T3a).biUnion triangleEdges ⊆ B35 := by
          intro e he
          exact mem_inter.mpr ⟨(mem_inter.mp he).1,
            biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _) (mem_inter.mp he).2⟩
        rw [hB_ne] at hsub_emp
        have hle : (crossEdges (A i₃) (A i₅) ∩ (P6.erase T3a).biUnion triangleEdges).card ≤
            (∅ : Finset (Sym2 V)).card := Finset.card_le_card hsub_emp
        rw [card_empty] at hle
        omega
    · -- Subcase 2b: 2 disjoint bad transversals, no 3rd in `A''` (`L1301–L1304`):
      obtain ⟨i₀, hred'', hblue''⟩ := prop_no_bad_configs_sets G u A'' hA''_ne hA''_disj hbad3
      obtain ⟨v, hv⟩ := hA''_ne i₀
      let j_forb : Fin 5 := if i₀ = i₃ then i₅ else if i₀ = i₅ then i₃ else i₀
      have hnot_35 : ∀ {j_w : Fin 5}, j_w ≠ j_forb →
          ¬ (i₀ = i₃ ∧ j_w = i₅) ∧ ¬ (i₀ = i₅ ∧ j_w = i₃) := by
        intro j_w hjw
        refine ⟨fun ⟨h1, h2⟩ ↦ hjw ?_, fun ⟨h1, h2⟩ ↦ hjw ?_⟩
        · simp [j_forb, h1, h2]
        · simp [j_forb, h1, h35_ne.symm, h2]
      have hex_T5 : ∃ (j_w : Fin 5) (w : V),
          j_w ≠ i₀ ∧ j_w ≠ j_forb ∧ w ∈ A'' j_w ∧
          (G.IsNClique 3 ({u, v, w} : Finset V) ∨ Gᶜ.IsNClique 3 ({u, v, w} : Finset V)) := by
        by_cases huv : G.Adj u v
        · let j_w : Fin 5 := if i₀ + 1 = j_forb then i₀ + 4 else i₀ + 1
          have hjw_14 : j_w = i₀ + 1 ∨ j_w = i₀ + 4 := by
            dsimp only [j_w]; split_ifs <;> simp
          have hjw_ne0 : j_w ≠ i₀ := by
            rcases hjw_14 with hj | hj <;> (rw [hj]; clear * -; revert i₀; decide)
          have hjw_nef : j_w ≠ j_forb := by
            dsimp only [j_w]; split_ifs with h
            · intro h4f; have : i₀ + 1 = i₀ + 4 := h.trans h4f.symm
              exact absurd this (by clear * -; revert i₀; decide)
            · exact h
          obtain ⟨w, hw⟩ := hA''_ne j_w
          have huw : G.Adj u w := by
            rcases hjw_14 with hj | hj
            · exact hred'' w (mem_union_left _ (hj ▸ hw))
            · exact hred'' w (mem_union_right _ (hj ▸ hw))
          have hvw : G.Adj v w := by
            rcases hjw_14 with hj | hj
            · exact hsub.2.1 i₀ (i₀ + 1) (Or.inl (fin5_add_one_sub i₀))
                v (hA''_sub _ hv) w (hA''_sub _ (hj ▸ hw))
            · exact hsub.2.1 i₀ (i₀ + 4) (Or.inr (by clear * -; revert i₀; decide))
                v (hA''_sub _ hv) w (hA''_sub _ (hj ▸ hw))
          exact ⟨j_w, w, hjw_ne0, hjw_nef, hw, Or.inl (is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)⟩
        · let j_w : Fin 5 := if i₀ + 2 = j_forb then i₀ + 3 else i₀ + 2
          have hjw_23 : j_w = i₀ + 2 ∨ j_w = i₀ + 3 := by
            dsimp only [j_w]; split_ifs <;> simp
          have hjw_ne0 : j_w ≠ i₀ := by
            rcases hjw_23 with hj | hj <;> (rw [hj]; clear * -; revert i₀; decide)
          have hjw_nef : j_w ≠ j_forb := by
            dsimp only [j_w]; split_ifs with h
            · intro h3f; have : i₀ + 2 = i₀ + 3 := h.trans h3f.symm
              exact absurd this (by clear * -; revert i₀; decide)
            · exact h
          obtain ⟨w, hw⟩ := hA''_ne j_w
          have huw : ¬ G.Adj u w := by
            rcases hjw_23 with hj | hj
            · exact hblue'' w (mem_union_left _ (hj ▸ hw))
            · exact hblue'' w (mem_union_right _ (hj ▸ hw))
          have hvw : ¬ G.Adj v w := by
            rcases hjw_23 with hj | hj
            · exact hsub.2.2 i₀ (i₀ + 2) (Or.inl (by clear * -; revert i₀; decide))
                v (hA''_sub _ hv) w (hA''_sub _ (hj ▸ hw))
            · exact hsub.2.2 i₀ (i₀ + 3) (Or.inr (by clear * -; revert i₀; decide))
                v (hA''_sub _ hv) w (hA''_sub _ (hj ▸ hw))
          have huv_ne : u ≠ v := fun h ↦ hsub.1.2.1 i₀ (h ▸ hA''_sub _ hv)
          have huw_ne : u ≠ w := fun h ↦ hsub.1.2.1 j_w (h ▸ hA''_sub _ hw)
          have hvw_ne : v ≠ w := fun h ↦
            Finset.disjoint_left.mp (hsub.1.2.2.1 i₀ j_w hjw_ne0.symm) (hA''_sub _ hv) (h ▸ hA''_sub _ hw)
          exact ⟨j_w, w, hjw_ne0, hjw_nef, hw, Or.inr (is3Clique_iff.mpr ⟨u, v, w,
            (compl_adj G u v).mpr ⟨huv_ne, huv⟩,
            (compl_adj G u w).mpr ⟨huw_ne, huw⟩,
            (compl_adj G v w).mpr ⟨hvw_ne, hvw⟩, rfl⟩)⟩
      obtain ⟨j_w, w, hjw_ne0, hjw_nef, hw, hT5_clq⟩ := hex_T5
      let T₅ : Finset V := {u, v, w}
      have hT5_inter_P4 : ∀ T ∈ P4, T₅ ∩ T ⊆ {u} := by
        intro T hT z hz
        rcases mem_inter.mp hz with ⟨hz5, hz4⟩
        simp only [T₅, mem_insert, mem_singleton] at hz5 ⊢
        rcases hz5 with rfl | rfl | rfl
        · rfl
        · rcases mem_insert.mp (hP4_pool T hT hz4) with rfl | hp4
          · rfl
          · exact False.elim (Finset.disjoint_left.mp hdisj_P4_A'' hp4
              (mem_biUnion.mpr ⟨i₀, mem_univ i₀, hv⟩))
        · rcases mem_insert.mp (hP4_pool T hT hz4) with rfl | hp4
          · rfl
          · exact False.elim (Finset.disjoint_left.mp hdisj_P4_A'' hp4
              (mem_biUnion.mpr ⟨j_w, mem_univ j_w, hw⟩))
      have hT5_notMem : T₅ ∉ P4 := by
        intro hm
        have hsub_u : T₅ ⊆ {u} := by simpa using hT5_inter_P4 T₅ hm
        have hc3 : T₅.card = 3 := hT5_clq.elim (fun h ↦ h.2) (fun h ↦ h.2)
        have hle1 : T₅.card ≤ ({u} : Finset V).card := Finset.card_le_card hsub_u
        rw [card_singleton] at hle1
        omega
      have hT5_no_35 : Disjoint (crossEdges (A i₃) (A i₅)) (triangleEdges T₅) := by
        rw [Finset.disjoint_left]
        intro e hec he5
        have hno := hnot_35 hjw_nef
        induction e using Sym2.ind with
        | _ x y =>
          rcases mem_triangleEdges_iff.mp he5 with ⟨hxy, hx5, hy5⟩
          have hmem_case : ∀ {z k}, z ∈ T₅ → z ∈ A k → (z = v ∧ i₀ = k) ∨ (z = w ∧ j_w = k) := by
            intro z k hzT hzk
            simp only [T₅, mem_insert, mem_singleton] at hzT
            rcases hzT with rfl | rfl | rfl
            · exact False.elim (hsub.1.2.1 k hzk)
            · refine Or.inl ⟨rfl, ?_⟩
              by_contra hne
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₀ k hne) (hA''_sub _ hv) hzk
            · refine Or.inr ⟨rfl, ?_⟩
              by_contra hne
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_w k hne) (hA''_sub _ hw) hzk
          rcases (mem_crossEdges_iff (hsub.1.2.2.1 i₃ i₅ h35_ne)).mp hec with ⟨hx3, hy5'⟩ | ⟨hx5', hy3⟩
          · rcases hmem_case hx5 hx3 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
            rcases hmem_case hy5 hy5' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
            · exact hxy rfl
            · exact hno.1 ⟨h1, h2⟩
            · exact hno.2 ⟨h2, h1⟩
            · exact hxy rfl
          · rcases hmem_case hx5 hx5' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
            rcases hmem_case hy5 hy3 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
            · exact hxy rfl
            · exact hno.2 ⟨h1, h2⟩
            · exact hno.1 ⟨h2, h1⟩
            · exact hxy rfl
      refine hfinish (P := insert T₅ P4) (by rw [card_insert_of_notMem hT5_notMem, hP4_card])
        (fun T hT ↦ ?_) (fun T₁ h1 T₂ h2 hne ↦ ?_) ?_
      · rcases mem_insert.mp hT with rfl | h4'
        · refine ⟨by simp [T₅], hT5_clq, fun k ↦ Finset.card_le_one.mpr fun x hx y hy ↦ ?_⟩
          rcases mem_inter.mp hx with ⟨hxT, hxk⟩
          rcases mem_inter.mp hy with ⟨hyT, hyk⟩
          simp only [T₅, mem_insert, mem_singleton] at hxT hyT
          have hxc : (x = v ∧ i₀ = k) ∨ (x = w ∧ j_w = k) := by
            rcases hxT with rfl | rfl | rfl
            · exact False.elim (hsub.1.2.1 k hxk)
            · refine Or.inl ⟨rfl, ?_⟩
              by_contra hne
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₀ k hne) (hA''_sub _ hv) hxk
            · refine Or.inr ⟨rfl, ?_⟩
              by_contra hne
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_w k hne) (hA''_sub _ hw) hxk
          have hyc : (y = v ∧ i₀ = k) ∨ (y = w ∧ j_w = k) := by
            rcases hyT with rfl | rfl | rfl
            · exact False.elim (hsub.1.2.1 k hyk)
            · refine Or.inl ⟨rfl, ?_⟩
              by_contra hne
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₀ k hne) (hA''_sub _ hv) hyk
            · refine Or.inr ⟨rfl, ?_⟩
              by_contra hne
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_w k hne) (hA''_sub _ hw) hyk
          rcases hxc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyc with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · rfl
          · exact False.elim (hjw_ne0 h)
          · exact False.elim (hjw_ne0 h.symm)
          · rfl
        · exact ⟨(hP4_prop T h4').1, (hP4_prop T h4').2.1, (hP4_prop T h4').2.2.2⟩
      · rcases mem_insert.mp h1 with rfl | h1_4 <;> rcases mem_insert.mp h2 with rfl | h2_4
        · exact False.elim (hne rfl)
        · exact hT5_inter_P4 T₂ h2_4
        · rw [inter_comm]; exact hT5_inter_P4 T₁ h1_4
        · exact hP4_int T₁ h1_4 T₂ h2_4 hne
      · have hEq : crossEdges (A i₃) (A i₅) ∩ (insert T₅ P4).biUnion triangleEdges =
            crossEdges (A i₃) (A i₅) ∩ P4.biUnion triangleEdges := by
          ext e; simp only [biUnion_insert, inter_union_distrib_left,
            Finset.disjoint_iff_inter_eq_empty.mp hT5_no_35, empty_union]
        rw [hEq]; exact hP4_cap2 i₃ i₅ h35_ne
  · -- One bad config (`L1305–L1307`):
    by_cases hi₀_3 : (A i₀).card = 3
    · exact Or.inr (Or.inl ⟨i₀, hi₀_3, h1flip⟩)
    · right; right
      have hi₀_ge4 : 4 ≤ (A i₀).card := by have := (hbounds i₀).1; omega
      have hi₀_ne3 : i₀ ≠ i₃ := fun h ↦ hi₀_3 (h ▸ hi₃)
      obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := Finset.exists_subset_card_eq hi₀_ge4
      obtain ⟨C3R, hC3R_sub, hC3R_card⟩ := exists_capped_subset ((A i₃).erase v_R) 2
      obtain ⟨C3B, hC3B_sub, hC3B_card⟩ := exists_capped_subset ((A i₃).erase v_B) 2
      have hC3R_eq2 : C3R.card = 2 := by
        rw [hC3R_card]
        have : 2 ≤ ((A i₃).erase v_R).card := by
          by_cases hm : v_R ∈ A i₃
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        omega
      have hC3B_eq2 : C3B.card = 2 := by
        rw [hC3B_card]
        have : 2 ≤ ((A i₃).erase v_B).card := by
          by_cases hm : v_B ∈ A i₃
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        omega
      let CR (j : Fin 5) : Finset V := if j = i₃ then C3R else (A j).erase v_R
      let CB (j : Fin 5) : Finset V := if j = i₃ then C3B else (A j).erase v_B
      have hCR_sub : ∀ j : Fin 5, CR j ⊆ (A j).erase v_R := fun j ↦ by
        dsimp only [CR]; split_ifs with h
        · subst h; exact hC3R_sub
        · exact Subset.refl _
      have hCB_sub : ∀ j : Fin 5, CB j ⊆ (A j).erase v_B := fun j ↦ by
        dsimp only [CB]; split_ifs with h
        · subst h; exact hC3B_sub
        · exact Subset.refl _
      have hCR_ge : ∀ j : Fin 5, (j = i₃ ∧ (CR j).card = 2) ∨ (j ≠ i₃ ∧ 3 ≤ (CR j).card) := by
        intro j
        by_cases h : j = i₃
        · left; refine ⟨h, ?_⟩; subst h; simp [CR, hC3R_eq2]
        · right; refine ⟨h, ?_⟩
          simp only [CR, h, ↓reduceIte]
          have hge4_j : 4 ≤ (A j).card := by
            by_cases h5 : j = i₅
            · subst h5; omega
            · have := h4 j h h5; omega
          by_cases hm : v_R ∈ A j
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
      have hCB_ge : ∀ j : Fin 5, (j = i₃ ∧ (CB j).card = 2) ∨ (j ≠ i₃ ∧ 3 ≤ (CB j).card) := by
        intro j
        by_cases h : j = i₃
        · left; refine ⟨h, ?_⟩; subst h; simp [CB, hC3B_eq2]
        · right; refine ⟨h, ?_⟩
          simp only [CB, h, ↓reduceIte]
          have hge4_j : 4 ≤ (A j).card := by
            by_cases h5 : j = i₅
            · subst h5; omega
            · have := h4 j h h5; omega
          by_cases hm : v_B ∈ A j
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
      let W_R := CR (i₀ + 1) ∪ CR (i₀ + 4)
      let W_B := CB (i₀ + 2) ∪ CB (i₀ + 3)
      have hWR_sub : W_R ⊆ (A (i₀ + 1) ∪ A (i₀ + 4)).erase v_R := by
        intro z hz
        rcases mem_union.mp hz with h1 | h4'
        · rcases mem_erase.mp (hCR_sub _ h1) with ⟨hne, hz1⟩
          exact mem_erase.mpr ⟨hne, mem_union_left _ hz1⟩
        · rcases mem_erase.mp (hCR_sub _ h4') with ⟨hne, hz4⟩
          exact mem_erase.mpr ⟨hne, mem_union_right _ hz4⟩
      have hWB_sub : W_B ⊆ (A (i₀ + 2) ∪ A (i₀ + 3)).erase v_B := by
        intro z hz
        rcases mem_union.mp hz with h2 | h3
        · rcases mem_erase.mp (hCB_sub _ h2) with ⟨hne, hz2⟩
          exact mem_erase.mpr ⟨hne, mem_union_left _ hz2⟩
        · rcases mem_erase.mp (hCB_sub _ h3) with ⟨hne, hz3⟩
          exact mem_erase.mpr ⟨hne, mem_union_right _ hz3⟩
      have hWR_ge4 : 4 ≤ W_R.card := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          ((hCR_sub _).trans (erase_subset _ _)) ((hCR_sub _).trans (erase_subset _ _)))]
        have hne14 : i₀ + 1 ≠ i₀ + 4 := by clear * -; revert i₀; decide
        rcases hCR_ge (i₀ + 1) with ⟨e1, c1⟩ | ⟨_, c1⟩ <;>
        rcases hCR_ge (i₀ + 4) with ⟨e4, c4⟩ | ⟨_, c4⟩
        · exact False.elim (hne14 (e1.trans e4.symm))
        · omega
        · omega
        · omega
      have hWB_ge4 : 4 ≤ W_B.card := by
        rw [card_union_of_disjoint ((hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)).mono
          ((hCB_sub _).trans (erase_subset _ _)) ((hCB_sub _).trans (erase_subset _ _)))]
        have hne23 : i₀ + 2 ≠ i₀ + 3 := by clear * -; revert i₀; decide
        rcases hCB_ge (i₀ + 2) with ⟨e2, c2⟩ | ⟨_, c2⟩ <;>
        rcases hCB_ge (i₀ + 3) with ⟨e3, c3⟩ | ⟨_, c3⟩
        · exact False.elim (hne23 (e2.trans e3.symm))
        · omega
        · omega
        · omega
      obtain ⟨P, hPc, hPp, hPi⟩ := combine_partner_and_star hsub hjR hjB hvR hvB
        hT0 hR_u hB_u hV₀_sub hWR_sub hWB_sub
        (by rw [hV₀_card]; exact hWR_ge4) (by rw [hV₀_card]; exact hWB_ge4)
      refine hfinish (by rw [hPc, hV₀_card])
        (fun T hT ↦ ⟨(hPp T hT).1, (hPp T hT).2.1, (hPp T hT).2.2.1⟩) hPi ?_
      let T₀ : Finset V := {u, v_R, v_B}
      by_cases hi₀_5 : i₀ = i₅
      · subst hi₀_5
        have hT0_no : Disjoint (crossEdges (A i₃) (A i₀)) (triangleEdges T₀) := by
          rw [Finset.disjoint_left]
          intro e hec he0
          have hjR_ne : j_R ≠ i₀ := by clear * - hjR; revert i₀ j_R hjR; decide
          have hjB_ne : j_B ≠ i₀ := by clear * - hjB; revert i₀ j_B hjB; decide
          induction e using Sym2.ind with
          | _ x y =>
            rcases mem_triangleEdges_iff.mp he0 with ⟨_, hx0, hy0⟩
            rcases (mem_crossEdges_iff (hsub.1.2.2.1 i₃ i₀ h35_ne)).mp hec with ⟨_, hyi0⟩ | ⟨hxi0, _⟩
            · simp only [T₀, mem_insert, mem_singleton] at hy0
              rcases hy0 with rfl | rfl | rfl
              · exact hsub.1.2.1 i₀ hyi0
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_R i₀ hjR_ne) hvR hyi0
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_B i₀ hjB_ne) hvB hyi0
            · simp only [T₀, mem_insert, mem_singleton] at hx0
              rcases hx0 with rfl | rfl | rfl
              · exact hsub.1.2.1 i₀ hxi0
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_R i₀ hjR_ne) hvR hxi0
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j_B i₀ hjB_ne) hvB hxi0
        have hEq_er : crossEdges (A i₃) (A i₀) ∩ P.biUnion triangleEdges =
            crossEdges (A i₃) (A i₀) ∩ (P.erase T₀).biUnion triangleEdges := by
          ext e; simp only [mem_inter, mem_biUnion, mem_erase, and_congr_right_iff]
          intro hec
          refine ⟨fun ⟨T, hTP, heT⟩ ↦ ⟨T, ⟨fun hEq ↦
            Finset.disjoint_left.mp hT0_no hec (hEq ▸ heT), hTP⟩, heT⟩,
            fun ⟨T, ⟨_, hTP⟩, heT⟩ ↦ ⟨T, hTP, heT⟩⟩
        rw [hEq_er, crossEdges_comm]
        -- `i₃ ≠ i₀`, so `i₃ ∈ {i₀+1, i₀+4}` (hit inside `C3R`) OR `i₃ ∈ {i₀+2, i₀+3}` (hit inside `C3B`)!
        have h3_cap : ∃ C_cap ⊆ A i₃, C_cap.card = 2 ∧
            ∀ T ∈ P.erase T₀, T ∩ A i₃ ⊆ C_cap := by
          rcases fin5_offset_cases i₀ i₃ with h0 | h1 | h2 | h3 | h4'
          · exact False.elim (hi₀_ne3 h0.symm)
          · refine ⟨C3R, hC3R_sub.trans (erase_subset _ _), hC3R_eq2, fun T hTe z hz ↦ ?_⟩
            rcases mem_inter.mp hz with ⟨hzT, hz3⟩
            have hTs := (((hPp T (mem_erase.mp hTe).2).2.2.2).resolve_left (mem_erase.mp hTe).1).1
            rcases mem_insert.mp (hTs hzT) with rfl | hp'
            · exact False.elim (hsub.1.2.1 i₃ hz3)
            · simp only [W_R, W_B, mem_union] at hp'
              rcases hp' with (hV | (c1 | c4)) | (c2 | c3)
              · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ i₀ h35_ne) hz3 (hV₀_sub hV))
              · rw [← h1] at c1; simpa [CR] using c1
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 4) (by rw [h1]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCR_sub _ c4)))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 2) (by rw [h1]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCB_sub _ c2)))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 3) (by rw [h1]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCB_sub _ c3)))
          · refine ⟨C3B, hC3B_sub.trans (erase_subset _ _), hC3B_eq2, fun T hTe z hz ↦ ?_⟩
            rcases mem_inter.mp hz with ⟨hzT, hz3⟩
            have hTs := (((hPp T (mem_erase.mp hTe).2).2.2.2).resolve_left (mem_erase.mp hTe).1).1
            rcases mem_insert.mp (hTs hzT) with rfl | hp'
            · exact False.elim (hsub.1.2.1 i₃ hz3)
            · simp only [W_R, W_B, mem_union] at hp'
              rcases hp' with (hV | (c1 | c4)) | (c2 | c3)
              · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ i₀ h35_ne) hz3 (hV₀_sub hV))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 1) (by rw [h2]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCR_sub _ c1)))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 4) (by rw [h2]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCR_sub _ c4)))
              · rw [← h2] at c2; simpa [CB] using c2
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 3) (by rw [h2]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCB_sub _ c3)))
          · refine ⟨C3B, hC3B_sub.trans (erase_subset _ _), hC3B_eq2, fun T hTe z hz ↦ ?_⟩
            rcases mem_inter.mp hz with ⟨hzT, hz3⟩
            have hTs := (((hPp T (mem_erase.mp hTe).2).2.2.2).resolve_left (mem_erase.mp hTe).1).1
            rcases mem_insert.mp (hTs hzT) with rfl | hp'
            · exact False.elim (hsub.1.2.1 i₃ hz3)
            · simp only [W_R, W_B, mem_union] at hp'
              rcases hp' with (hV | (c1 | c4)) | (c2 | c3)
              · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ i₀ h35_ne) hz3 (hV₀_sub hV))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 1) (by rw [h3]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCR_sub _ c1)))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 4) (by rw [h3]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCR_sub _ c4)))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 2) (by rw [h3]; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCB_sub _ c2)))
              · rw [← h3] at c3; simpa [CB] using c3
          · refine ⟨C3R, hC3R_sub.trans (erase_subset _ _), hC3R_eq2, fun T hTe z hz ↦ ?_⟩
            rcases mem_inter.mp hz with ⟨hzT, hz3⟩
            have hTs := (((hPp T (mem_erase.mp hTe).2).2.2.2).resolve_left (mem_erase.mp hTe).1).1
            rcases mem_insert.mp (hTs hzT) with rfl | hp'
            · exact False.elim (hsub.1.2.1 i₃ hz3)
            · simp only [W_R, W_B, mem_union] at hp'
              rcases hp' with (hV | (c1 | c4)) | (c2 | c3)
              · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ i₀ h35_ne) hz3 (hV₀_sub hV))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 1) (by rw [h4']; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCR_sub _ c1)))
              · rw [← h4'] at c4; simpa [CR] using c4
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 2) (by rw [h4']; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCB_sub _ c2)))
              · exact False.elim (Finset.disjoint_left.mp
                  (hsub.1.2.2.1 i₃ (i₀ + 3) (by rw [h4']; clear * -; revert i₀; decide))
                  hz3 (erase_subset _ _ (hCB_sub _ c3)))
        obtain ⟨C_cap, hCs, hCc, hCT⟩ := h3_cap
        exact (card_cross_used_le_of_target_subset (hsub.1.2.2.1 i₀ i₃ h35_ne.symm)
          (hsub.1.2.1 i₀) (hsub.1.2.1 i₃) hCs
          (fun T hT ↦ (hPp T (mem_erase.mp hT).2).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
          (fun T hT ↦ (hPp T (mem_erase.mp hT).2).1)
          (fun T₁ h1 T₂ h2 hne ↦ hPi T₁ (mem_erase.mp h1).2 T₂ (mem_erase.mp h2).2 hne)
          hCT).trans (le_of_eq hCc)
      · -- Neither `i₃` nor `i₅` is `i₀`: only `T₀` can contribute an edge in `crossEdges (A i₃) (A i₅)`!
        have hsub_T0 : crossEdges (A i₃) (A i₅) ∩ P.biUnion triangleEdges ⊆ {s(v_R, v_B)} := by
          intro e he
          rcases mem_inter.mp he with ⟨hec, hebi⟩
          obtain ⟨T, hTP, heT⟩ := mem_biUnion.mp hebi
          rcases (hPp T hTP).2.2.2 with rfl | ⟨_, hTV⟩
          · induction e using Sym2.ind with
            | _ x y =>
              rcases mem_triangleEdges_iff.mp heT with ⟨hxy, hx0, hy0⟩
              have hxu : x ≠ u := fun h ↦ by
                subst h
                rcases (mem_crossEdges_iff (hsub.1.2.2.1 i₃ i₅ h35_ne)).mp hec with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                  exact hsub.1.2.1 _ h1
              have hyu : y ≠ u := fun h ↦ by
                subst h
                rcases (mem_crossEdges_iff (hsub.1.2.2.1 i₃ i₅ h35_ne)).mp hec with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
                  exact hsub.1.2.1 _ h2
              simp only [mem_insert, mem_singleton, hxu, hyu, false_or] at hx0 hy0
              rw [mem_singleton, Sym2.eq_iff]
              rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
              · exact False.elim (hxy rfl)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact False.elim (hxy rfl)
          · exfalso
            obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ V₀).card)
            rcases mem_inter.mp hv₀ with ⟨hv₀T, hv₀V⟩
            have hv₀A : v₀ ∈ A i₀ := hV₀_sub hv₀V
            have hnot_uv0 : ∀ {z : V}, z ∈ A i₃ ∪ A i₅ → z ∉ ({u, v₀} : Finset V) := by
              intro z hz huv
              simp only [mem_insert, mem_singleton] at huv
              rcases mem_union.mp hz with hz3 | hz5 <;> rcases huv with rfl | rfl
              · exact hsub.1.2.1 i₃ hz3
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₃ i₀ hi₀_ne3.symm) hz3 hv₀A
              · exact hsub.1.2.1 i₅ hz5
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 i₅ i₀ (Ne.symm hi₀_5)) hz5 hv₀A
            induction e using Sym2.ind with
            | _ x y =>
              rcases mem_triangleEdges_iff.mp heT with ⟨hxy, hxT, hyT⟩
              have hxy_ab : x ∈ A i₃ ∪ A i₅ ∧ y ∈ A i₃ ∪ A i₅ := by
                rcases (mem_crossEdges_iff (hsub.1.2.2.1 i₃ i₅ h35_ne)).mp hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨mem_union_left _ h1, mem_union_right _ h2⟩
                · exact ⟨mem_union_right _ h1, mem_union_left _ h2⟩
              have hu_ne_v0 : u ≠ v₀ := fun h ↦ hsub.1.2.1 i₀ (h ▸ hv₀A)
              have h4sub : ({u, v₀, x, y} : Finset V) ⊆ T := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · exact (hPp T hTP).1
                · exact hv₀T
                · exact hxT
                · exact hyT
              have hx_not3 : x ∉ ({y, u, v₀} : Finset V) := by
                intro hx3
                rcases mem_insert.mp hx3 with rfl | hx2
                · exact hxy rfl
                · exact hnot_uv0 hxy_ab.1 hx2
              have hy_not2 : y ∉ ({u, v₀} : Finset V) := hnot_uv0 hxy_ab.2
              have h4_eq : ({u, v₀, x, y} : Finset V) = insert x (insert y {u, v₀}) := by
                ext z; simp [or_left_comm, or_comm]
              have hcard4 : ({u, v₀, x, y} : Finset V).card = 4 := by
                rw [h4_eq, card_insert_of_notMem hx_not3, card_insert_of_notMem hy_not2,
                  card_pair hu_ne_v0]
              have hcardT : T.card = 3 := (hPp T hTP).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2)
              have hle := Finset.card_le_card h4sub
              omega
        exact (Finset.card_le_card hsub_T0).trans (by simp)

end SubPentagonExtensions

/-! ### 7. Lemma 5.8 (`lem:pentagon-balanced-mistake`, `arXiv:2008.05311` Appendix B L1312–L1396) -/

private lemma valid_5x4_two_edges :
    validTwoBlobTable 5 4 6
      (fun i j ↦ (i.val == 0) && decide (j.val < 2))
      (fun i₁ i₂ j ↦ if !decide (i₁ < i₂) then 0
        else if i₁.val == 0 then (if 2 ≤ j.val then 3 else 0)
        else if j.val < 2 then 2 else 1)
      (fun i j₁ j₂ ↦ if !decide (j₁ < j₂) || i.val == 0 then 0
        else if i.val ≤ 2 then 2 else 1) = true := by
  decide

private lemma valid_5x5_two_edges :
    validTwoBlobTable 5 5 12
      (fun i j ↦ (i.val == 0) && decide (j.val < 2))
      (fun i₁ i₂ j ↦ if !decide (i₁ < i₂) then 0
        else if i₁.val == 0 then (if 2 ≤ j.val then 4 else 0)
        else if j.val < 2 then 3 else 2)
      (fun i j₁ j₂ ↦ if !decide (j₁ < j₂) || i.val == 0 then 0 else 3) = true := by
  decide

private lemma valid_3x4_single_hole :
    validTwoBlobTableGen 3 4 3
      (fun i j ↦ decide (i.val < 2) && (j.val == 0))
      (fun j₁ j₂ ↦ (j₁.val == 0) && (j₂.val == 3))
      (fun i₁ i₂ j ↦ if !decide (i₁ < i₂) || j.val == 0 then 0 else 1)
      (fun i j₁ j₂ ↦ if !decide (j₁ < j₂) then 0
        else if j₁.val == 0 then (if i.val == 2 && j₂.val < 3 then 3 else 0)
        else if i.val == 0 then 2 else if i.val == 1 then 1 else 0) = true := by
  decide

private lemma fin5_neg_add_sub (i₀ : Fin 5) :
    (-(i₀) + 1 = -(i₀ + 4) ∧ -(i₀) + 4 = -(i₀ + 1)) ∧
    (-(i₀) + 2 = -(i₀ + 3) ∧ -(i₀) + 3 = -(i₀ + 2)) := by
  revert i₀; decide

private lemma fin5_not_mem_014 :
    ∀ a b : Fin 5, a ≠ b →
      (a = 4 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
      (a ∉ ({0, 1, 4} : Finset (Fin 5)) ∨ b ∉ ({0, 1, 4} : Finset (Fin 5))) := by
  decide

section BalancedMistake

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Supplemental two-blob cross half-packing for `|A| = 5, |B| ∈ {4, 5}` minus at most two edges
incident to `x₀ ∈ A` (repairing the `t = 4, |A_5| = 5` subcase of `arXiv:2008.05311` L1374). -/
lemma prop_AB_five_two_edges {A B : Finset V} (hdisj : Disjoint A B)
    (hA5 : A.card = 5) (hB45 : B.card = 4 ∨ B.card = 5)
    {x₀ : V} (hx₀ : x₀ ∈ A)
    {F : Finset (Sym2 V)} (hF_sub : F ⊆ crossEdges A B) (hF_card : F.card ≤ 2)
    (hF_inc : ∀ e ∈ F, x₀ ∈ e) :
    ∃ w : Finset V → ℝ≥0, IsCrossHalfPacking A B (crossEdges A B \ F) w := by
  classical
  generalize hB_eq : B.card = β at hB45
  have hβ_ge3 : 3 ≤ β := by omega
  let eA₀ : Fin 5 ≃ {v : V // v ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA5])).symm
  let eA : Fin 5 ≃ {v : V // v ∈ A} := (Equiv.swap (0 : Fin 5) (eA₀.symm ⟨x₀, hx₀⟩)).trans eA₀
  have heA0 : (eA 0 : V) = x₀ := by
    dsimp only [eA, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (eA₀.apply_symm_apply _)
  let S_B := B.filter (fun b ↦ s(x₀, b) ∈ F)
  have hSB_sub : S_B ⊆ B.filter (fun b ↦ ∃ e ∈ F, b ∈ e) := by
    intro b hb; rcases mem_filter.mp hb with ⟨hbB, hbF⟩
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
    · refine ⟨eB₀, fun j hj ↦ ?_⟩; rw [Finset.card_eq_zero.mp hc0] at hj; simp at hj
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
      have hy₀B : y₀ ∈ B := (mem_filter.mp (by rw [hy_eq]; simp : y₀ ∈ S_B)).1
      have hy₁B : y₁ ∈ B := (mem_filter.mp (by rw [hy_eq]; simp : y₁ ∈ S_B)).1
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
        rw [Equiv.swap_apply_of_ne_of_ne (show z0 ≠ z1 by intro h; injection h with h; omega)
          hk₁_ne0.symm, he0]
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
  have hall : ∀ (i : Fin 5) (j : Fin β), ((i.val == 0) && decide (j.val < 2)) = false →
      s((eA i : V), (eB j : V)) ∈ crossEdges A B \ F := by
    intro i j hforb
    refine mem_sdiff.mpr ⟨(mem_crossEdges_iff hdisj).mpr (Or.inl ⟨(eA i).2, (eB j).2⟩), fun hF ↦ ?_⟩
    rcases Sym2.mem_iff.mp (hF_inc _ hF) with hxA | hxB
    · have hi : i = 0 := eA.injective (Subtype.ext (hxA.symm.trans heA0.symm))
      have hF' : s(x₀, (eB j : V)) ∈ F := by rwa [hxA]
      have hj_lt : j.val < 2 := heB j (mem_filter.mpr ⟨(eB j).2, hF'⟩)
      have hi0 : i.val = 0 := by rw [hi]; rfl
      simp [hi0, hj_lt] at hforb
    · exact Finset.disjoint_left.mp hdisj hx₀ (hxB ▸ (eB j).2)
  rcases hB45 with h4 | h5
  · subst h4
    exact isCrossHalfPacking_of_validTwoBlobTable hdisj valid_5x4_two_edges eA eB hall
  · subst h5
    exact isCrossHalfPacking_of_validTwoBlobTable hdisj valid_5x5_two_edges eA eB hall

/-- Supplemental three-blob cross packing on `(A, B, C)` with `|A| = 3`, `|B| = 4`, `|C| ∈ {3, 4}`,
`F_AB ⊆ crossEdges A B` of size `≤ 2` incident to `x₀ ∈ B`, and complete `crossEdges B C`
(repairing the `t = 3, |A_1| = 3, |A_5| = 4` subcase of `arXiv:2008.05311` L1374). -/
lemma prop_ABC_three_four_complete {A B C : Finset V}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C)
    (hA : A.card = 3) (hB : B.card = 4) (hC : C.card = 3 ∨ C.card = 4)
    {x₀ : V} (hx₀ : x₀ ∈ B)
    {F_AB : Finset (Sym2 V)} (hF_AB : F_AB ⊆ crossEdges A B)
    (hF_card : F_AB.card ≤ 2) (hF_inc : ∀ e ∈ F_AB, x₀ ∈ e) :
    ∃ w : Finset V → ℝ≥0,
      IsThreeBlobPacking A B C (crossEdges A B \ F_AB) (crossEdges B C) w := by
  classical
  -- At most 2 vertices of `A` are paired with `x₀` in `F_AB`, so pick `a_free ∈ A` with `s(a_free, x₀) ∉ F_AB`:
  let S_A := A.filter (fun a ↦ s(a, x₀) ∈ F_AB)
  have hSA_sub : S_A ⊆ A.filter (fun a ↦ ∃ e ∈ F_AB, a ∈ e) := by
    intro a ha; rcases mem_filter.mp ha with ⟨haA, haF⟩
    exact mem_filter.mpr ⟨haA, s(a, x₀), haF, by simp⟩
  have hFAB_BA : F_AB ⊆ crossEdges B A := by rwa [crossEdges_comm]
  have hSA_card : S_A.card ≤ 2 :=
    (Finset.card_le_card hSA_sub).trans ((card_hit_le_card_cross hAB.symm hFAB_BA).trans hF_card)
  have hA_sdiff_pos : 0 < (A \ S_A).card := by
    dsimp only [S_A] at hSA_card ⊢
    rw [Finset.card_sdiff_of_subset (filter_subset _ A)]; omega
  obtain ⟨a_free, haf_mem⟩ := Finset.card_pos.mp hA_sdiff_pos
  have haf_A : a_free ∈ A := (mem_sdiff.mp haf_mem).1
  have haf_notF : s(a_free, x₀) ∉ F_AB := fun h ↦
    (mem_sdiff.mp haf_mem).2 (mem_filter.mpr ⟨haf_A, h⟩)
  -- Enumerate `A` putting `a_free` at index `2`, and `B` putting `x₀` at index `0`:
  let eA₀ : Fin 3 ≃ {v : V // v ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])).symm
  let eA : Fin 3 ≃ {v : V // v ∈ A} :=
    (Equiv.swap (2 : Fin 3) (eA₀.symm ⟨a_free, haf_A⟩)).trans eA₀
  have heA2 : (eA 2 : V) = a_free := by
    dsimp only [eA, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (eA₀.apply_symm_apply _)
  let eB₀ : Fin 4 ≃ {v : V // v ∈ B} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])).symm
  let eB : Fin 4 ≃ {v : V // v ∈ B} :=
    (Equiv.swap (0 : Fin 4) (eB₀.symm ⟨x₀, hx₀⟩)).trans eB₀
  have heB0 : (eB 0 : V) = x₀ := by
    dsimp only [eB, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (eB₀.apply_symm_apply _)
  have hallow : ∀ (i : Fin 3) (j : Fin 4),
      (decide (i.val < 2) && (j.val == 0)) = false →
      s((eA i : V), (eB j : V)) ∈ crossEdges A B \ F_AB := by
    intro i j hforb
    refine mem_sdiff.mpr ⟨(mem_crossEdges_iff hAB).mpr (Or.inl ⟨(eA i).2, (eB j).2⟩), fun hF ↦ ?_⟩
    rcases Sym2.mem_iff.mp (hF_inc _ hF) with hxA | hxB
    · exact Finset.disjoint_right.mp hAB hx₀ (hxA ▸ (eA i).2)
    · have hj : j = 0 := eB.injective (Subtype.ext (hxB.symm.trans heB0.symm))
      have hi_ne2 : i ≠ 2 := fun hi2 ↦ by
        rw [hi2, heA2, ← hxB] at hF; exact haf_notF hF
      have hilt : i.val < 2 := by omega
      have hj0 : j.val = 0 := by rw [hj]; rfl
      simp [hilt, hj0] at hforb
  obtain ⟨w_AB, hAB_supp, hAB_intraA, hAB_intraB, hAB_le1⟩ :=
    isCrossHolePacking_of_validTwoBlobTableGen hAB valid_3x4_single_hole eA eB hallow
  let b₀ : V := (eB 0 : V)
  let b₃ : V := (eB 3 : V)
  have hb₀B : b₀ ∈ B := (eB 0).2
  have hb₃B : b₃ ∈ B := (eB 3).2
  have hb03_ne : b₀ ≠ b₃ := fun h ↦ by
    have : (0 : Fin 4) = 3 := eB.injective (Subtype.ext h)
    exact absurd this (by decide)
  have hAB_hole : ∀ e ∈ intraEdges B,
      edgeLoad w_AB e = if e = s(b₀, b₃) then 0 else 1 / 2 := by
    intro e heB_mem
    induction e using Sym2.ind with
    | _ u v =>
      rcases mem_intraEdges_iff.mp heB_mem with ⟨huv, huB, hvB⟩
      let ju := eB.symm ⟨u, huB⟩
      let jv := eB.symm ⟨v, hvB⟩
      have hju_eq : (eB ju : V) = u := congrArg Subtype.val (eB.apply_symm_apply _)
      have hjv_eq : (eB jv : V) = v := congrArg Subtype.val (eB.apply_symm_apply _)
      have hjuv_ne : ju ≠ jv := fun h ↦ huv (by rw [← hju_eq, ← hjv_eq, h])
      rcases lt_or_gt_of_ne hjuv_ne with hlt | hgt
      · have hval := hAB_intraB ju jv hlt
        rw [hju_eq, hjv_eq] at hval; rw [hval]
        have hiff : ((ju.val == 0 && jv.val == 3) = true) ↔ s(u, v) = s(b₀, b₃) := by
          simp only [Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff]
          constructor
          · rintro ⟨h0, h3⟩
            have e0 : ju = 0 := Fin.ext h0
            have e3 : jv = 3 := Fin.ext h3
            left; exact ⟨by rw [← hju_eq, e0], by rw [← hjv_eq, e3]⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · have e0 : ju = 0 := eB.injective (Subtype.ext hju_eq)
              have e3 : jv = 3 := eB.injective (Subtype.ext hjv_eq)
              exact ⟨by rw [e0]; rfl, by rw [e3]; rfl⟩
            · have e3 : ju = 3 := eB.injective (Subtype.ext hju_eq)
              have e0 : jv = 0 := eB.injective (Subtype.ext hjv_eq)
              rw [e3, e0] at hlt; exact False.elim ( absurd hlt (by decide))
        by_cases hhole : (ju.val == 0 && jv.val == 3) = true
        · simp [hhole, hiff.mp hhole]
        · have hne_e : s(u, v) ≠ s(b₀, b₃) := fun h ↦ hhole (hiff.mpr h)
          simp [hhole, hne_e]
      · rw [Sym2.eq_swap]
        have hval := hAB_intraB jv ju hgt
        rw [hjv_eq, hju_eq] at hval; rw [hval]
        have hiff : ((jv.val == 0 && ju.val == 3) = true) ↔ s(v, u) = s(b₀, b₃) := by
          simp only [Bool.and_eq_true, beq_iff_eq, Sym2.eq_iff]
          constructor
          · rintro ⟨h0, h3⟩
            have e0 : jv = 0 := Fin.ext h0
            have e3 : ju = 3 := Fin.ext h3
            left; exact ⟨by rw [← hjv_eq, e0], by rw [← hju_eq, e3]⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · have e0 : jv = 0 := eB.injective (Subtype.ext hjv_eq)
              have e3 : ju = 3 := eB.injective (Subtype.ext hju_eq)
              exact ⟨by rw [e0]; rfl, by rw [e3]; rfl⟩
            · have e3 : jv = 3 := eB.injective (Subtype.ext hjv_eq)
              have e0 : ju = 0 := eB.injective (Subtype.ext hju_eq)
              rw [e3, e0] at hgt; exact False.elim (absurd hgt (by decide))
        by_cases hhole : (jv.val == 0 && ju.val == 3) = true
        · simp [hhole, hiff.mp hhole]
        · have hne_e : s(v, u) ≠ s(b₀, b₃) := fun h ↦ hhole (hiff.mpr h)
          simp [hhole, hne_e]
  -- Pick any `c_star ∈ C` (`3 ≤ C.card`) and complete the single hole `s(b₀, b₃)` via `prop_AB_matching`:
  obtain ⟨c_star, hc_star⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have hcb₀ : c_star ≠ b₀ := (Finset.disjoint_left.mp hBC hb₀B |> fun h eq ↦ h (eq ▸ hc_star))
  have hcb₃ : c_star ≠ b₃ := (Finset.disjoint_left.mp hBC hb₃B |> fun h eq ↦ h (eq ▸ hc_star))
  obtain ⟨w₀, hw₀⟩ := prop_AB_matching hBC (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (F := {s(b₀, c_star)})
    (singleton_subset_iff.mpr ((mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)))
    (isEdgeMatching_singleton _)
  obtain ⟨w₁, hw₁⟩ := prop_AB_matching hBC (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (F := {s(b₃, c_star)})
    (singleton_subset_iff.mpr ((mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₃B, hc_star⟩)))
    (isEdgeMatching_singleton _)
  let T_star : Finset V := {c_star, b₀, b₃}
  have hT_edges : triangleEdges T_star = {s(c_star, b₀), s(c_star, b₃), s(b₀, b₃)} :=
    triangleEdges_triple hcb₀ hcb₃ hb03_ne
  have hT_card : T_star.card = 3 := by
    dsimp only [T_star]
    rw [card_insert_of_notMem (by simp [hcb₀, hcb₃]), card_pair hb03_ne]
  let w (T : Finset V) : ℝ≥0 :=
    w_AB T + (1 / 2 : ℝ≥0) * w₀ T + (1 / 2 : ℝ≥0) * w₁ T +
      if T = T_star then (1 / 2 : ℝ≥0) else 0
  have hload_w : ∀ e : Sym2 V,
      edgeLoad w e = edgeLoad w_AB e + (1 / 2 : ℝ≥0) * edgeLoad w₀ e +
        (1 / 2 : ℝ≥0) * edgeLoad w₁ e +
        if e ∈ triangleEdges T_star then (1 / 2 : ℝ≥0) else 0 := by
    intro e; unfold edgeLoad w
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter]
    have hite : ∀ T : Finset V,
        (if e ∈ triangleEdges T then if T = T_star then (1 / 2 : ℝ≥0) else 0 else 0) =
        if T = T_star then (if e ∈ triangleEdges T_star then (1 / 2 : ℝ≥0) else 0) else 0 := by
      intro T; by_cases hT : T = T_star <;> simp [hT]
    simp_rw [hite]; simp
  have hAB_out_BC : ∀ e ∈ intraEdges C ∪ crossEdges B C, edgeLoad w_AB e = 0 := by
    intro e he; unfold edgeLoad; refine Finset.sum_eq_zero fun T hTf ↦ ?_
    by_contra hne
    have hm := (hAB_supp T hne).2.2.2 e (mem_filter.mp hTf).2
    simp only [mem_union] at he hm
    rcases he with heC | heBC <;> rcases hm with (heA | heB') | hE1
    · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
    · exact Finset.disjoint_left.mp (disjoint_intraEdges hBC) heB' heC
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC (sdiff_subset hE1)
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA heBC
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) heB' heBC
    · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) (sdiff_subset hE1) heBC
  have hw0_out_AB : ∀ e ∈ intraEdges A ∪ crossEdges A B, edgeLoad w₀ e = 0 := by
    intro e he; refine hw₀.edgeLoad_outside_eq_zero fun hm ↦ ?_
    simp only [mem_union] at he hm
    rcases he with heA | heAB <;> rcases hm with (heB' | heC) | hE2
    · exact Finset.disjoint_left.mp (disjoint_intraEdges hAB) heA heB'
    · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA (sdiff_subset hE2)
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hAB) heB' heAB
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC heAB
    · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) heAB (sdiff_subset hE2)
  have hw1_out_AB : ∀ e ∈ intraEdges A ∪ crossEdges A B, edgeLoad w₁ e = 0 := by
    intro e he; refine hw₁.edgeLoad_outside_eq_zero fun hm ↦ ?_
    simp only [mem_union] at he hm
    rcases he with heA | heAB <;> rcases hm with (heB' | heC) | hE2
    · exact Finset.disjoint_left.mp (disjoint_intraEdges hAB) heA heB'
    · exact Finset.disjoint_left.mp (disjoint_intraEdges hAC) heA heC
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA (sdiff_subset hE2)
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hAB) heB' heAB
    · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAC.symm hBC.symm) heC heAB
    · exact Finset.disjoint_left.mp (disjoint_crossEdges_of_disjoint_left hAB hAB hAC) heAB (sdiff_subset hE2)
  have hT_star_edges_in : ∀ e ∈ triangleEdges T_star,
      e ∈ intraEdges B ∪ intraEdges C ∪ crossEdges B C := by
    rw [hT_edges]; intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [Sym2.eq_swap]; exact mem_union_right _ ((mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩))
    · rw [Sym2.eq_swap]; exact mem_union_right _ ((mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₃B, hc_star⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_intraEdges_iff.mpr ⟨hb03_ne, hb₀B, hb₃B⟩))
  refine ⟨w, fun T hne ↦ ?_, fun e he ↦ ?_, fun e heB_mem ↦ ?_, fun e ↦ ?_⟩
  · by_cases h1 : w_AB T ≠ 0
    · obtain ⟨hc, hs, hcr, hed⟩ := hAB_supp T h1
      exact ⟨hc, Or.inl ⟨hs, hcr, hed⟩⟩
    · simp only [not_not] at h1
      by_cases h2 : w₀ T ≠ 0
      · obtain ⟨hc, hs, hcr, hed⟩ := (hw₀.mono sdiff_subset).1 T h2
        exact ⟨hc, Or.inr ⟨hs, hcr, hed⟩⟩
      · simp only [not_not] at h2
        by_cases h3 : w₁ T ≠ 0
        · obtain ⟨hc, hs, hcr, hed⟩ := (hw₁.mono sdiff_subset).1 T h3
          exact ⟨hc, Or.inr ⟨hs, hcr, hed⟩⟩
        · simp only [not_not] at h3
          have hT : T = T_star := by by_contra hneT; simp [w, h1, h2, h3, hneT] at hne
          subst hT
          refine ⟨hT_card, Or.inr ⟨?_,
            ⟨⟨b₀, mem_inter.mpr ⟨by simp [T_star], hb₀B⟩⟩,
             ⟨c_star, mem_inter.mpr ⟨by simp [T_star], hc_star⟩⟩⟩,
            hT_star_edges_in⟩⟩
          intro z hz; simp only [T_star, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_union_right _ hc_star
          · exact mem_union_left _ hb₀B
          · exact mem_union_left _ hb₃B
  · rw [hload_w]
    rcases mem_union.mp he with heA | heC
    · have hnotT : e ∉ triangleEdges T_star := by
        rw [hT_edges]; simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA ?_,
          fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges hAB hAC) heA ?_,
          fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges hAB) heA
            (h ▸ mem_intraEdges_iff.mpr ⟨hb03_ne, hb₀B, hb₃B⟩)⟩
        · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
        · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₃B, hc_star⟩)
      rw [hAB_intraA e heA, hw0_out_AB e (mem_union_left _ heA), hw1_out_AB e (mem_union_left _ heA)]
      simp only [hnotT, ↓reduceIte]; norm_num
    · have hnotT : e ∉ triangleEdges T_star := by
        rw [hT_edges]; simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) heC ?_,
          fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) heC ?_,
          fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges hBC)
            (h ▸ mem_intraEdges_iff.mpr ⟨hb03_ne, hb₀B, hb₃B⟩) heC⟩
        · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
        · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₃B, hc_star⟩)
      rw [hAB_out_BC e (mem_union_left _ heC), hw₀.2.1 e (mem_union_right _ heC),
        hw₁.2.1 e (mem_union_right _ heC)]
      simp only [hnotT, ↓reduceIte]; norm_num
  · rw [hload_w, hAB_hole e heB_mem, hw₀.2.1 e (mem_union_left _ heB_mem),
      hw₁.2.1 e (mem_union_left _ heB_mem)]
    by_cases he03 : e = s(b₀, b₃)
    · subst he03
      have hmemT : s(b₀, b₃) ∈ triangleEdges T_star := by rw [hT_edges]; simp
      simp only [↓reduceIte, hmemT]; norm_num
    · have hnotT : e ∉ triangleEdges T_star := by
        rw [hT_edges]; simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) heB_mem ?_,
          fun h ↦ Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) heB_mem ?_,
          he03⟩
        · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
        · rw [h, Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₃B, hc_star⟩)
      simp only [he03, ↓reduceIte, hnotT]; norm_num
  · rw [hload_w]
    by_cases heT : e ∈ triangleEdges T_star
    · rw [hT_edges] at heT; simp only [mem_insert, mem_singleton] at heT
      rcases heT with rfl | rfl | rfl
      · have he_cr : s(c_star, b₀) ∈ crossEdges B C := by
          rw [Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₀B, hc_star⟩)
        have hw0_z : edgeLoad w₀ s(c_star, b₀) = 0 := by
          refine hw₀.edgeLoad_outside_eq_zero fun hm ↦ ?_
          simp only [mem_union] at hm
          rcases hm with (hB' | hC') | hE
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) hB' he_cr
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) hC' he_cr
          · exact (mem_sdiff.mp hE).2 (by rw [Sym2.eq_swap]; exact mem_singleton_self _)
        have hmemT : s(c_star, b₀) ∈ triangleEdges T_star := by rw [hT_edges]; simp
        rw [hAB_out_BC _ (mem_union_right _ he_cr), hw0_z]
        simp only [hmemT, ↓reduceIte]
        have hle1 := hw₁.2.2 s(c_star, b₀)
        rw [← NNReal.coe_le_coe] at hle1 ⊢; push_cast at hle1 ⊢; linarith
      · have he_cr : s(c_star, b₃) ∈ crossEdges B C := by
          rw [Sym2.eq_swap]; exact (mem_crossEdges_iff hBC).mpr (Or.inl ⟨hb₃B, hc_star⟩)
        have hw1_z : edgeLoad w₁ s(c_star, b₃) = 0 := by
          refine hw₁.edgeLoad_outside_eq_zero fun hm ↦ ?_
          simp only [mem_union] at hm
          rcases hm with (hB' | hC') | hE
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_left hBC) hB' he_cr
          · exact Finset.disjoint_left.mp (disjoint_intraEdges_crossEdges_self_right hBC) hC' he_cr
          · exact (mem_sdiff.mp hE).2 (by rw [Sym2.eq_swap]; exact mem_singleton_self _)
        have hmemT : s(c_star, b₃) ∈ triangleEdges T_star := by rw [hT_edges]; simp
        rw [hAB_out_BC _ (mem_union_right _ he_cr), hw1_z]
        simp only [hmemT, ↓reduceIte]
        have hle0 := hw₀.2.2 s(c_star, b₃)
        rw [← NNReal.coe_le_coe] at hle0 ⊢; push_cast at hle0 ⊢; linarith
      · have hb03_in : s(b₀, b₃) ∈ intraEdges B := mem_intraEdges_iff.mpr ⟨hb03_ne, hb₀B, hb₃B⟩
        have hmemT : s(b₀, b₃) ∈ triangleEdges T_star := by rw [hT_edges]; simp
        rw [hAB_hole _ hb03_in, hw₀.2.1 _ (mem_union_left _ hb03_in),
          hw₁.2.1 _ (mem_union_left _ hb03_in)]
        simp only [↓reduceIte, hmemT]; norm_num
    · simp only [heT, ↓reduceIte, add_zero]
      by_cases heAB_side : e ∈ intraEdges A ∪ crossEdges A B
      · rw [hw0_out_AB e heAB_side, hw1_out_AB e heAB_side]
        simp only [mul_zero, add_zero]; exact hAB_le1 e
      · by_cases heB_in : e ∈ intraEdges B
        · have he_ne : e ≠ s(b₀, b₃) := fun h ↦ heT (by rw [h, hT_edges]; simp)
          rw [hAB_hole e heB_in, hw₀.2.1 e (mem_union_left _ heB_in),
            hw₁.2.1 e (mem_union_left _ heB_in)]
          simp only [he_ne, ↓reduceIte]; norm_num
        · have hAB_z : edgeLoad w_AB e = 0 := by
            unfold edgeLoad; refine Finset.sum_eq_zero fun T hTf ↦ ?_
            by_contra hne
            have hm := (hAB_supp T hne).2.2.2 e (mem_filter.mp hTf).2
            simp only [mem_union] at hm
            rcases hm with (heA | heB') | hE1
            · exact heAB_side (mem_union_left _ heA)
            · exact heB_in heB'
            · exact heAB_side (mem_union_right _ (sdiff_subset hE1))
          rw [hAB_z, zero_add]
          have h0 := hw₀.2.2 e; have h1 := hw₁.2.2 e
          rw [← NNReal.coe_le_coe] at h0 h1 ⊢; push_cast at h0 h1 ⊢; linarith

/-- Dihedral reflection `k ↦ -k` of `IsSubStrictOneFlip G u A x₀ y₀`, swapping `(x₀, y₀) ↦ (y₀, x₀)`
and `(A 4, A 1) ↦ (A 1, A 4)` while preserving `blobMultiset` and `∑ ((A i).card).choose 2`! -/
lemma IsSubStrictOneFlip.refl {G : SimpleGraph V} {u x₀ y₀ : V} {A : Fin 5 → Finset V}
    (hsub : IsSubStrictOneFlip G u A x₀ y₀) :
    IsSubStrictOneFlip G u (fun k ↦ A (-k)) y₀ x₀ := by
  refine ⟨⟨fun k ↦ hsub.1.1 (-k), fun k ↦ hsub.1.2.1 (-k),
      fun i j hij ↦ hsub.1.2.2.1 (-i) (-j) ((Equiv.neg (Fin 5)).injective.ne hij), ?_⟩,
    by show y₀ ∈ A 1; exact hsub.2.2.1,
    by show x₀ ∈ A 4; exact hsub.2.1,
    hsub.2.2.2.1.symm,
    fun i j h14 x hx y hy ↦ hsub.2.2.2.2.1 (-i) (-j)
      (by clear * - h14; revert i j h14; decide) x hx y hy,
    fun i j h23 x hx y hy hne ↦ hsub.2.2.2.2.2 (-i) (-j)
      (by clear * - h23; revert i j h23; decide) x hx y hy
      (by rwa [Sym2.eq_swap (a := x₀)])⟩
  rw [← hsub.1.2.2.2]
  ext z; simp only [mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩

lemma extendPart_refl {u : V} {A : Fin 5 → Finset V} (hA : IsSubPartition u A) (i₀ : Fin 5) :
    extendPart (fun k ↦ A (-k)) i₀ = fun v ↦ - extendPart A (-i₀) v := by
  funext v
  by_cases hvu : v = u
  · subst hvu
    have hA' : IsSubPartition v (fun k ↦ A (-k)) :=
      ⟨fun k ↦ hA.1 (-k), fun k ↦ hA.2.1 (-k),
       fun i j hij ↦ hA.2.2.1 (-i) (-j) ((Equiv.neg (Fin 5)).injective.ne hij),
       by rw [← hA.2.2.2]; ext z; simp only [mem_biUnion, mem_univ, true_and]
          exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩⟩
    rw [extendPart_apex hA' i₀, extendPart_apex hA (-i₀), neg_neg]
  · obtain ⟨k, _, hvk⟩ := mem_biUnion.mp (hA.2.2.2.symm ▸ mem_erase.mpr ⟨hvu, mem_univ v⟩)
    have hA' : IsSubPartition u (fun j ↦ A (-j)) :=
      ⟨fun j ↦ hA.1 (-j), fun j ↦ hA.2.1 (-j),
       fun i j hij ↦ hA.2.2.1 (-i) (-j) ((Equiv.neg (Fin 5)).injective.ne hij),
       by rw [← hA.2.2.2]; ext z; simp only [mem_biUnion, mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨-j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨-j, by simpa using hj⟩⟩⟩
    have hvk' : v ∈ (fun j ↦ A (-j)) (-k) := by simpa using hvk
    rw [extendPart_of_mem hA' i₀ hvk', extendPart_of_mem hA (-i₀) hvk]

/-- Master `T_base + P_u` gluing engine for `lem_pentagon_balanced_mistake`: combines the base red
triangle `T_base = {x₀, y₀, z₀}` (`z₀ ∈ A 0`) with `t + 1` `{u}`-disjoint apex triangles `P_u`
into `fpack G ≥ 3 * ∑ ((A i).card).choose 2 + 3 * (t + 2)`! -/
lemma fpack_of_base_and_apex_packing {G : SimpleGraph V} {u x₀ y₀ z₀ : V} {A : Fin 5 → Finset V}
    (hsub : IsSubStrictOneFlip G u A x₀ y₀)
    {t : ℕ} (ht : t = 3 ∨ t = 4)
    (hbal : ∀ i : Fin 5, t ≤ (A i).card ∧ (A i).card ≤ t + 1)
    (hz₀ : z₀ ∈ A 0)
    {P_u : Finset (Finset V)}
    (hPu_card : P_u.card = t + 1)
    (hPu_prop : ∀ T ∈ P_u, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      ∀ i : Fin 5, (T ∩ A i).card ≤ 1)
    (hPu_int : ∀ T₁ ∈ P_u, ∀ T₂ ∈ P_u, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u})
    (h41 : (∀ e ∈ crossEdges (A 4) (A 1) ∩ P_u.biUnion triangleEdges, x₀ ∉ e ∧ y₀ ∉ e) ∨
      (s(x₀, y₀) ∉ crossEdges (A 4) (A 1) ∩ P_u.biUnion triangleEdges ∧
        (crossEdges (A 4) (A 1) ∩ P_u.biUnion triangleEdges).card ≤ 1 ∧
        (A 1).card = t ∧
        ∀ e ∈ crossEdges (A 4) (A 1) ∩ P_u.biUnion triangleEdges, y₀ ∈ e))
    (h01 : (∀ e ∈ crossEdges (A 0) (A 1) ∩ P_u.biUnion triangleEdges, z₀ ∉ e ∧ y₀ ∉ e) ∨
      (s(z₀, y₀) ∉ crossEdges (A 0) (A 1) ∩ P_u.biUnion triangleEdges ∧
        (crossEdges (A 0) (A 1) ∩ P_u.biUnion triangleEdges).card ≤ 1 ∧
        (A 0).card = t ∧
        ∀ e ∈ crossEdges (A 0) (A 1) ∩ P_u.biUnion triangleEdges, z₀ ∈ e))
    (h04 : (∀ e ∈ crossEdges (A 0) (A 4) ∩ P_u.biUnion triangleEdges, z₀ ∉ e ∧ x₀ ∉ e) ∨
      (s(z₀, x₀) ∉ crossEdges (A 0) (A 4) ∩ P_u.biUnion triangleEdges ∧
        (crossEdges (A 0) (A 4) ∩ P_u.biUnion triangleEdges).card ≤ 1 ∧
        (((A 0).card = t ∧ ∀ e ∈ crossEdges (A 0) (A 4) ∩ P_u.biUnion triangleEdges, z₀ ∈ e) ∨
         ((∀ e ∈ crossEdges (A 0) (A 4) ∩ P_u.biUnion triangleEdges, x₀ ∈ e) ∧
           crossEdges (A 3) (A 4) ∩ P_u.biUnion triangleEdges = ∅)))) :
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
  classical
  have hx₀ : x₀ ∈ A 4 := hsub.2.1
  have hy₀ : y₀ ∈ A 1 := hsub.2.2.1
  have hxy_adj : G.Adj x₀ y₀ := hsub.2.2.2.1
  have hzx_adj : G.Adj z₀ x₀ := hsub.2.2.2.2.1 0 4 (Or.inr (by decide)) z₀ hz₀ x₀ hx₀
  have hzy_adj : G.Adj z₀ y₀ := hsub.2.2.2.2.1 0 1 (Or.inl (by decide)) z₀ hz₀ y₀ hy₀
  let T_base : Finset V := {z₀, x₀, y₀}
  have hTbase_clq : G.IsNClique 3 T_base :=
    is3Clique_iff.mpr ⟨z₀, x₀, y₀, hzx_adj, hzy_adj, hxy_adj, rfl⟩
  have hTbase_edges : triangleEdges T_base = {s(z₀, x₀), s(z₀, y₀), s(x₀, y₀)} :=
    triangleEdges_triple (G.ne_of_adj hzx_adj) (G.ne_of_adj hzy_adj) (G.ne_of_adj hxy_adj)
  have hu_not_base : u ∉ T_base := by
    intro hu; simp only [T_base, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hsub.1.2.1 0 hz₀
    · exact hsub.1.2.1 4 hx₀
    · exact hsub.1.2.1 1 hy₀
  have hTbase_notMem : T_base ∉ P_u := fun hm ↦ hu_not_base (hPu_prop T_base hm).1
  have hTbase_capA : ∀ i : Fin 5, (T_base ∩ A i).card ≤ 1 := by
    intro i; refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rcases mem_inter.mp ha with ⟨haT, hai⟩
    rcases mem_inter.mp hb with ⟨hbT, hbi⟩
    simp only [T_base, mem_insert, mem_singleton] at haT hbT
    have hac : (a = z₀ ∧ i = 0) ∨ (a = x₀ ∧ i = 4) ∨ (a = y₀ ∧ i = 1) := by
      rcases haT with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 i (Ne.symm h)) hz₀ hai⟩
      · exact Or.inr (Or.inl ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 i (Ne.symm h)) hx₀ hai⟩)
      · exact Or.inr (Or.inr ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 i (Ne.symm h)) hy₀ hai⟩)
    have hbc : (b = z₀ ∧ i = 0) ∨ (b = x₀ ∧ i = 4) ∨ (b = y₀ ∧ i = 1) := by
      rcases hbT with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 i (Ne.symm h)) hz₀ hbi⟩
      · exact Or.inr (Or.inl ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 i (Ne.symm h)) hx₀ hbi⟩)
      · exact Or.inr (Or.inr ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 i (Ne.symm h)) hy₀ hbi⟩)
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hbc with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    all_goals first | rfl | exact absurd h (by decide)
  let E_u := P_u.biUnion triangleEdges
  have hxy_cr : s(x₀, y₀) ∈ crossEdges (A 4) (A 1) :=
    (mem_crossEdges_iff (hsub.1.2.2.1 4 1 (by decide))).mpr (Or.inl ⟨hx₀, hy₀⟩)
  have hzy_cr : s(z₀, y₀) ∈ crossEdges (A 0) (A 1) :=
    (mem_crossEdges_iff (hsub.1.2.2.1 0 1 (by decide))).mpr (Or.inl ⟨hz₀, hy₀⟩)
  have hzx_cr : s(z₀, x₀) ∈ crossEdges (A 0) (A 4) :=
    (mem_crossEdges_iff (hsub.1.2.2.1 0 4 (by decide))).mpr (Or.inl ⟨hz₀, hx₀⟩)
  have hxy_notEu : s(x₀, y₀) ∉ E_u := by
    intro hm; rcases h41 with h | ⟨hnot, _⟩
    · exact (h _ (mem_inter.mpr ⟨hxy_cr, hm⟩)).1 (by simp)
    · exact hnot (mem_inter.mpr ⟨hxy_cr, hm⟩)
  have hzy_notEu : s(z₀, y₀) ∉ E_u := by
    intro hm; rcases h01 with h | ⟨hnot, _⟩
    · exact (h _ (mem_inter.mpr ⟨hzy_cr, hm⟩)).1 (by simp)
    · exact hnot (mem_inter.mpr ⟨hzy_cr, hm⟩)
  have hzx_notEu : s(z₀, x₀) ∉ E_u := by
    intro hm; rcases h04 with h | ⟨hnot, _⟩
    · exact (h _ (mem_inter.mpr ⟨hzx_cr, hm⟩)).1 (by simp)
    · exact hnot (mem_inter.mpr ⟨hzx_cr, hm⟩)
  have hbase_disj_Pu : ∀ T ∈ P_u, Disjoint (triangleEdges T_base) (triangleEdges T) := by
    intro T hT; rw [hTbase_edges, Finset.disjoint_left]
    intro e heB heT; simp only [mem_insert, mem_singleton] at heB
    have heEu : e ∈ E_u := mem_biUnion.mpr ⟨T, hT, heT⟩
    rcases heB with rfl | rfl | rfl
    · exact hzx_notEu heEu
    · exact hzy_notEu heEu
    · exact hxy_notEu heEu
  let P := insert T_base P_u
  have hP_card : P.card = t + 2 := by rw [card_insert_of_notMem hTbase_notMem, hPu_card]
  have hPu_edisj : ∀ T₁ ∈ P_u, ∀ T₂ ∈ P_u, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂) :=
    fun T₁ h1 T₂ h2 hne ↦ disjoint_triangleEdges_of_inter_le_one
      ((Finset.card_le_card (hPu_int T₁ h1 T₂ h2 hne)).trans (le_of_eq (card_singleton u)))
  have hP_edisj : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂) := by
    intro T₁ h1 T₂ h2 hne
    rcases mem_insert.mp h1 with rfl | h1u <;> rcases mem_insert.mp h2 with rfl | h2u
    · exact False.elim (hne rfl)
    · exact hbase_disj_Pu T₂ h2u
    · exact (hbase_disj_Pu T₁ h1u).symm
    · exact hPu_edisj T₁ h1u T₂ h2u hne
  let P_R := P.filter (fun T ↦ G.IsNClique 3 T)
  let P_B := P.filter (fun T ↦ Gᶜ.IsNClique 3 T)
  have hP_mono : ∀ T ∈ P, (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧ ∀ i : Fin 5, (T ∩ A i).card ≤ 1 := by
    intro T hT; rcases mem_insert.mp hT with rfl | hTu
    · exact ⟨Or.inl hTbase_clq, hTbase_capA⟩
    · exact ⟨(hPu_prop T hTu).2.1, (hPu_prop T hTu).2.2⟩
  have hPRB_union : P_R ∪ P_B = P := by
    ext T; simp only [P_R, P_B, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hT ↦ (hP_mono T hT).1.elim (fun h ↦ Or.inl ⟨hT, h⟩) (fun h ↦ Or.inr ⟨hT, h⟩)⟩
  have hPRB_disj : Disjoint P_R P_B := by
    rw [Finset.disjoint_left]; intro T hR hB
    obtain ⟨a, b, _, hab, _, _, rfl⟩ := is3Clique_iff.mp (mem_filter.mp hR).2
    exact ((compl_adj G a b).mp ((mem_filter.mp hB).2.1 (by simp) (by simp) (G.ne_of_adj hab))).2 hab
  have hPRB_card : P_R.card + P_B.card = P.card := by
    rw [← card_union_of_disjoint hPRB_disj, hPRB_union]
  let E_used := (P_R ∪ P_B).biUnion triangleEdges
  have hE_used_eq : E_used = triangleEdges T_base ∪ E_u := by
    dsimp only [E_used]; rw [hPRB_union]; exact biUnion_insert
  have hxy_in_used : s(x₀, y₀) ∈ E_used := by
    rw [hE_used_eq, hTbase_edges]; simp
  have hmatch_Eu : ∀ {a b : Fin 5} (hab : a ≠ b), IsEdgeMatching (crossEdges (A a) (A b) ∩ E_u) := by
    intro a b hab
    have hm := isEdgeMatching_of_apex_triangles
      (fun T hT ↦ (hPu_prop T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
      (fun T hT ↦ (hPu_prop T hT).1) hPu_edisj
    refine hm.mono fun e he ↦ ?_
    rcases mem_inter.mp he with ⟨hec, heu⟩
    refine mem_filter.mpr ⟨heu, fun hu_in ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases Sym2.mem_iff.mp hu_in with rfl | rfl
      · exact hsub.1.2.1 a hx
      · exact hsub.1.2.1 b hy
      · exact hsub.1.2.1 b hx
      · exact hsub.1.2.1 a hy
  -- Helper characterizing `crossEdges (A a) (A b) ∩ triangleEdges T_base`:
  have hbase_inter_pair : ∀ {a b : Fin 5} (hab : a ≠ b),
      ((a = 4 ∧ b = 1 ∨ a = 1 ∧ b = 4) ∧ crossEdges (A a) (A b) ∩ triangleEdges T_base = {s(x₀, y₀)}) ∨
      ((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ crossEdges (A a) (A b) ∩ triangleEdges T_base = {s(z₀, y₀)}) ∨
      ((a = 0 ∧ b = 4 ∨ a = 4 ∧ b = 0) ∧ crossEdges (A a) (A b) ∩ triangleEdges T_base = {s(z₀, x₀)}) ∨
      crossEdges (A a) (A b) ∩ triangleEdges T_base = ∅ := by
    intro a b hab
    have hnot_cr : ∀ {p q : V} {ip iq : Fin 5},
        p ∈ A ip → q ∈ A iq → ¬ ((ip = a ∧ iq = b) ∨ (ip = b ∧ iq = a)) →
        s(p, q) ∉ crossEdges (A a) (A b) := by
      intro p q ip iq hp hq hnot hcr
      rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hcr with ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩
      · apply hnot; left
        exact ⟨by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 ip a h) hp hpa,
               by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 iq b h) hq hqb⟩
      · apply hnot; right
        exact ⟨by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 ip b h) hp hpb,
               by by_contra h; exact Finset.disjoint_left.mp (hsub.1.2.2.1 iq a h) hq hqa⟩
    rcases fin5_not_mem_014 a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | houtside
    · left; refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      ext e; simp only [hTbase_edges, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hc, rfl | rfl | rfl⟩
        · exact False.elim (hnot_cr hz₀ hx₀ (by decide) hc)
        · exact False.elim (hnot_cr hz₀ hy₀ (by decide) hc)
        · rfl
      · rintro rfl; exact ⟨hxy_cr, Or.inr (Or.inr rfl)⟩
    · left; refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
      ext e; simp only [hTbase_edges, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hc, rfl | rfl | rfl⟩
        · exact False.elim (hnot_cr hz₀ hx₀ (by decide) hc)
        · exact False.elim (hnot_cr hz₀ hy₀ (by decide) hc)
        · rfl
      · rintro rfl; exact ⟨crossEdges_comm (A 4) (A 1) ▸ hxy_cr, Or.inr (Or.inr rfl)⟩
    · right; left; refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      ext e; simp only [hTbase_edges, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hc, rfl | rfl | rfl⟩
        · exact False.elim (hnot_cr hz₀ hx₀ (by decide) hc)
        · rfl
        · exact False.elim (hnot_cr hx₀ hy₀ (by decide) hc)
      · rintro rfl; exact ⟨hzy_cr, Or.inr (Or.inl rfl)⟩
    · right; left; refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
      ext e; simp only [hTbase_edges, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hc, rfl | rfl | rfl⟩
        · exact False.elim (hnot_cr hz₀ hx₀ (by decide) hc)
        · rfl
        · exact False.elim (hnot_cr hx₀ hy₀ (by decide) hc)
      · rintro rfl; exact ⟨crossEdges_comm (A 0) (A 1) ▸ hzy_cr, Or.inr (Or.inl rfl)⟩
    · right; right; left; refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      ext e; simp only [hTbase_edges, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hc, rfl | rfl | rfl⟩
        · rfl
        · exact False.elim (hnot_cr hz₀ hy₀ (by decide) hc)
        · exact False.elim (hnot_cr hx₀ hy₀ (by decide) hc)
      · rintro rfl; exact ⟨hzx_cr, Or.inl rfl⟩
    · right; right; left; refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
      ext e; simp only [hTbase_edges, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hc, rfl | rfl | rfl⟩
        · rfl
        · exact False.elim (hnot_cr hz₀ hy₀ (by decide) hc)
        · exact False.elim (hnot_cr hx₀ hy₀ (by decide) hc)
      · rintro rfl; exact ⟨crossEdges_comm (A 0) (A 4) ▸ hzx_cr, Or.inl rfl⟩
    · right; right; right
      ext e; simp only [hTbase_edges, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      intro hc he
      rcases he with rfl | rfl | rfl
      · exact hnot_cr hz₀ hx₀ (by rcases houtside with h | h <;> { simp at h; omega }) hc
      · exact hnot_cr hz₀ hy₀ (by rcases houtside with h | h <;> { simp at h; omega }) hc
      · exact hnot_cr hx₀ hy₀ (by rcases houtside with h | h <;> { simp at h; omega }) hc
  have hmatch_insert : ∀ {F : Finset (Sym2 V)} {p q : V},
      IsEdgeMatching F → (∀ e ∈ F, p ∉ e ∧ q ∉ e) → IsEdgeMatching (insert s(p, q) F) := by
    intro F p q hFm hfree e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
    rcases mem_insert.mp h1 with rfl | h1F <;> rcases mem_insert.mp h2 with rfl | h2F
    · exact hne rfl
    · rcases Sym2.mem_iff.mp hv1 with rfl | rfl
      · exact (hfree e₂ h2F).1 hv2
      · exact (hfree e₂ h2F).2 hv2
    · rcases Sym2.mem_iff.mp hv2 with rfl | rfl
      · exact (hfree e₁ h1F).1 hv1
      · exact (hfree e₁ h1F).2 hv1
    · exact hFm e₁ h1F e₂ h2F hne v ⟨hv1, hv2⟩
  have hge3 : ∀ i : Fin 5, 3 ≤ (A i).card := fun i ↦ by have := (hbal i).1; omega
  have hle6 : ∀ i : Fin 5, (A i).card ≤ 6 := fun i ↦ by have := (hbal i).2; omega
  have hdiff1 : ∀ i j : Fin 5, (A i).card ≤ (A j).card + 1 := fun i j ↦ by
    have := (hbal i).2; have := (hbal j).1; omega
  have ht4 : t ≤ 4 := by omega
  let E_R (i : Fin 5) := crossEdges (A i) (A (i + 1)) \ (crossEdges (A i) (A (i + 1)) ∩ E_used)
  let E_B (j : Fin 5) := crossEdges (A (2 * j)) (A (2 * (j + 1))) \
    (crossEdges (A (2 * j)) (A (2 * (j + 1))) ∩ E_used)
  -- Helper building `IsCrossHalfPacking` on any pair `(a, b)` EXCEPT when `{a, b} = {0, 4}` is in the `3×4` 3-blob subcase:
  have hpair_pack : ∀ (a b : Fin 5) (hab : a ≠ b),
      (¬ ((a = 0 ∧ b = 4 ∨ a = 4 ∧ b = 0) ∧ (A 0).card = 3 ∧ (A 4).card = 4)) →
      ∃ w, IsCrossHalfPacking (A a) (A b)
        (crossEdges (A a) (A b) \ (crossEdges (A a) (A b) ∩ E_used)) w := by
    intro a b hab hnot34
    have hsplit_F : crossEdges (A a) (A b) ∩ E_used =
        (crossEdges (A a) (A b) ∩ triangleEdges T_base) ∪ (crossEdges (A a) (A b) ∩ E_u) := by
      rw [hE_used_eq, inter_union_distrib_left]
    rcases hbase_inter_pair hab with ⟨h41_ab, hEq⟩ | ⟨h01_ab, hEq⟩ | ⟨h04_ab, hEq⟩ | hEq
    · rw [hsplit_F, hEq, singleton_union]
      rcases h41 with hfree | ⟨_, hle1, h1_t, hinc⟩
      · refine prop_AB_matching (hsub.1.2.2.1 a b hab) (hge3 a) (hge3 b) (hle6 a) (hle6 b)
          (hdiff1 a b) (hdiff1 b a) (insert_subset_iff.mpr ⟨?_, inter_subset_left⟩)
          (hmatch_insert (hmatch_Eu hab) fun e he ↦ ?_)
        · rcases h41_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy_cr
          · rw [crossEdges_comm]; exact hxy_cr
        · rcases h41_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hfree e he
          · rw [crossEdges_comm] at he; exact hfree e he
      · rcases h41_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hF_le2 : (insert s(x₀, y₀) (crossEdges (A 4) (A 1) ∩ E_u)).card ≤ 2 :=
            (card_insert_le _ _).trans (by dsimp only [E_u]; omega)
          have hsub_14 : insert s(x₀, y₀) (crossEdges (A 4) (A 1) ∩ E_u) ⊆ crossEdges (A 1) (A 4) := by
            rw [crossEdges_comm (A 1) (A 4)]; exact insert_subset_iff.mpr ⟨hxy_cr, inter_subset_left⟩
          obtain ⟨w, hw⟩ := prop_AB_two_edges (hsub.1.2.2.1 1 4 (by decide)) (hge3 1)
            (by omega) (by rw [h1_t]; exact (hbal 4).1) (hdiff1 4 1) hy₀ hsub_14 hF_le2
            (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc e))
          rw [crossEdges_comm] at hw; exact ⟨w, hw.symm⟩
        · have hcomm : crossEdges (A 1) (A 4) ∩ E_u = crossEdges (A 4) (A 1) ∩ E_u := by
            rw [crossEdges_comm]
          rw [hcomm]
          have hF_le2 : (insert s(x₀, y₀) (crossEdges (A 4) (A 1) ∩ E_u)).card ≤ 2 :=
            (card_insert_le _ _).trans (by dsimp only [E_u]; omega)
          have hsub_14 : insert s(x₀, y₀) (crossEdges (A 4) (A 1) ∩ E_u) ⊆ crossEdges (A 1) (A 4) := by
            rw [crossEdges_comm (A 1) (A 4)]; exact insert_subset_iff.mpr ⟨hxy_cr, inter_subset_left⟩
          obtain ⟨w, hw⟩ := prop_AB_two_edges (hsub.1.2.2.1 1 4 (by decide)) (hge3 1)
            (by omega) (by rw [h1_t]; exact (hbal 4).1) (hdiff1 4 1) hy₀ hsub_14 hF_le2
            (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc e))
          exact ⟨w, hw⟩
    · rw [hsplit_F, hEq, singleton_union]
      rcases h01 with hfree | ⟨_, hle1, h0_t, hinc⟩
      · refine prop_AB_matching (hsub.1.2.2.1 a b hab) (hge3 a) (hge3 b) (hle6 a) (hle6 b)
          (hdiff1 a b) (hdiff1 b a) (insert_subset_iff.mpr ⟨?_, inter_subset_left⟩)
          (hmatch_insert (hmatch_Eu hab) fun e he ↦ ?_)
        · rcases h01_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzy_cr
          · rw [crossEdges_comm]; exact hzy_cr
        · rcases h01_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hfree e he
          · rw [crossEdges_comm] at he; exact hfree e he
      · rcases h01_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact prop_AB_two_edges (hsub.1.2.2.1 0 1 (by decide)) (hge3 0)
            (by omega) (by rw [h0_t]; exact (hbal 1).1) (hdiff1 1 0) hz₀
            (insert_subset_iff.mpr ⟨hzy_cr, inter_subset_left⟩)
            ((card_insert_le _ _).trans (by dsimp only [E_u]; omega))
            (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc e))
        · rw [crossEdges_comm (A 1) (A 0)]
          have hF_le2 : (insert s(z₀, y₀) (crossEdges (A 0) (A 1) ∩ E_u)).card ≤ 2 :=
            (card_insert_le _ _).trans (by dsimp only [E_u]; omega)
          obtain ⟨w, hw⟩ := prop_AB_two_edges (hsub.1.2.2.1 0 1 (by decide)) (hge3 0)
            (by omega) (by rw [h0_t]; exact (hbal 1).1) (hdiff1 1 0) hz₀
            (insert_subset_iff.mpr ⟨hzy_cr, inter_subset_left⟩) hF_le2
            (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc e))
          exact ⟨w, hw.symm⟩
    · rw [hsplit_F, hEq, singleton_union]
      rcases h04 with hfree | ⟨_, hle1, ⟨h0_t, hinc⟩ | ⟨hinc_x, _⟩⟩
      · refine prop_AB_matching (hsub.1.2.2.1 a b hab) (hge3 a) (hge3 b) (hle6 a) (hle6 b)
          (hdiff1 a b) (hdiff1 b a) (insert_subset_iff.mpr ⟨?_, inter_subset_left⟩)
          (hmatch_insert (hmatch_Eu hab) fun e he ↦ ?_)
        · rcases h04_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hzx_cr
          · rw [crossEdges_comm]; exact hzx_cr
        · rcases h04_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hfree e he
          · rw [crossEdges_comm] at he; exact hfree e he
      · rcases h04_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact prop_AB_two_edges (hsub.1.2.2.1 0 4 (by decide)) (hge3 0)
            (by omega) (by rw [h0_t]; exact (hbal 4).1) (hdiff1 4 0) hz₀
            (insert_subset_iff.mpr ⟨hzx_cr, inter_subset_left⟩)
            ((card_insert_le _ _).trans (by dsimp only [E_u]; omega))
            (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc e))
        · rw [crossEdges_comm (A 4) (A 0)]
          have hF_le2 : (insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u)).card ≤ 2 :=
            (card_insert_le _ _).trans (by dsimp only [E_u]; omega)
          obtain ⟨w, hw⟩ := prop_AB_two_edges (hsub.1.2.2.1 0 4 (by decide)) (hge3 0)
            (by omega) (by rw [h0_t]; exact (hbal 4).1) (hdiff1 4 0) hz₀
            (insert_subset_iff.mpr ⟨hzx_cr, inter_subset_left⟩) hF_le2
            (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc e))
          exact ⟨w, hw.symm⟩
      · -- Hub at `x₀ ∈ A 4`, with `¬ ((A 0).card = 3 ∧ (A 4).card = 4)`:
        -- so EITHER `(A 4).card ≤ (A 0).card` (and `(A 4).card ≤ 4`) OR `(A 4).card = 5`!
        have hw40 : ∃ w, IsCrossHalfPacking (A 4) (A 0)
            (crossEdges (A 4) (A 0) \ insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u)) w := by
          have hsub40 : insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u) ⊆ crossEdges (A 4) (A 0) := by
            rw [crossEdges_comm (A 4) (A 0)]; exact insert_subset_iff.mpr ⟨hzx_cr, inter_subset_left⟩
          have hle2 : (insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u)).card ≤ 2 :=
            (card_insert_le _ _).trans (by dsimp only [E_u]; omega)
          have hinc40 : ∀ e ∈ insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u), x₀ ∈ e :=
            fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc_x e)
          by_cases hA4_5 : (A 4).card = 5
          · have hA0_45 : (A 0).card = 4 ∨ (A 0).card = 5 := by
              have := hbal 4; have := hbal 0; omega
            exact prop_AB_five_two_edges (hsub.1.2.2.1 4 0 (by decide)) hA4_5 hA0_45 hx₀
              hsub40 hle2 hinc40
          · have hA4_le4 : (A 4).card ≤ 4 := by have := (hbal 4).2; omega
            have hA4_le0 : (A 4).card ≤ (A 0).card := by
              have := hbal 0; have := hbal 4
              have hnot_3_4 : ¬ ((A 0).card = 3 ∧ (A 4).card = 4) := fun h34 ↦ hnot34 ⟨h04_ab, h34.1, h34.2⟩
              omega
            exact prop_AB_two_edges (hsub.1.2.2.1 4 0 (by decide)) (hge3 4) hA4_le4 hA4_le0
              (hdiff1 0 4) hx₀ hsub40 hle2 hinc40
        obtain ⟨w, hw⟩ := hw40
        rcases h04_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [crossEdges_comm (A 4) (A 0)] at hw; exact ⟨w, hw.symm⟩
        · have hcomm : crossEdges (A 4) (A 0) ∩ E_u = crossEdges (A 0) (A 4) ∩ E_u := by
            rw [crossEdges_comm]
          rw [hcomm]; exact ⟨w, hw⟩
    · rw [hsplit_F, hEq, empty_union]
      exact prop_AB_matching (hsub.1.2.2.1 a b hab) (hge3 a) (hge3 b) (hle6 a) (hle6 b)
        (hdiff1 a b) (hdiff1 b a) inter_subset_left (hmatch_Eu hab)
  -- Build blue 5-cycle packing `w_B0` (note `{0, 4}` NEVER occurs as `{2*j, 2*(j+1)}`!):
  have hexB : ∀ j : Fin 5, ∃ w, IsCrossHalfPacking (A (2 * j)) (A (2 * (j + 1))) (E_B j) w := by
    intro j
    refine hpair_pack (2 * j) (2 * (j + 1)) (doubleEquivFin5.injective.ne (fin5_ne_add_one j)) ?_
    rintro ⟨h04_j, _, _⟩
    exact absurd h04_j (by clear * -; revert j; decide)
  have hwB0 := fiveCyclePacking_of_pairwise
    (fun j₁ j₂ hne ↦ hsub.1.2.2.1 _ _ (doubleEquivFin5.injective.ne hne))
    (fun _ ↦ sdiff_subset) (fun j ↦ Classical.choose_spec (hexB j))
  -- Build red 5-cycle packing `w_R0`:
  obtain ⟨w_R0, hwR0⟩ : ∃ w_R0, IsFiveCycleCrossPacking A E_R w_R0 := by
    by_cases hspecial : (A 0).card = 3 ∧ (A 4).card = 4 ∧
        (∀ e ∈ crossEdges (A 0) (A 4) ∩ E_u, x₀ ∈ e) ∧ crossEdges (A 3) (A 4) ∩ E_u = ∅
    · rcases hspecial with ⟨h0_eq3, h4_eq4, hinc_x, h34_emp⟩
      -- Use `prop_ABC_three_four_complete` on `(A 0, A 4, A 3)` + `fiveCyclePacking_of_two_three_one` at `i₀ = 0`:
      have h3_34 : (A 3).card = 3 ∨ (A 3).card = 4 := by
        have := hbal 0; have := hbal 3; omega
      have hER3_eq : E_R 3 = crossEdges (A 3) (A 4) := by
        dsimp only [E_R]
        have h1 : (3 : Fin 5) + 1 = 4 := by decide
        rw [h1, hE_used_eq, inter_union_distrib_left, h34_emp, union_empty]
        have hbase34 : crossEdges (A 3) (A 4) ∩ triangleEdges T_base = ∅ := by
          rcases hbase_inter_pair (show (3 : Fin 5) ≠ 4 by decide) with
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h <;> first | exact h | exact absurd h (by decide)
        rw [hbase34, sdiff_empty]
      have hER4_eq : E_R 4 = crossEdges (A 0) (A 4) \
          insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u) := by
        dsimp only [E_R]
        have h1 : (4 : Fin 5) + 1 = 0 := by decide
        rw [h1, crossEdges_comm (A 4) (A 0), hE_used_eq, inter_union_distrib_left]
        have hbase04 : crossEdges (A 0) (A 4) ∩ triangleEdges T_base = {s(z₀, x₀)} := by
          rcases hbase_inter_pair (show (0 : Fin 5) ≠ 4 by decide) with
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | h
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact h
          · exfalso; have : s(z₀, x₀) ∈ (∅ : Finset (Sym2 V)) :=
              h ▸ mem_inter.mpr ⟨hzx_cr, by rw [hTbase_edges]; simp⟩
            simp at this
        rw [hbase04, singleton_union]
      have hF04_le2 : (insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u)).card ≤ 2 := by
        rcases h04 with hfree | ⟨_, hle1, _⟩
        · have hemp : crossEdges (A 0) (A 4) ∩ E_u = ∅ := by
            ext e; simp only [ notMem_empty, iff_false]
            intro he; exact (hfree e he).2 (hinc_x e he)
          rw [hemp]; simp
        · exact (card_insert_le _ _).trans (by dsimp only [E_u]; omega)
      obtain ⟨wL, hwL⟩ := prop_ABC_three_four_complete
        (hsub.1.2.2.1 0 4 (by decide)) (hsub.1.2.2.1 4 3 (by decide)) (hsub.1.2.2.1 0 3 (by decide))
        h0_eq3 h4_eq4 h3_34 hx₀ (insert_subset_iff.mpr ⟨hzx_cr, inter_subset_left⟩) hF04_le2
        (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc_x e))
      rw [← hER4_eq, crossEdges_comm (A 4) (A 3), ← hER3_eq] at hwL
      obtain ⟨w01, hw01⟩ := hpair_pack 0 1 (by decide) (fun ⟨h, _, _⟩ ↦ absurd h (by decide))
      obtain ⟨w12, hw12⟩ := hpair_pack 1 2 (by decide) (fun ⟨h, _, _⟩ ↦ absurd h (by decide))
      obtain ⟨w23, hw23⟩ := hpair_pack 2 3 (by decide) (fun ⟨h, _, _⟩ ↦ absurd h (by decide))
      have hwR : IsThreeBlobPacking (A 0) (A 1) (A 2) (E_R 0) (E_R 1) (fun T ↦ w01 T + w12 T) :=
        hw01.glue_three (hsub.1.2.2.1 0 1 (by decide)) (hsub.1.2.2.1 1 2 (by decide))
          (hsub.1.2.2.1 0 2 (by decide)) sdiff_subset sdiff_subset hw12
      have e4 : (0 : Fin 5) - 1 = 4 := by decide
      have e3 : (0 : Fin 5) - 2 = 3 := by decide
      have e1 : (0 : Fin 5) + 1 = 1 := by decide
      have e2 : (0 : Fin 5) + 2 = 2 := by decide
      exact ⟨_, fiveCyclePacking_of_two_three_one hsub.1.2.2.1 (fun _ ↦ sdiff_subset) 0
        (by rw [e4, e3]; exact hwL) (by rw [e1, e2]; exact hwR) (by rw [e2, e3]; exact hw23)⟩
    · have hexR : ∀ i : Fin 5, ∃ w, IsCrossHalfPacking (A i) (A (i + 1)) (E_R i) w := by
        intro i
        by_cases hi4 : i = 4
        · subst hi4
          have h1 : (4 : Fin 5) + 1 = 0 := by decide
          rw [h1]
          rcases h04 with hfree | ⟨_, hle1, ⟨h0_t, hinc⟩ | ⟨hinc_x, h34_emp⟩⟩
          · have hsplit_F : crossEdges (A 4) (A 0) ∩ E_used =
                insert s(z₀, x₀) (crossEdges (A 4) (A 0) ∩ E_u) := by
              rw [hE_used_eq, inter_union_distrib_left]
              rcases hbase_inter_pair (show (4 : Fin 5) ≠ 0 by decide) with
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · rw [h, singleton_union]
              · exfalso; have : s(z₀, x₀) ∈ (∅ : Finset (Sym2 V)) :=
                  h ▸ mem_inter.mpr ⟨crossEdges_comm (A 0) (A 4) ▸ hzx_cr, by rw [hTbase_edges]; simp⟩
                simp at this
            dsimp only [E_R]; rw [h1, hsplit_F]
            exact prop_AB_matching (hsub.1.2.2.1 4 0 (by decide)) (hge3 4) (hge3 0) (hle6 4) (hle6 0)
              (hdiff1 4 0) (hdiff1 0 4)
              (insert_subset_iff.mpr ⟨crossEdges_comm (A 0) (A 4) ▸ hzx_cr, inter_subset_left⟩)
              (hmatch_insert (hmatch_Eu (by decide)) fun e he ↦ by
                rw [crossEdges_comm] at he; exact hfree e he)
          · have hsplit_F : crossEdges (A 4) (A 0) ∩ E_used =
                insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u) := by
              rw [crossEdges_comm (A 4) (A 0), hE_used_eq, inter_union_distrib_left]
              rcases hbase_inter_pair (show (0 : Fin 5) ≠ 4 by decide) with
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · rw [h, singleton_union]
              · exfalso; have : s(z₀, x₀) ∈ (∅ : Finset (Sym2 V)) :=
                  h ▸ mem_inter.mpr ⟨hzx_cr, by rw [hTbase_edges]; simp⟩
                simp at this
            dsimp only [E_R]; rw [h1, hsplit_F, crossEdges_comm (A 4) (A 0)]
            have hF_le2 : (insert s(z₀, x₀) (crossEdges (A 0) (A 4) ∩ E_u)).card ≤ 2 :=
              (card_insert_le _ _).trans (by dsimp only [E_u]; omega)
            obtain ⟨w, hw⟩ := prop_AB_two_edges (hsub.1.2.2.1 0 4 (by decide)) (hge3 0)
              (by omega) (by rw [h0_t]; exact (hbal 4).1) (hdiff1 4 0) hz₀
              (insert_subset_iff.mpr ⟨hzx_cr, inter_subset_left⟩) hF_le2
              (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by rw [h]; simp) (hinc e))
            exact ⟨w, hw.symm⟩
          · exact hpair_pack 4 0 (by decide) fun ⟨_, c0, c4⟩ ↦
              hspecial ⟨c0, c4, hinc_x, h34_emp⟩
        · refine hpair_pack i (i + 1) (fin5_ne_add_one i) ?_
          rintro ⟨h04_i, _, _⟩
          exact absurd h04_i (by clear * - hi4; revert i hi4; decide)
      exact ⟨_, fiveCyclePacking_of_pairwise hsub.1.2.2.1 (fun _ ↦ sdiff_subset)
        (fun i ↦ Classical.choose_spec (hexR i))⟩
  have hlow := fpack_pentagon_gluing_lower G A hsub.1.2.2.1 P_R P_B
    (fun T hT ↦ (mem_filter.mp hT).2)
    (fun T hT ↦ (mem_filter.mp hT).2)
    (fun T₁ h1 T₂ h2 hne ↦ hP_edisj T₁ (mem_filter.mp h1).1 T₂ (mem_filter.mp h2).1 hne)
    (fun T₁ h1 T₂ h2 hne ↦ hP_edisj T₁ (mem_filter.mp h1).1 T₂ (mem_filter.mp h2).1 hne)
    (fun T hT i ↦ disjoint_triangleEdges_intraEdges_of_inter_le_one
      ((hP_mono T (hPRB_union ▸ hT)).2 i))
    E_R E_B
    (fun i e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      refine ⟨hec, ?_, fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 i (i + 1) (fin5_ne_add_one i))).mp hec with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hsub.2.2.2.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) x hx y hy
        · exact (hsub.2.2.2.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) y hy x hx).symm)
    (fun j e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      have hnot_u : e ∉ E_used := fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)
      have hne_xy : e ≠ s(x₀, y₀) := fun hEq ↦ hnot_u (hEq ▸ hxy_in_used)
      refine ⟨hec, ?_, hnot_u⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hjj : 2 * j ≠ 2 * (j + 1) := doubleEquivFin5.injective.ne (fin5_ne_add_one j)
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 _ _ hjj)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne,
            hsub.2.2.2.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) x hx y hy hne_xy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_right.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne, fun hadj ↦
            hsub.2.2.2.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) y hy x hx
              (by rw [Sym2.eq_swap]; exact hne_xy) hadj.symm⟩)
    hwR0 hwB0
  rw [hPRB_card, hP_card] at hlow
  push_cast at hlow ⊢; linarith

private lemma hasPentagonBadConfig_neg :
    ∀ c : Fin 5 → Bool, hasPentagonBadConfig c → hasPentagonBadConfig (fun k ↦ c (-k)) := by
  decide

private lemma fin5_disjoint_pairs_avoid_01_or_04 :
    ∀ i₁ j₁ i₂ j₂ : Fin 5,
      i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      (¬ ((i₁ = 0 ∧ j₁ = 1) ∨ (i₁ = 1 ∧ j₁ = 0) ∨ (i₂ = 0 ∧ j₂ = 1) ∨ (i₂ = 1 ∧ j₂ = 0))) ∨
      (¬ ((i₁ = 0 ∧ j₁ = 4) ∨ (i₁ = 4 ∧ j₁ = 0) ∨ (i₂ = 0 ∧ j₂ = 4) ∨ (i₂ = 4 ∧ j₂ = 0))) := by
  decide

omit [Fintype V] in
private lemma obs_quintuple_sets_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {A B : Fin 5 → Finset V}
    (hu_not : ∀ i : Fin 5, u ∉ A i)
    (hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j))
    (hBA : ∀ i : Fin 5, B i ⊆ A i)
    (hred : ∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) → ∀ x ∈ B i, ∀ y ∈ B j, G.Adj x y)
    (hblue : ∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) → ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y)
    {S : Fin 5 → V} (hS : ∀ i : Fin 5, S i ∈ B i) :
    ∃ T : Finset V,
      u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      T ⊆ insert u (Finset.univ.image S) ∧
      ∀ k : Fin 5, (T ∩ A k).card ≤ 1 := by
  obtain ⟨i, j, hij, hmp⟩ := (obs_quintuple_fin5 (fun k ↦ decide (G.Adj u (S k)))).1
  have hSA : ∀ k : Fin 5, S k ∈ A k := fun k ↦ hBA k (hS k)
  have hSi_ne_Sj : S i ≠ S j := fun h ↦
    Finset.disjoint_left.mp (hA_disj i j hij) (hSA i) (h ▸ hSA j)
  have hu_ne_i : u ≠ S i := fun h ↦ hu_not i (h ▸ hSA i)
  have hu_ne_j : u ≠ S j := fun h ↦ hu_not j (h ▸ hSA j)
  refine ⟨{u, S i, S j}, by simp, ?_, ?_, fun k ↦ ?_⟩
  · rcases hmp with ⟨h14, ci, cj⟩ | ⟨h23, ci, cj⟩
    · exact Or.inl (is3Clique_iff.mpr ⟨u, S i, S j, of_decide_eq_true ci, of_decide_eq_true cj,
        hred i j h14 _ (hS i) _ (hS j), rfl⟩)
    · exact Or.inr (is3Clique_iff.mpr ⟨u, S i, S j,
        (compl_adj G _ _).mpr ⟨hu_ne_i, of_decide_eq_false ci⟩,
        (compl_adj G _ _).mpr ⟨hu_ne_j, of_decide_eq_false cj⟩,
        (compl_adj G _ _).mpr ⟨hSi_ne_Sj, hblue i j h23 _ (hS i) _ (hS j)⟩, rfl⟩)
  · intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ i))
    · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ j))
  · refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hxT, hxA⟩
    rcases mem_inter.mp hy with ⟨hyT, hyA⟩
    simp only [mem_insert, mem_singleton] at hxT hyT
    have hxk : (x = S i ∧ i = k) ∨ (x = S j ∧ j = k) := by
      rcases hxT with rfl | rfl | rfl
      · exact False.elim (hu_not k hxA)
      · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj i k hne) (hSA i) hxA⟩
      · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj j k hne) (hSA j) hxA⟩
    have hyk : (y = S i ∧ i = k) ∨ (y = S j ∧ j = k) := by
      rcases hyT with rfl | rfl | rfl
      · exact False.elim (hu_not k hyA)
      · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj i k hne) (hSA i) hyA⟩
      · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj j k hne) (hSA j) hyA⟩
    rcases hxk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyk with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rfl
    · exact False.elim (hij h.symm)
    · exact False.elim (hij h)
    · rfl

private lemma obs_quintuple_sets_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {A B : Fin 5 → Finset V}
    (hu_not : ∀ i : Fin 5, u ∉ A i)
    (hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j))
    (hBA : ∀ i : Fin 5, B i ⊆ A i)
    (hred : ∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) → ∀ x ∈ B i, ∀ y ∈ B j, G.Adj x y)
    (hblue : ∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) → ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y)
    {S : Fin 5 → V} (hS : ∀ i : Fin 5, S i ∈ B i)
    (hbad : hasPentagonBadConfig (fun k ↦ decide (G.Adj u (S k)))) :
    ∃ T₁ T₂ : Finset V,
      T₁ ≠ T₂ ∧ (T₁ ∩ T₂ ⊆ {u}) ∧
      u ∈ T₁ ∧ u ∈ T₂ ∧
      (G.IsNClique 3 T₁ ∨ Gᶜ.IsNClique 3 T₁) ∧
      (G.IsNClique 3 T₂ ∨ Gᶜ.IsNClique 3 T₂) ∧
      T₁ ⊆ insert u (Finset.univ.image S) ∧
      T₂ ⊆ insert u (Finset.univ.image S) ∧
      (∀ k : Fin 5, (T₁ ∩ A k).card ≤ 1) ∧
      (∀ k : Fin 5, (T₂ ∩ A k).card ≤ 1) ∧
      (crossEdges (A 0) (A 1) ∩ ({T₁, T₂} : Finset (Finset V)).biUnion triangleEdges = ∅ ∨
       crossEdges (A 0) (A 4) ∩ ({T₁, T₂} : Finset (Finset V)).biUnion triangleEdges = ∅) := by
  obtain ⟨i₁, j₁, i₂, j₂, hij1, hij2, h12, h12', h21, h22, hmp1, hmp2⟩ :=
    (obs_quintuple_fin5 (fun k ↦ decide (G.Adj u (S k)))).2 hbad
  have hSA : ∀ k : Fin 5, S k ∈ A k := fun k ↦ hBA k (hS k)
  have hS_inj : ∀ {a b : Fin 5}, a ≠ b → S a ≠ S b := fun {a b} hab h ↦
    Finset.disjoint_left.mp (hA_disj a b hab) (hSA a) (h ▸ hSA b)
  have hu_ne : ∀ a : Fin 5, u ≠ S a := fun a h ↦ hu_not a (h ▸ hSA a)
  have hclq : ∀ {a b : Fin 5}, a ≠ b → isPentagonMonoPair (fun k ↦ decide (G.Adj u (S k))) a b →
      (G.IsNClique 3 ({u, S a, S b} : Finset V) ∨ Gᶜ.IsNClique 3 ({u, S a, S b} : Finset V)) ∧
      ({u, S a, S b} : Finset V) ⊆ insert u (Finset.univ.image S) ∧
      (∀ k : Fin 5, (({u, S a, S b} : Finset V) ∩ A k).card ≤ 1) := by
    intro a b hab hmp
    refine ⟨?_, ?_, fun k ↦ ?_⟩
    · rcases hmp with ⟨h14, ca, cb⟩ | ⟨h23, ca, cb⟩
      · exact Or.inl (is3Clique_iff.mpr ⟨u, S a, S b, of_decide_eq_true ca, of_decide_eq_true cb,
          hred a b h14 _ (hS a) _ (hS b), rfl⟩)
      · exact Or.inr (is3Clique_iff.mpr ⟨u, S a, S b,
          (compl_adj G _ _).mpr ⟨hu_ne a, of_decide_eq_false ca⟩,
          (compl_adj G _ _).mpr ⟨hu_ne b, of_decide_eq_false cb⟩,
          (compl_adj G _ _).mpr ⟨hS_inj hab, hblue a b h23 _ (hS a) _ (hS b)⟩, rfl⟩)
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ a))
      · exact mem_insert_of_mem (mem_image_of_mem S (mem_univ b))
    · refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      rcases mem_inter.mp hx with ⟨hxT, hxA⟩
      rcases mem_inter.mp hy with ⟨hyT, hyA⟩
      simp only [mem_insert, mem_singleton] at hxT hyT
      have hxk : (x = S a ∧ a = k) ∨ (x = S b ∧ b = k) := by
        rcases hxT with rfl | rfl | rfl
        · exact False.elim (hu_not k hxA)
        · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj a k hne) (hSA a) hxA⟩
        · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj b k hne) (hSA b) hxA⟩
      have hyk : (y = S a ∧ a = k) ∨ (y = S b ∧ b = k) := by
        rcases hyT with rfl | rfl | rfl
        · exact False.elim (hu_not k hyA)
        · exact Or.inl ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj a k hne) (hSA a) hyA⟩
        · exact Or.inr ⟨rfl, by by_contra hne; exact Finset.disjoint_left.mp (hA_disj b k hne) (hSA b) hyA⟩
      rcases hxk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyk with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rfl
      · exact False.elim (hab h.symm)
      · exact False.elim (hab h)
      · rfl
  obtain ⟨hc1, hs1, hk1⟩ := hclq hij1 hmp1
  obtain ⟨hc2, hs2, hk2⟩ := hclq hij2 hmp2
  have hinter : ({u, S i₁, S j₁} : Finset V) ∩ {u, S i₂, S j₂} ⊆ {u} := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hz1, hz2⟩
    simp only [mem_insert, mem_singleton] at hz1 hz2 ⊢
    rcases hz1 with rfl | rfl | rfl
    · rfl
    · rcases hz2 with rfl | h | h
      · rfl
      · exact False.elim (hS_inj h12 h)
      · exact False.elim (hS_inj h12' h)
    · rcases hz2 with rfl | h | h
      · rfl
      · exact False.elim (hS_inj h21 h)
      · exact False.elim (hS_inj h22 h)
  have hne_T : ({u, S i₁, S j₁} : Finset V) ≠ {u, S i₂, S j₂} := by
    intro hEq
    have hmem : S i₁ ∈ ({u, S i₁, S j₁} : Finset V) ∩ {u, S i₂, S j₂} :=
      mem_inter.mpr ⟨by simp, hEq ▸ by simp⟩
    exact (hu_ne i₁) (mem_singleton.mp (hinter hmem)).symm
  have havoid_pair : ∀ (b : Fin 5) (h0b : (0 : Fin 5) ≠ b),
      ¬ ((i₁ = 0 ∧ j₁ = b) ∨ (i₁ = b ∧ j₁ = 0) ∨ (i₂ = 0 ∧ j₂ = b) ∨ (i₂ = b ∧ j₂ = 0)) →
      crossEdges (A 0) (A b) ∩
        ({({u, S i₁, S j₁} : Finset V), {u, S i₂, S j₂}} : Finset (Finset V)).biUnion triangleEdges = ∅ := by
    intro b h0b hnot
    ext e; simp only [mem_inter, mem_biUnion, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
    intro hec ⟨T, hT, heT⟩
    have hno_single : ∀ (p q : Fin 5),
        ¬ ((p = 0 ∧ q = b) ∨ (p = b ∧ q = 0)) → e ∉ triangleEdges ({u, S p, S q} : Finset V) := by
      intro p q hpq hm
      induction e using Sym2.ind with
      | _ x y =>
        rcases mem_triangleEdges_iff.mp hm with ⟨hxy, hx, hy⟩
        have hxu : x ≠ u := fun h ↦ by
          subst h
          rcases (mem_crossEdges_iff (hA_disj 0 b h0b)).mp hec with ⟨h0, _⟩ | ⟨hb', _⟩
          · exact hu_not 0 h0
          · exact hu_not b hb'
        have hyu : y ≠ u := fun h ↦ by
          subst h
          rcases (mem_crossEdges_iff (hA_disj 0 b h0b)).mp hec with ⟨_, hb'⟩ | ⟨_, h0⟩
          · exact hu_not b hb'
          · exact hu_not 0 h0
        simp only [mem_insert, mem_singleton, hxu, hyu, false_or] at hx hy
        have hxy_pq : (x = S p ∧ y = S q) ∨ (x = S q ∧ y = S p) := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact False.elim (hxy rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact False.elim (hxy rfl)
        rcases hxy_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (mem_crossEdges_iff (hA_disj 0 b h0b)).mp hec with ⟨hp0, hqb⟩ | ⟨hpb, hq0⟩
          · exact hpq (Or.inl ⟨by by_contra h; exact Finset.disjoint_left.mp (hA_disj p 0 h) (hSA p) hp0,
                               by by_contra h; exact Finset.disjoint_left.mp (hA_disj q b h) (hSA q) hqb⟩)
          · exact hpq (Or.inr ⟨by by_contra h; exact Finset.disjoint_left.mp (hA_disj p b h) (hSA p) hpb,
                               by by_contra h; exact Finset.disjoint_left.mp (hA_disj q 0 h) (hSA q) hq0⟩)
        · rcases (mem_crossEdges_iff (hA_disj 0 b h0b)).mp hec with ⟨hq0, hpb⟩ | ⟨hqb, hp0⟩
          · exact hpq (Or.inr ⟨by by_contra h; exact Finset.disjoint_left.mp (hA_disj p b h) (hSA p) hpb,
                               by by_contra h; exact Finset.disjoint_left.mp (hA_disj q 0 h) (hSA q) hq0⟩)
          · exact hpq (Or.inl ⟨by by_contra h; exact Finset.disjoint_left.mp (hA_disj p 0 h) (hSA p) hp0,
                               by by_contra h; exact Finset.disjoint_left.mp (hA_disj q b h) (hSA q) hqb⟩)
    rcases hT with rfl | rfl
    · exact hno_single i₁ j₁ (fun h ↦ hnot (h.elim Or.inl (fun h' ↦ Or.inr (Or.inl h')))) heT
    · exact hno_single i₂ j₂ (fun h ↦ hnot (Or.inr (Or.inr h))) heT
  have h01_or_04 :
      crossEdges (A 0) (A 1) ∩
        ({({u, S i₁, S j₁} : Finset V), {u, S i₂, S j₂}} : Finset (Finset V)).biUnion triangleEdges = ∅ ∨
      crossEdges (A 0) (A 4) ∩
        ({({u, S i₁, S j₁} : Finset V), {u, S i₂, S j₂}} : Finset (Finset V)).biUnion triangleEdges = ∅ := by
    rcases fin5_disjoint_pairs_avoid_01_or_04 i₁ j₁ i₂ j₂ h12 h12' h21 h22 with h1 | h4
    · exact Or.inl (havoid_pair 1 (by decide) h1)
    · exact Or.inr (havoid_pair 4 (by decide) h4)
  exact ⟨{u, S i₁, S j₁}, {u, S i₂, S j₂}, hne_T, hinter, by simp, by simp,
    hc1, hc2, hs1, hs2, hk1, hk2, h01_or_04⟩

private lemma not_mem_cross_inter_of_erase_disjoint {X Y : Finset V} (hXY : Disjoint X Y)
    {P_u : Finset (Finset V)} {v₀ : V}
    (hdisj : ∀ T ∈ P_u, v₀ ∈ T → Disjoint (T.erase v₀) (X ∪ Y)) :
    ∀ e ∈ crossEdges X Y ∩ P_u.biUnion triangleEdges, v₀ ∉ e := by
  intro e he hv
  rcases mem_inter.mp he with ⟨hec, heu⟩
  obtain ⟨T, hT, heT⟩ := mem_biUnion.mp heu
  induction e using Sym2.ind with
  | _ p q =>
    rcases mem_triangleEdges_iff.mp heT with ⟨hpq, hpT, hqT⟩
    have hpq_XY : p ∈ X ∪ Y ∧ q ∈ X ∪ Y := by
      rcases (mem_crossEdges_iff hXY).mp hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨mem_union_left _ h1, mem_union_right _ h2⟩
      · exact ⟨mem_union_right _ h1, mem_union_left _ h2⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Finset.disjoint_left.mp (hdisj T hT hpT) (mem_erase.mpr ⟨hpq.symm, hqT⟩) hpq_XY.2
    · exact Finset.disjoint_left.mp (hdisj T hT hqT) (mem_erase.mpr ⟨hpq, hpT⟩) hpq_XY.1

private lemma cross_inter_eq_empty_of_disjoint {X Y : Finset V} (hXY : Disjoint X Y)
    {P_u : Finset (Finset V)}
    (hdisj : ∀ T ∈ P_u, Disjoint T X ∨ Disjoint T Y) :
    crossEdges X Y ∩ P_u.biUnion triangleEdges = ∅ := by
  ext e; simp only [mem_inter, mem_biUnion, notMem_empty, iff_false, not_and]
  intro hec ⟨T, hT, heT⟩
  induction e using Sym2.ind with
  | _ p q =>
    rcases mem_triangleEdges_iff.mp heT with ⟨_, hpT, hqT⟩
    rcases (mem_crossEdges_iff hXY).mp hec with ⟨hpX, hqY⟩ | ⟨hpY, hqX⟩
    · exact (hdisj T hT).elim (fun hd ↦ Finset.disjoint_left.mp hd hpT hpX)
        (fun hd ↦ Finset.disjoint_left.mp hd hqT hqY)
    · exact (hdisj T hT).elim (fun hd ↦ Finset.disjoint_left.mp hd hqT hqX)
        (fun hd ↦ Finset.disjoint_left.mp hd hpT hpY)

private lemma cross_inter_insert_subset_singleton {X Y : Finset V} (hXY : Disjoint X Y)
    {u a b : V} (hu : u ∉ X ∪ Y)
    {P_rest : Finset (Finset V)}
    (hrest : crossEdges X Y ∩ P_rest.biUnion triangleEdges = ∅) :
    crossEdges X Y ∩ (insert ({u, a, b} : Finset V) P_rest).biUnion triangleEdges ⊆ {s(a, b)} := by
  intro e he
  rw [biUnion_insert, inter_union_distrib_left, hrest, union_empty] at he
  rcases mem_inter.mp he with ⟨hec, heT⟩
  induction e using Sym2.ind with
  | _ p q =>
    rcases mem_triangleEdges_iff.mp heT with ⟨hpq, hp, hq⟩
    have hpXY : p ∈ X ∪ Y ∧ q ∈ X ∪ Y := by
      rcases (mem_crossEdges_iff hXY).mp hec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨mem_union_left _ h1, mem_union_right _ h2⟩
      · exact ⟨mem_union_right _ h1, mem_union_left _ h2⟩
    have hpu : p ≠ u := fun h ↦ hu (h ▸ hpXY.1)
    have hqu : q ≠ u := fun h ↦ hu (h ▸ hpXY.2)
    simp only [mem_insert, mem_singleton, hpu, hqu, false_or] at hp hq
    rw [mem_singleton, Sym2.eq_iff]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact False.elim (hpq rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hpq rfl)

/-- Unified star-packing wrapper on `IsSubStrictOneFlip G u A x₀ y₀` for all 9 callsites of
`lem_pentagon_balanced_mistake` (whenever `x₀ ∉ V₀ ∪ W_B`). -/
private lemma exists_subStrict_star_packing {G : SimpleGraph V} {u x₀ y₀ : V}
    {A : Fin 5 → Finset V} (hsub : IsSubStrictOneFlip G u A x₀ y₀)
    (i₀ : Fin 5) {V₀ W_R W_B : Finset V}
    (hV₀ : V₀ ⊆ A i₀)
    (hWR : W_R ⊆ A (i₀ + 1) ∪ A (i₀ + 4))
    (hWB : W_B ⊆ A (i₀ + 2) ∪ A (i₀ + 3))
    (hx_not : x₀ ∉ V₀ ∪ W_B)
    (hu_R : ∀ w ∈ W_R, G.Adj u w)
    (hu_B : ∀ w ∈ W_B, ¬ G.Adj u w)
    (hcapR : V₀.card ≤ W_R.card)
    (hcapB : V₀.card ≤ W_B.card) :
    ∃ P : Finset (Finset V),
      P.card = V₀.card ∧
      (∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
        T ⊆ insert u (V₀ ∪ W_R ∪ W_B) ∧
        (T ∩ V₀).card = 1 ∧ (T ∩ (W_R ∪ W_B)).card = 1 ∧
        ∀ j : Fin 5, (T ∩ A j).card ≤ 1) ∧
      (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) := by
  have h14_disj_0 : Disjoint (A i₀) (A (i₀ + 1) ∪ A (i₀ + 4)) :=
    Finset.disjoint_union_right.mpr
      ⟨hsub.1.2.2.1 _ _ (fin5_ne_add_one i₀),
       hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩
  have h23_disj_0 : Disjoint (A i₀) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
    Finset.disjoint_union_right.mpr
      ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
       hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩
  have h14_disj_23 : Disjoint (A (i₀ + 1) ∪ A (i₀ + 4)) (A (i₀ + 2) ∪ A (i₀ + 3)) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
         hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩,
       Finset.disjoint_union_right.mpr
        ⟨hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide),
         hsub.1.2.2.1 _ _ (by clear * -; revert i₀; decide)⟩⟩
  have hu_not : u ∉ V₀ ∪ W_R ∪ W_B := by
    intro hu; simp only [mem_union] at hu
    rcases hu with (hV | hR) | hB
    · exact hsub.1.2.1 i₀ (hV₀ hV)
    · rcases mem_union.mp (hWR hR) with h | h <;> exact hsub.1.2.1 _ h
    · rcases mem_union.mp (hWB hB) with h | h <;> exact hsub.1.2.1 _ h
  obtain ⟨P, hPc, hPp, hPi⟩ := exists_apex_star_packing G u V₀ W_R W_B
    hu_not (h14_disj_0.mono hV₀ hWR) (h23_disj_0.mono hV₀ hWB) (h14_disj_23.mono hWR hWB)
    hu_R hu_B
    (fun v hv w hw ↦ by
      rcases mem_union.mp (hWR hw) with h1 | h4
      · exact hsub.2.2.2.2.1 _ _ (Or.inl (fin5_add_one_sub i₀)) v (hV₀ hv) w h1
      · exact hsub.2.2.2.2.1 _ _ (Or.inr (by clear * -; revert i₀; decide)) v (hV₀ hv) w h4)
    (fun v hv w hw ↦ by
      have hne_xy : s(v, w) ≠ s(x₀, y₀) := by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hx_not (mem_union_left _ hv)
        · exact hx_not (mem_union_right _ hw)
      rcases mem_union.mp (hWB hw) with h2 | h3
      · exact hsub.2.2.2.2.2 _ _ (Or.inl (by clear * -; revert i₀; decide)) v (hV₀ hv) w h2 hne_xy
      · exact hsub.2.2.2.2.2 _ _ (Or.inr (by clear * -; revert i₀; decide)) v (hV₀ hv) w h3 hne_xy)
    hcapR hcapB
  refine ⟨P, hPc, fun T hT ↦ ?_, hPi⟩
  obtain ⟨huT, hclT, hsubT, hTV, hTW⟩ := hPp T hT
  refine ⟨huT, hclT, hsubT, hTV, hTW, fun j ↦ ?_⟩
  by_cases hj : j = i₀
  · subst hj
    have hs : T ∩ A j ⊆ T ∩ V₀ := by
      intro z hz; rcases mem_inter.mp hz with ⟨hzT, hzj⟩
      rcases mem_insert.mp (hsubT hzT) with rfl | hp
      · exact False.elim (hsub.1.2.1 j hzj)
      · simp only [mem_union] at hp
        rcases hp with (hV | hR) | hB
        · exact mem_inter.mpr ⟨hzT, hV⟩
        · exact False.elim (Finset.disjoint_left.mp h14_disj_0 hzj (hWR hR))
        · exact False.elim (Finset.disjoint_left.mp h23_disj_0 hzj (hWB hB))
    exact (Finset.card_le_card hs).trans (le_of_eq hTV)
  · have hs : T ∩ A j ⊆ T ∩ (W_R ∪ W_B) := by
      intro z hz; rcases mem_inter.mp hz with ⟨hzT, hzj⟩
      rcases mem_insert.mp (hsubT hzT) with rfl | hp
      · exact False.elim (hsub.1.2.1 j hzj)
      · simp only [mem_union] at hp
        rcases hp with (hV | hR) | hB
        · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 j i₀ hj) hzj (hV₀ hV))
        · exact mem_inter.mpr ⟨hzT, mem_union_left _ hR⟩
        · exact mem_inter.mpr ⟨hzT, mem_union_right _ hB⟩
    exact (Finset.card_le_card hs).trans (le_of_eq hTW)

omit [Fintype V] in
/-- Reusable helper adjoining a monochromatic apex triangle `{u, a, b}` (`a ∈ A ia`, `b ∈ A ib`,
`ia ≠ ib`) to an existing apex packing `P_rest` supported on `insert u U_rest` (`a, b ∉ U_rest`). -/
private lemma insert_apex_triangle {G : SimpleGraph V} {u a b : V} {ia ib : Fin 5}
    {A : Fin 5 → Finset V}
    (hu_not : ∀ i : Fin 5, u ∉ A i)
    (hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j))
    (hiab : ia ≠ ib) (ha : a ∈ A ia) (hb : b ∈ A ib)
    (hclq0 : G.IsNClique 3 ({u, a, b} : Finset V) ∨ Gᶜ.IsNClique 3 ({u, a, b} : Finset V))
    {P_rest : Finset (Finset V)} {U_rest : Finset V}
    (ha_notU : a ∉ U_rest) (hb_notU : b ∉ U_rest)
    (hrest_sub : ∀ T ∈ P_rest, T ⊆ insert u U_rest)
    (hrest_prop : ∀ T ∈ P_rest, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      ∀ j : Fin 5, (T ∩ A j).card ≤ 1)
    (hrest_int : ∀ T₁ ∈ P_rest, ∀ T₂ ∈ P_rest, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) :
    let P := insert ({u, a, b} : Finset V) P_rest
    P.card = P_rest.card + 1 ∧
    (∀ T ∈ P, T ⊆ insert u (insert a (insert b U_rest))) ∧
    (∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧ ∀ j : Fin 5, (T ∩ A j).card ≤ 1) ∧
    (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) := by
  have hinter0 : ∀ T ∈ P_rest, ({u, a, b} : Finset V) ∩ T ⊆ {u} := by
    intro T hT z hz
    rcases mem_inter.mp hz with ⟨hz0, hzT⟩
    simp only [mem_insert, mem_singleton] at hz0 ⊢
    rcases hz0 with rfl | rfl | rfl
    · rfl
    · rcases mem_insert.mp (hrest_sub T hT hzT) with rfl | hzU
      · rfl
      · exact False.elim (ha_notU hzU)
    · rcases mem_insert.mp (hrest_sub T hT hzT) with rfl | hzU
      · rfl
      · exact False.elim (hb_notU hzU)
  have hnotMem : ({u, a, b} : Finset V) ∉ P_rest := by
    intro hm
    have hsub_u : ({u, a, b} : Finset V) ⊆ {u} := by simpa using hinter0 _ hm
    have hc3 : ({u, a, b} : Finset V).card = 3 := hclq0.elim (fun h ↦ h.2) (fun h ↦ h.2)
    have hle1 := Finset.card_le_card hsub_u
    rw [card_singleton] at hle1; omega
  have hcap0 : ∀ j : Fin 5, (({u, a, b} : Finset V) ∩ A j).card ≤ 1 := by
    intro j; refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hx0, hxj⟩
    rcases mem_inter.mp hy with ⟨hy0, hyj⟩
    simp only [mem_insert, mem_singleton] at hx0 hy0
    have hxc : (x = a ∧ ia = j) ∨ (x = b ∧ ib = j) := by
      rcases hx0 with rfl | rfl | rfl
      · exact False.elim (hu_not j hxj)
      · exact Or.inl ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hA_disj ia j h) ha hxj⟩
      · exact Or.inr ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hA_disj ib j h) hb hxj⟩
    have hyc : (y = a ∧ ia = j) ∨ (y = b ∧ ib = j) := by
      rcases hy0 with rfl | rfl | rfl
      · exact False.elim (hu_not j hyj)
      · exact Or.inl ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hA_disj ia j h) ha hyj⟩
      · exact Or.inr ⟨rfl, by by_contra h; exact Finset.disjoint_left.mp (hA_disj ib j h) hb hyj⟩
    rcases hxc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyc with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rfl
    · exact False.elim (hiab h.symm)
    · exact False.elim (hiab h)
    · rfl
  refine ⟨card_insert_of_notMem hnotMem, fun T hT ↦ ?_, fun T hT ↦ ?_, fun T₁ h1 T₂ h2 hne ↦ ?_⟩
  · rcases mem_insert.mp hT with rfl | hTr
    · intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (hrest_sub T hTr).trans (insert_subset_insert u
        ((subset_insert b U_rest).trans (subset_insert a _)))
  · rcases mem_insert.mp hT with rfl | hTr
    · exact ⟨by simp, hclq0, hcap0⟩
    · exact hrest_prop T hTr
  · rcases mem_insert.mp h1 with rfl | h1r <;> rcases mem_insert.mp h2 with rfl | h2r
    · exact False.elim (hne rfl)
    · exact hinter0 T₂ h2r
    · rw [inter_comm]; exact hinter0 T₁ h1r
    · exact hrest_int T₁ h1r T₂ h2r hne

/-- Pure-apex matching gluing on `IsSubStrictOneFlip G u A x₀ y₀` when `s(x₀, y₀)` itself is
covered by one of the apex triangles (`{u, x₀, y₀} ∈ P`, Case 3c-i `L1384`). -/
private lemma fpack_subStrict_apex_covering_chord {G : SimpleGraph V} {u x₀ y₀ : V}
    {A : Fin 5 → Finset V} (hsub : IsSubStrictOneFlip G u A x₀ y₀)
    (hge3 : ∀ i : Fin 5, 3 ≤ (A i).card)
    (hle6 : ∀ i : Fin 5, (A i).card ≤ 6)
    (hdiff1 : ∀ i j : Fin 5, (A i).card ≤ (A j).card + 1)
    {P : Finset (Finset V)}
    (hP_prop : ∀ T ∈ P, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
      ∀ i : Fin 5, (T ∩ A i).card ≤ 1)
    (hP_int : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u})
    (hxy_cov : s(x₀, y₀) ∈ P.biUnion triangleEdges) :
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * (P.card : ℝ) ≤ fpack G := by
  classical
  have hP_edisj : ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triangleEdges T₁) (triangleEdges T₂) :=
    fun T₁ h1 T₂ h2 hne ↦ disjoint_triangleEdges_of_inter_le_one
      ((Finset.card_le_card (hP_int T₁ h1 T₂ h2 hne)).trans (le_of_eq (card_singleton u)))
  let P_R := P.filter (fun T ↦ G.IsNClique 3 T)
  let P_B := P.filter (fun T ↦ Gᶜ.IsNClique 3 T)
  have hPRB_union : P_R ∪ P_B = P := by
    ext T; simp only [P_R, P_B, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hT ↦ (hP_prop T hT).2.1.elim (fun h ↦ Or.inl ⟨hT, h⟩) (fun h ↦ Or.inr ⟨hT, h⟩)⟩
  have hPRB_disj : Disjoint P_R P_B := by
    rw [Finset.disjoint_left]; intro T hR hB
    obtain ⟨a, b, _, hab, _, _, rfl⟩ := is3Clique_iff.mp (mem_filter.mp hR).2
    exact ((compl_adj G a b).mp ((mem_filter.mp hB).2.1 (by simp) (by simp) (G.ne_of_adj hab))).2 hab
  have hPRB_card : P_R.card + P_B.card = P.card := by
    rw [← card_union_of_disjoint hPRB_disj, hPRB_union]
  let E_used := (P_R ∪ P_B).biUnion triangleEdges
  have hxy_used : s(x₀, y₀) ∈ E_used := by dsimp only [E_used]; rwa [hPRB_union]
  have hmatch : ∀ {a b : Fin 5}, a ≠ b → IsEdgeMatching (crossEdges (A a) (A b) ∩ E_used) := by
    intro a b hab
    dsimp only [E_used]; rw [hPRB_union]
    refine (isEdgeMatching_of_apex_triangles
      (fun T hT ↦ (hP_prop T hT).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2))
      (fun T hT ↦ (hP_prop T hT).1) hP_edisj).mono fun e he ↦ ?_
    rcases mem_inter.mp he with ⟨hec, heu⟩
    refine mem_filter.mpr ⟨heu, fun hu_in ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases (mem_crossEdges_iff (hsub.1.2.2.1 a b hab)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases Sym2.mem_iff.mp hu_in with rfl | rfl
      · exact hsub.1.2.1 a hx
      · exact hsub.1.2.1 b hy
      · exact hsub.1.2.1 b hx
      · exact hsub.1.2.1 a hy
  let E_R (i : Fin 5) := crossEdges (A i) (A (i + 1)) \ (crossEdges (A i) (A (i + 1)) ∩ E_used)
  let E_B (j : Fin 5) := crossEdges (A (2 * j)) (A (2 * (j + 1))) \
    (crossEdges (A (2 * j)) (A (2 * (j + 1))) ∩ E_used)
  have hexR : ∀ i : Fin 5, ∃ w, IsCrossHalfPacking (A i) (A (i + 1)) (E_R i) w := fun i ↦
    prop_AB_matching (hsub.1.2.2.1 i (i + 1) (fin5_ne_add_one i))
      (hge3 i) (hge3 (i + 1)) (hle6 i) (hle6 (i + 1))
      (hdiff1 i (i + 1)) (hdiff1 (i + 1) i) inter_subset_left (hmatch (fin5_ne_add_one i))
  have hexB : ∀ j : Fin 5, ∃ w, IsCrossHalfPacking (A (2 * j)) (A (2 * (j + 1))) (E_B j) w := fun j ↦
    prop_AB_matching (hsub.1.2.2.1 _ _ (doubleEquivFin5.injective.ne (fin5_ne_add_one j)))
      (hge3 _) (hge3 _) (hle6 _) (hle6 _)
      (hdiff1 _ _) (hdiff1 _ _) inter_subset_left
      (hmatch (doubleEquivFin5.injective.ne (fin5_ne_add_one j)))
  have hlow := fpack_pentagon_gluing_lower G A hsub.1.2.2.1 P_R P_B
    (fun T hT ↦ (mem_filter.mp hT).2) (fun T hT ↦ (mem_filter.mp hT).2)
    (fun T₁ h1 T₂ h2 hne ↦ hP_edisj T₁ (mem_filter.mp h1).1 T₂ (mem_filter.mp h2).1 hne)
    (fun T₁ h1 T₂ h2 hne ↦ hP_edisj T₁ (mem_filter.mp h1).1 T₂ (mem_filter.mp h2).1 hne)
    (fun T hT i ↦ disjoint_triangleEdges_intraEdges_of_inter_le_one
      ((hP_prop T (hPRB_union ▸ hT)).2.2 i))
    E_R E_B
    (fun i e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      refine ⟨hec, ?_, fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 i (i + 1) (fin5_ne_add_one i))).mp hec with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hsub.2.2.2.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) x hx y hy
        · exact (hsub.2.2.2.2.1 i (i + 1) (Or.inl (fin5_add_one_sub i)) y hy x hx).symm)
    (fun j e he ↦ by
      rcases mem_sdiff.mp he with ⟨hec, hnot⟩
      have hnot_u : e ∉ E_used := fun hu ↦ hnot (mem_inter.mpr ⟨hec, hu⟩)
      have hne_xy : e ≠ s(x₀, y₀) := fun hEq ↦ hnot_u (hEq ▸ hxy_used)
      refine ⟨hec, ?_, hnot_u⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hjj : 2 * j ≠ 2 * (j + 1) := doubleEquivFin5.injective.ne (fin5_ne_add_one j)
        rcases (mem_crossEdges_iff (hsub.1.2.2.1 _ _ hjj)).mp hec with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne,
            hsub.2.2.2.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) x hx y hy hne_xy⟩
        · have hne : x ≠ y := fun h ↦ Finset.disjoint_right.mp (hsub.1.2.2.1 _ _ hjj) hx (h ▸ hy)
          exact (compl_adj G x y).mpr ⟨hne, fun hadj ↦
            hsub.2.2.2.2.2 _ _ (Or.inl (fin5_two_mul_add_one_sub j)) y hy x hx
              (by rw [Sym2.eq_swap]; exact hne_xy) hadj.symm⟩)
    (fiveCyclePacking_of_pairwise hsub.1.2.2.1 (fun _ ↦ sdiff_subset)
      (fun i ↦ Classical.choose_spec (hexR i)))
    (fiveCyclePacking_of_pairwise
      (fun j₁ j₂ hne ↦ hsub.1.2.2.1 _ _ (doubleEquivFin5.injective.ne hne))
      (fun _ ↦ sdiff_subset) (fun j ↦ Classical.choose_spec (hexB j)))
  rw [hPRB_card] at hlow; push_cast at hlow ⊢; linarith

/-- Exclusion of exact 0-flip pentagon blow-ups when re-apexing `(G, u, A)` at `y₀` into a
sub-pentagon `B` with `B 3 = A 3` and `B 4 = A 4` (`2 ≤ |A 4|`). -/
private lemma not_isPentagonBlowup_reapex_y0 {G : SimpleGraph V} {u x₀ y₀ : V}
    {A B : Fin 5 → Finset V} (hsub : IsSubStrictOneFlip G u A x₀ y₀)
    (hB : IsSubPartition y₀ B) (hB3 : B 3 = A 3) (hB4 : B 4 = A 4)
    (h4_ge2 : 2 ≤ (A 4).card) (k : Fin 5) :
    ¬ IsPentagonBlowup G (extendPart B k) := by
  intro hp
  have hx₀B : x₀ ∈ B 4 := hB4 ▸ hsub.2.1
  obtain ⟨x', hx'_er⟩ := Finset.card_pos.mp
    (by rw [card_erase_of_mem hsub.2.1]; omega : 0 < ((A 4).erase x₀).card)
  have hx'B : x' ∈ B 4 := hB4 ▸ (mem_erase.mp hx'_er).2
  have hx'_ne : x' ≠ x₀ := (mem_erase.mp hx'_er).1
  have hyx' : ¬ G.Adj x' y₀ := by
    refine hsub.2.2.2.2.2 4 1 (Or.inl (by decide)) x' (mem_erase.mp hx'_er).2 y₀ hsub.2.2.1 ?_
    intro hEq; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hx'_ne h1
    · exact (G.ne_of_adj hsub.2.2.2.1) h2.symm
  have hnot23 : ¬ ((4 : Fin 5) - k = 2 ∨ (4 : Fin 5) - k = 3) := by
    intro h23
    refine hp.2.2 y₀ x₀ ?_ hsub.2.2.2.1.symm
    rwa [extendPart_apex hB k, extendPart_of_mem hB k hx₀B]
  have hnot14 : ¬ ((4 : Fin 5) - k = 1 ∨ (4 : Fin 5) - k = 4) := by
    intro h14
    refine hyx' (hp.2.1 y₀ x' ?_).symm
    rwa [extendPart_apex hB k, extendPart_of_mem hB k hx'B]
  have hk4 : k = 4 := by clear * - hnot23 hnot14; revert k hnot23 hnot14; decide
  subst hk4
  obtain ⟨z₃, hz₃A⟩ := hsub.1.1 3
  have hz₃B : z₃ ∈ B 3 := hB3 ▸ hz₃A
  have hyz₃ : ¬ G.Adj y₀ z₃ := by
    refine hsub.2.2.2.2.2 1 3 (Or.inl (by decide)) y₀ hsub.2.2.1 z₃ hz₃A ?_
    intro hEq; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (G.ne_of_adj hsub.2.2.2.1) h1.symm
    · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 4 (by decide)) hz₃A (h2 ▸ hsub.2.1)
  exact hyz₃ (hp.2.1 y₀ z₃ (by
    rw [extendPart_apex hB 4, extendPart_of_mem hB 4 hz₃B]; exact Or.inr (by decide)))

/-- Transfers the conclusion of `lem_pentagon_balanced_mistake` from the reflected configuration
`(fun k ↦ A (-k), y₀, x₀)` back to `(A, x₀, y₀)`. -/
private lemma refl_balanced_mistake_out {G : SimpleGraph V} {u : V} {A : Fin 5 → Finset V}
    (hA : IsSubPartition u A) {t : ℕ}
    (hout :
      (∃ (p : V → Fin 5) (j₀ : Fin 5),
        (A (-j₀)).card = t ∧
        blobMultiset p = blobMultiset (extendPart (fun k ↦ A (-k)) j₀) ∧
        IsOneFlipPentagonBlowup G p) ∨
      3 * ((∑ i : Fin 5, ((A (-i)).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G) :
    (∃ (p : V → Fin 5) (i₀ : Fin 5),
      (A i₀).card = t ∧
      blobMultiset p = blobMultiset (extendPart A i₀) ∧
      IsOneFlipPentagonBlowup G p) ∨
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
  rcases hout with ⟨p, j₀, hcard, hbm, h1f⟩ | hpack
  · refine Or.inl ⟨p, -j₀, hcard, ?_, h1f⟩
    rw [hbm, extendPart_refl hA j₀]
    exact blobMultiset_perm (extendPart A (-j₀)) (Equiv.neg (Fin 5))
  · right
    have hsum : (∑ i : Fin 5, ((A (-i)).card).choose 2) = ∑ i : Fin 5, ((A i).card).choose 2 :=
      Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ (fun _ ↦ rfl)
    rwa [hsum] at hpack

/-- Normalized Case 2 of `lem_pentagon_balanced_mistake` (`1` bad transversal `S` in `A_clean`,
`0` bad transversals in `A' i = A_clean i \ {S i}`, normalized by dihedral reflection so
`i₀ ∈ {2, 1}` or `i₀ = 0` with `crossEdges (A 0) (A 1) ∩ E(T') = ∅`). -/
private lemma balanced_mistake_case2_norm {G : SimpleGraph V} {u x₀ y₀ : V}
    {A : Fin 5 → Finset V} (hsub : IsSubStrictOneFlip G u A x₀ y₀)
    {t : ℕ} (ht : t = 3 ∨ t = 4)
    (hbal : ∀ i : Fin 5, t ≤ (A i).card ∧ (A i).card ≤ t + 1)
    {S : Fin 5 → V}
    (hS_A : ∀ i : Fin 5, S i ∈ A i ∧ S i ≠ x₀ ∧ S i ≠ y₀)
    {T1a T1b : Finset V}
    (hT1_ne : T1a ≠ T1b) (hT1_int : T1a ∩ T1b ⊆ {u})
    (hu1a : u ∈ T1a) (hu1b : u ∈ T1b)
    (hc1a : G.IsNClique 3 T1a ∨ Gᶜ.IsNClique 3 T1a)
    (hc1b : G.IsNClique 3 T1b ∨ Gᶜ.IsNClique 3 T1b)
    (hs1a : T1a ⊆ insert u (Finset.univ.image S))
    (hs1b : T1b ⊆ insert u (Finset.univ.image S))
    (hk1a : ∀ k : Fin 5, (T1a ∩ A k).card ≤ 1)
    (hk1b : ∀ k : Fin 5, (T1b ∩ A k).card ≤ 1)
    {i₀ : Fin 5}
    (hred' : ∀ x ∈ ((if i₀ + 1 = 1 then (A 1).erase y₀ else if i₀ + 1 = 4 then (A 4).erase x₀ else A (i₀ + 1)).erase (S (i₀ + 1))) ∪
      ((if i₀ + 4 = 1 then (A 1).erase y₀ else if i₀ + 4 = 4 then (A 4).erase x₀ else A (i₀ + 4)).erase (S (i₀ + 4))),
      G.Adj u x)
    (hblue' : ∀ x ∈ ((if i₀ + 2 = 1 then (A 1).erase y₀ else if i₀ + 2 = 4 then (A 4).erase x₀ else A (i₀ + 2)).erase (S (i₀ + 2))) ∪
      ((if i₀ + 3 = 1 then (A 1).erase y₀ else if i₀ + 3 = 4 then (A 4).erase x₀ else A (i₀ + 3)).erase (S (i₀ + 3))),
      ¬ G.Adj u x)
    (hi₀_norm : i₀ = 2 ∨ i₀ = 1 ∨
      (i₀ = 0 ∧ crossEdges (A 0) (A 1) ∩ ({T1a, T1b} : Finset (Finset V)).biUnion triangleEdges = ∅)) :
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
  classical
  let A_clean (i : Fin 5) : Finset V :=
    if i = 1 then (A 1).erase y₀ else if i = 4 then (A 4).erase x₀ else A i
  let A' (i : Fin 5) : Finset V := (A_clean i).erase (S i)
  have hS_Ac : ∀ i : Fin 5, S i ∈ A_clean i := by
    intro i; dsimp only [A_clean]; split_ifs with h1 h4
    · subst h1; exact mem_erase.mpr ⟨(hS_A 1).2.2, (hS_A 1).1⟩
    · subst h4; exact mem_erase.mpr ⟨(hS_A 4).2.1, (hS_A 4).1⟩
    · exact (hS_A i).1
  have hA'_sub : ∀ i : Fin 5, A' i ⊆ A i := by
    intro i; refine (erase_subset _ _).trans ?_
    dsimp only [A_clean]; split_ifs with h1 h4
    · subst h1; exact erase_subset _ _
    · subst h4; exact erase_subset _ _
    · exact Subset.refl _
  have hA'_card_eq : ∀ i : Fin 5,
      ((i = 1 ∨ i = 4) ∧ (A' i).card = (A i).card - 2) ∨
      (i ≠ 1 ∧ i ≠ 4 ∧ (A' i).card = (A i).card - 1) := by
    intro i
    by_cases h1 : i = 1
    · subst h1; left; refine ⟨Or.inl rfl, ?_⟩
      have hSAc := hS_Ac 1
      simp only [A', A_clean, ↓reduceIte] at hSAc ⊢
      rw [card_erase_of_mem hSAc, card_erase_of_mem hsub.2.2.1]; omega
    · by_cases h4 : i = 4
      · subst h4; left; refine ⟨Or.inr rfl, ?_⟩
        have h41 : (4 : Fin 5) ≠ 1 := by decide
        have hSAc := hS_Ac 4
        simp only [A', A_clean, h41, ↓reduceIte] at hSAc ⊢
        rw [card_erase_of_mem hSAc, card_erase_of_mem hsub.2.1]; omega
      · right; refine ⟨h1, h4, ?_⟩
        have hSAc := hS_Ac i
        simp only [A', A_clean, h1, h4, ↓reduceIte] at hSAc ⊢
        rw [card_erase_of_mem hSAc]
  have hx_not_A' : ∀ i : Fin 5, x₀ ∉ A' i := by
    intro i hm
    by_cases h4 : i = 4
    · subst h4; have h41 : (4 : Fin 5) ≠ 1 := by decide
      simp only [A', A_clean, h41, ↓reduceIte, mem_erase] at hm; exact hm.2.1 rfl
    · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 i (Ne.symm h4)) hsub.2.1 (hA'_sub i hm)
  have hy_not_A' : ∀ i : Fin 5, y₀ ∉ A' i := by
    intro i hm
    by_cases h1 : i = 1
    · subst h1; simp only [A', A_clean, ↓reduceIte, mem_erase] at hm; exact hm.2.1 rfl
    · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 i (Ne.symm h1)) hsub.2.2.1 (hA'_sub i hm)
  have hS_disj_A' : ∀ i : Fin 5, Disjoint (Finset.univ.image S) (A' i) := by
    intro i; rw [Finset.disjoint_left]
    intro z hzS hzi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hzS
    by_cases hij : j = i
    · subst hij; exact (mem_erase.mp hzi).1 rfl
    · exact Finset.disjoint_left.mp (hsub.1.2.2.1 j i hij) (hS_A j).1 (hA'_sub i hzi)
  have hx_not_S : x₀ ∉ Finset.univ.image S := by
    intro hm; obtain ⟨j, _, hEq⟩ := mem_image.mp hm; exact (hS_A j).2.1 hEq
  have hy_not_S : y₀ ∉ Finset.univ.image S := by
    intro hm; obtain ⟨j, _, hEq⟩ := mem_image.mp hm; exact (hS_A j).2.2 hEq
  -- Helper merging `{T1a, T1b}` with any packing `P2` supported on `insert u U2` (`Disjoint (image S) U2`):
  let T12 : Finset (Finset V) := {T1a, T1b}
  have hT12_card : T12.card = 2 := card_pair hT1_ne
  have hmerge_T12 : ∀ {P2 : Finset (Finset V)} {U2 : Finset V},
      Disjoint (Finset.univ.image S) U2 →
      (∀ T ∈ P2, T ⊆ insert u U2) →
      (∀ T ∈ P2, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧ ∀ j : Fin 5, (T ∩ A j).card ≤ 1) →
      (∀ T₁ ∈ P2, ∀ T₂ ∈ P2, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) →
      (T12 ∪ P2).card = P2.card + 2 ∧
      (∀ T ∈ T12 ∪ P2, T ⊆ insert u (Finset.univ.image S ∪ U2)) ∧
      (∀ T ∈ T12 ∪ P2, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧ ∀ j : Fin 5, (T ∩ A j).card ≤ 1) ∧
      (∀ T₁ ∈ T12 ∪ P2, ∀ T₂ ∈ T12 ∪ P2, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u}) := by
    intro P2 U2 hdSU hP2_sub hP2_prop hP2_int
    have hinter12 : ∀ Ta ∈ T12, ∀ Tb ∈ P2, Ta ∩ Tb ⊆ {u} := by
      intro Ta hTa Tb hTb z hz
      rcases mem_inter.mp hz with ⟨za, zb⟩
      have hsa : Ta ⊆ insert u (Finset.univ.image S) := by
        simp only [T12, mem_insert, mem_singleton] at hTa; rcases hTa with rfl | rfl <;> assumption
      rcases mem_insert.mp (hsa za) with rfl | zS
      · exact mem_singleton_self _
      · rcases mem_insert.mp (hP2_sub Tb hTb zb) with rfl | zU
        · exact mem_singleton_self _
        · exact False.elim (Finset.disjoint_left.mp hdSU zS zU)
    have hdisj : Disjoint T12 P2 := by
      rw [Finset.disjoint_left]; intro T h1 h2
      have hsub_u : T ⊆ {u} := by simpa using hinter12 T h1 T h2
      have hc3 : T.card = 3 := (hP2_prop T h2).2.1.elim (fun h ↦ h.2) (fun h ↦ h.2)
      have hle1 := Finset.card_le_card hsub_u; rw [card_singleton] at hle1; omega
    refine ⟨by rw [card_union_of_disjoint hdisj, hT12_card]; omega,
      fun T hT ↦ ?_, fun T hT ↦ ?_, fun T₁ h1 T₂ h2 hne ↦ ?_⟩
    · rcases mem_union.mp hT with h1 | h2
      · simp only [T12, mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact hs1a.trans (insert_subset_insert u subset_union_left)
        · exact hs1b.trans (insert_subset_insert u subset_union_left)
      · exact (hP2_sub T h2).trans (insert_subset_insert u subset_union_right)
    · rcases mem_union.mp hT with h1 | h2
      · simp only [T12, mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact ⟨hu1a, hc1a, hk1a⟩
        · exact ⟨hu1b, hc1b, hk1b⟩
      · exact hP2_prop T h2
    · rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
      · simp only [T12, mem_insert, mem_singleton] at h1a h2a
        rcases h1a with rfl | rfl <;> rcases h2a with rfl | rfl
        · exact False.elim (hne rfl)
        · exact hT1_int
        · rw [inter_comm]; exact hT1_int
        · exact False.elim (hne rfl)
      · exact hinter12 T₁ h1a T₂ h2b
      · rw [inter_comm]; exact hinter12 T₂ h2a T₁ h1b
      · exact hP2_int T₁ h1b T₂ h2b hne
  have hA'0_ge2 : 2 ≤ (A' 0).card := by
    rcases hA'_card_eq 0 with ⟨h, _⟩ | ⟨_, _, heq⟩
    · exact absurd h (by decide)
    · have := (hbal 0).1; omega
  obtain ⟨z₀, hz₀'⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hA'0_ge2)
  have hz₀ : z₀ ∈ A 0 := hA'_sub 0 hz₀'
  have hz₀_not_S : z₀ ∉ Finset.univ.image S := Finset.disjoint_right.mp (hS_disj_A' 0) hz₀'
  rcases hi₀_norm with rfl | rfl | ⟨rfl, h01_T12_emp⟩
  · -- Subcase 2a (`i₀ = 2`):
    have hA'2_ge : t - 1 ≤ (A' 2).card := by
      rcases hA'_card_eq 2 with ⟨h, _⟩ | ⟨_, _, heq⟩
      · exact absurd h (by decide)
      · have := (hbal 2).1; omega
    obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := Finset.exists_subset_card_eq hA'2_ge
    let W_R := A' 3 ∪ A' 1
    let W_B := A' 4 ∪ (A' 0).erase z₀
    have hWR_ge : V₀.card ≤ W_R.card := by
      rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 3 1 (by decide)).mono (hA'_sub 3) (hA'_sub 1))]
      rcases hA'_card_eq 3 with ⟨h, _⟩ | ⟨_, _, c3⟩
      · exact absurd h (by decide)
      · rcases hA'_card_eq 1 with ⟨_, c1⟩ | ⟨h, _, _⟩
        · have := (hbal 3).1; have := (hbal 1).1; omega
        · exact absurd rfl h
    have hWB_ge : V₀.card ≤ W_B.card := by
      rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 4 0 (by decide)).mono (hA'_sub 4)
        ((erase_subset _ _).trans (hA'_sub 0))), card_erase_of_mem hz₀']
      rcases hA'_card_eq 4 with ⟨_, c4⟩ | ⟨_, h, _⟩
      · rcases hA'_card_eq 0 with ⟨h, _⟩ | ⟨_, _, c0⟩
        · exact absurd h (by decide)
        · have := (hbal 4).1; have := (hbal 0).1; omega
      · exact absurd rfl h
    obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 2
      (hV₀_sub.trans (hA'_sub 2))
      (show W_R ⊆ A (2 + 1) ∪ A (2 + 4) from union_subset_union (hA'_sub 3) (hA'_sub 1))
      (show W_B ⊆ A (2 + 2) ∪ A (2 + 3) from union_subset_union (hA'_sub 4)
        ((erase_subset _ _).trans (hA'_sub 0)))
      (fun hx ↦ by
        rcases mem_union.mp hx with hV | hB
        · exact hx_not_A' 2 (hV₀_sub hV)
        · rcases mem_union.mp hB with h4 | h0
          · exact hx_not_A' 4 h4
          · exact hx_not_A' 0 (erase_subset _ _ h0))
      (fun w hw ↦ hred' w (by simpa [W_R, A', A_clean] using hw))
      (fun w hw ↦ hblue' w (by
        rcases mem_union.mp hw with h4 | h0
        · exact mem_union_left _ (by simpa [A', A_clean] using h4)
        · exact mem_union_right _ (by simpa [A', A_clean] using erase_subset _ _ h0)))
      hWR_ge hWB_ge
    have hdSU : Disjoint (Finset.univ.image S) (V₀ ∪ W_R ∪ W_B) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨(hS_disj_A' 2).mono_right hV₀_sub,
        Finset.disjoint_union_right.mpr ⟨hS_disj_A' 3, hS_disj_A' 1⟩⟩,
        Finset.disjoint_union_right.mpr ⟨hS_disj_A' 4, (hS_disj_A' 0).mono_right (erase_subset _ _)⟩⟩
    obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := hmerge_T12 hdSU
      (fun T hT ↦ (hPs_p T hT).2.2.1)
      (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩)
      hPs_i
    have hnot_xyz : ∀ T ∈ T12 ∪ P_star, x₀ ∉ T ∧ y₀ ∉ T ∧ z₀ ∉ T := by
      intro T hT
      have hs := hPu_s T hT
      refine ⟨fun hx ↦ ?_, fun hy ↦ ?_, fun hz ↦ ?_⟩
      · rcases mem_insert.mp (hs hx) with h | hp
        · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
        · simp only [W_R, W_B, mem_union] at hp
          rcases hp with hS | ((hV | (h3 | h1)) | (h4 | h0))
          · exact hx_not_S hS
          · exact hx_not_A' 2 (hV₀_sub hV)
          · exact hx_not_A' 3 h3
          · exact hx_not_A' 1 h1
          · exact hx_not_A' 4 h4
          · exact hx_not_A' 0 (erase_subset _ _ h0)
      · rcases mem_insert.mp (hs hy) with h | hp
        · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
        · simp only [W_R, W_B, mem_union] at hp
          rcases hp with hS | ((hV | (h3 | h1)) | (h4 | h0))
          · exact hy_not_S hS
          · exact hy_not_A' 2 (hV₀_sub hV)
          · exact hy_not_A' 3 h3
          · exact hy_not_A' 1 h1
          · exact hy_not_A' 4 h4
          · exact hy_not_A' 0 (erase_subset _ _ h0)
      · rcases mem_insert.mp (hs hz) with h | hp
        · exact hsub.1.2.1 0 (h ▸ hz₀)
        · simp only [W_R, W_B, mem_union] at hp
          rcases hp with hS | ((hV | (h3 | h1)) | (h4 | h0))
          · exact hz₀_not_S hS
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (hA'_sub 2 (hV₀_sub hV))
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ (hA'_sub 3 h3)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (hA'_sub 1 h1)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (hA'_sub 4 h4)
          · exact (mem_erase.mp h0).1 rfl
    exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
      (by rw [hPu_c, hPs_c, hV₀_card]; omega) hPu_p hPu_i
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
          (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
          (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
          (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
          (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
          (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
          (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he⟩)
  · -- Subcase 2b (`i₀ = 1`): `V₀ ⊆ insert y₀ (A' 1)` of card `t - 1`, `W_R := A' 2`, `W_B := A' 3`:
    have hyA'1 : t - 1 ≤ (insert y₀ (A' 1)).card := by
      rw [card_insert_of_notMem (hy_not_A' 1)]
      rcases hA'_card_eq 1 with ⟨_, c1⟩ | ⟨h, _, _⟩
      · have := (hbal 1).1; omega
      · exact absurd rfl h
    obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := Finset.exists_subset_card_eq hyA'1
    have hV₀_A1 : V₀ ⊆ A 1 := hV₀_sub.trans (insert_subset_iff.mpr ⟨hsub.2.2.1, hA'_sub 1⟩)
    have hA'2_ge : V₀.card ≤ (A' 2).card := by
      rw [hV₀_card]
      rcases hA'_card_eq 2 with ⟨h, _⟩ | ⟨_, _, c2⟩
      · exact absurd h (by decide)
      · have := (hbal 2).1; omega
    have hA'3_ge : V₀.card ≤ (A' 3).card := by
      rw [hV₀_card]
      rcases hA'_card_eq 3 with ⟨h, _⟩ | ⟨_, _, c3⟩
      · exact absurd h (by decide)
      · have := (hbal 3).1; omega
    obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 1
      hV₀_A1
      (show A' 2 ⊆ A (1 + 1) ∪ A (1 + 4) from (hA'_sub 2).trans subset_union_left)
      (show A' 3 ⊆ A (1 + 2) ∪ A (1 + 3) from (hA'_sub 3).trans subset_union_left)
      (fun hx ↦ by
        rcases mem_union.mp hx with hV | h3
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (hV₀_A1 hV)
        · exact hx_not_A' 3 h3)
      (fun w hw ↦ hred' w (mem_union_left _ (by simpa [A', A_clean] using hw)))
      (fun w hw ↦ hblue' w (mem_union_left _ (by simpa [A', A_clean] using hw)))
      hA'2_ge hA'3_ge
    have hdSU : Disjoint (Finset.univ.image S) (V₀ ∪ A' 2 ∪ A' 3) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨?_, hS_disj_A' 2⟩, hS_disj_A' 3⟩
      refine (Finset.disjoint_insert_right.mpr ⟨hy_not_S, hS_disj_A' 1⟩).mono_right hV₀_sub
    obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := hmerge_T12 hdSU
      (fun T hT ↦ (hPs_p T hT).2.2.1)
      (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩)
      hPs_i
    have hnot_xz : ∀ T ∈ T12 ∪ P_star, x₀ ∉ T ∧ z₀ ∉ T := by
      intro T hT
      have hs := hPu_s T hT
      refine ⟨fun hx ↦ ?_, fun hz ↦ ?_⟩
      · rcases mem_insert.mp (hs hx) with h | hp
        · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
        · simp only [mem_union] at hp
          rcases hp with hS | ((hV | h2) | h3)
          · exact hx_not_S hS
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (hV₀_A1 hV)
          · exact hx_not_A' 2 h2
          · exact hx_not_A' 3 h3
      · rcases mem_insert.mp (hs hz) with h | hp
        · exact hsub.1.2.1 0 (h ▸ hz₀)
        · simp only [mem_union] at hp
          rcases hp with hS | ((hV | h2) | h3)
          · exact hz₀_not_S hS
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (hV₀_A1 hV)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (hA'_sub 2 h2)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ (hA'_sub 3 h3)
    have hy_erase_disj : ∀ (b : Fin 5), (b = 0 ∨ b = 4) →
        ∀ T ∈ T12 ∪ P_star, y₀ ∈ T → Disjoint (T.erase y₀) (A b ∪ A 1) := by
      intro b hb T hT hyT
      rcases mem_union.mp hT with h12 | hPs
      · exfalso
        have hsa : T ⊆ insert u (Finset.univ.image S) := by
          simp only [T12, mem_insert, mem_singleton] at h12; rcases h12 with rfl | rfl <;> assumption
        rcases mem_insert.mp (hsa hyT) with h | hyS
        · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
        · exact hy_not_S hyS
      · -- Since `y₀ ∉ insert u (A' 2 ∪ A' 3)`, `y₀ ∈ V₀`, and `(T ∩ V₀).card = 1` forces `T.erase y₀ ⊆ insert u (A' 2 ∪ A' 3)`!
        rw [Finset.disjoint_left]
        intro z hze hzb1
        rcases mem_erase.mp hze with ⟨hzy, hzT⟩
        have hyV : y₀ ∈ V₀ := by
          rcases mem_insert.mp ((hPs_p T hPs).2.2.1 hyT) with h | hp
          · exact False.elim (hsub.1.2.1 1 (h ▸ hsub.2.2.1))
          · simp only [mem_union] at hp
            rcases hp with (hV | h2) | h3
            · exact hV
            · exact False.elim (hy_not_A' 2 h2)
            · exact False.elim (hy_not_A' 3 h3)
        rcases mem_insert.mp ((hPs_p T hPs).2.2.1 hzT) with rfl | hp
        · rcases mem_union.mp hzb1 with h | h <;> exact hsub.1.2.1 _ h
        · simp only [mem_union] at hp
          rcases hp with (hzV | hz2) | hz3
          · exact hzy (Finset.card_le_one.mp (le_of_eq (hPs_p T hPs).2.2.2.1)
              z (mem_inter.mpr ⟨hzT, hzV⟩) y₀ (mem_inter.mpr ⟨hyT, hyV⟩))
          · rcases mem_union.mp hzb1 with hzb | hz1
            · exact Finset.disjoint_left.mp
                (hsub.1.2.2.1 2 b (by rcases hb with rfl | rfl <;> decide)) (hA'_sub 2 hz2) hzb
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) (hA'_sub 2 hz2) hz1
          · rcases mem_union.mp hzb1 with hzb | hz1
            · exact Finset.disjoint_left.mp
                (hsub.1.2.2.1 3 b (by rcases hb with rfl | rfl <;> decide)) (hA'_sub 3 hz3) hzb
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 1 (by decide)) (hA'_sub 3 hz3) hz1
    exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
      (by rw [hPu_c, hPs_c, hV₀_card]; omega) hPu_p hPu_i
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
          (fun T hT hx ↦ False.elim ((hnot_xz T hT).1 hx)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
          (hy_erase_disj 4 (Or.inr rfl)) e he⟩)
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
          (fun T hT hz ↦ False.elim ((hnot_xz T hT).2 hz)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
          (hy_erase_disj 0 (Or.inl rfl)) e he⟩)
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
          (fun T hT hz ↦ False.elim ((hnot_xz T hT).2 hz)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
          (fun T hT hx ↦ False.elim ((hnot_xz T hT).1 hx)) e he⟩)
  · -- Subcase 2c (`i₀ = 0`, `crossEdges (A 0) (A 1) ∩ T12.biUnion triangleEdges = ∅`):
    have hA'0_eq : (A' 0).card = (A 0).card - 1 := by
      rcases hA'_card_eq 0 with ⟨h, _⟩ | ⟨_, _, c0⟩
      · exact absurd h (by decide)
      · exact c0
    have hA'1_eq : (A' 1).card = (A 1).card - 2 := by
      rcases hA'_card_eq 1 with ⟨_, c1⟩ | ⟨h, _, _⟩
      · exact c1
      · exact absurd rfl h
    have hA'4_eq : (A' 4).card = (A 4).card - 2 := by
      rcases hA'_card_eq 4 with ⟨_, c4⟩ | ⟨_, h, _⟩
      · exact c4
      · exact absurd rfl h
    have hA'2_eq : (A' 2).card = (A 2).card - 1 := by
      rcases hA'_card_eq 2 with ⟨h, _⟩ | ⟨_, _, c2⟩
      · exact absurd h (by decide)
      · exact c2
    have hA'3_eq : (A' 3).card = (A 3).card - 1 := by
      rcases hA'_card_eq 3 with ⟨h, _⟩ | ⟨_, _, c3⟩
      · exact absurd h (by decide)
      · exact c3
    by_cases hA0_t1 : (A 0).card = t + 1
    · -- `|A 0| = t + 1`: `V₀ := (A' 0).erase z₀` (`card = t - 1`), `W_R := A' 1 ∪ A' 4`, `W_B := A' 2 ∪ A' 3`:
      let V₀ := (A' 0).erase z₀
      have hV₀_card : V₀.card = t - 1 := by rw [card_erase_of_mem hz₀', hA'0_eq, hA0_t1]; omega
      let W_R := A' 1 ∪ A' 4
      let W_B := A' 2 ∪ A' 3
      have hWR_ge : V₀.card ≤ W_R.card := by
        rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 1 4 (by decide)).mono (hA'_sub 1) (hA'_sub 4)),
          hA'1_eq, hA'4_eq]
        have := (hbal 1).1; have := (hbal 4).1; omega
      have hWB_ge : V₀.card ≤ W_B.card := by
        rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 2 3 (by decide)).mono (hA'_sub 2) (hA'_sub 3)),
          hA'2_eq, hA'3_eq]
        have := (hbal 2).1; have := (hbal 3).1; omega
      obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 0
        ((erase_subset _ _).trans (hA'_sub 0))
        (show W_R ⊆ A (0 + 1) ∪ A (0 + 4) from union_subset_union (hA'_sub 1) (hA'_sub 4))
        (show W_B ⊆ A (0 + 2) ∪ A (0 + 3) from union_subset_union (hA'_sub 2) (hA'_sub 3))
        (fun hx ↦ by
          rcases mem_union.mp hx with hV | hB
          · exact hx_not_A' 0 (erase_subset _ _ hV)
          · rcases mem_union.mp hB with h2 | h3
            · exact hx_not_A' 2 h2
            · exact hx_not_A' 3 h3)
        (fun w hw ↦ hred' w (by simpa [W_R, A', A_clean] using hw))
        (fun w hw ↦ hblue' w (by simpa [W_B, A', A_clean] using hw))
        hWR_ge hWB_ge
      have hdSU : Disjoint (Finset.univ.image S) (V₀ ∪ W_R ∪ W_B) := by
        rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨(hS_disj_A' 0).mono_right (erase_subset _ _),
          Finset.disjoint_union_right.mpr ⟨hS_disj_A' 1, hS_disj_A' 4⟩⟩,
          Finset.disjoint_union_right.mpr ⟨hS_disj_A' 2, hS_disj_A' 3⟩⟩
      obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := hmerge_T12 hdSU
        (fun T hT ↦ (hPs_p T hT).2.2.1)
        (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩)
        hPs_i
      have hnot_xyz : ∀ T ∈ T12 ∪ P_star, x₀ ∉ T ∧ y₀ ∉ T ∧ z₀ ∉ T := by
        intro T hT; have hs := hPu_s T hT
        refine ⟨fun hx ↦ ?_, fun hy ↦ ?_, fun hz ↦ ?_⟩
        · rcases mem_insert.mp (hs hx) with h | hp
          · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
          · simp only [V₀, W_R, W_B, mem_union] at hp
            rcases hp with hS | ((h0 | (h1 | h4)) | (h2 | h3))
            · exact hx_not_S hS
            · exact hx_not_A' 0 (erase_subset _ _ h0)
            · exact hx_not_A' 1 h1
            · exact hx_not_A' 4 h4
            · exact hx_not_A' 2 h2
            · exact hx_not_A' 3 h3
        · rcases mem_insert.mp (hs hy) with h | hp
          · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
          · simp only [V₀, W_R, W_B, mem_union] at hp
            rcases hp with hS | ((h0 | (h1 | h4)) | (h2 | h3))
            · exact hy_not_S hS
            · exact hy_not_A' 0 (erase_subset _ _ h0)
            · exact hy_not_A' 1 h1
            · exact hy_not_A' 4 h4
            · exact hy_not_A' 2 h2
            · exact hy_not_A' 3 h3
        · rcases mem_insert.mp (hs hz) with h | hp
          · exact hsub.1.2.1 0 (h ▸ hz₀)
          · simp only [V₀, W_R, W_B, mem_union] at hp
            rcases hp with hS | ((h0 | (h1 | h4)) | (h2 | h3))
            · exact hz₀_not_S hS
            · exact (mem_erase.mp h0).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (hA'_sub 1 h1)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (hA'_sub 4 h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (hA'_sub 2 h2)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ (hA'_sub 3 h3)
      exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
        (by rw [hPu_c, hPs_c, hV₀_card]; omega) hPu_p hPu_i
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
            (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
            (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
            (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
            (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
            (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
            (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he⟩)
    · -- `|A 0| = t`: `V₀ := (A' 0).erase z₀` (`card = t - 2`):
      have hA0_t : (A 0).card = t := by have := hbal 0; omega
      let V₀ := (A' 0).erase z₀
      have hV₀_card : V₀.card = t - 2 := by rw [card_erase_of_mem hz₀', hA'0_eq, hA0_t]; omega
      by_cases huz₀ : G.Adj u z₀
      · -- `u z₀` is RED: pair `z₀` with `w_z ∈ A' 1`, and `V₀` into `W_R := A' 4`, `W_B := A' 2 ∪ A' 3`!
        obtain ⟨w_z, hw_z⟩ := Finset.card_pos.mp
          (by rw [hA'1_eq]; have := (hbal 1).1; omega : 0 < (A' 1).card)
        have hTuz_clq : G.IsNClique 3 ({u, z₀, w_z} : Finset V) :=
          is3Clique_iff.mpr ⟨u, z₀, w_z, huz₀,
            hred' w_z (mem_union_left _ (by simpa [A', A_clean] using hw_z)),
            hsub.2.2.2.2.1 0 1 (Or.inl (by decide)) z₀ hz₀ w_z (hA'_sub 1 hw_z), rfl⟩
        obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 0
          ((erase_subset _ _).trans (hA'_sub 0))
          (show A' 4 ⊆ A (0 + 1) ∪ A (0 + 4) from (hA'_sub 4).trans subset_union_right)
          (show A' 2 ∪ A' 3 ⊆ A (0 + 2) ∪ A (0 + 3) from union_subset_union (hA'_sub 2) (hA'_sub 3))
          (fun hx ↦ by
            rcases mem_union.mp hx with hV | hB
            · exact hx_not_A' 0 (erase_subset _ _ hV)
            · rcases mem_union.mp hB with h2 | h3
              · exact hx_not_A' 2 h2
              · exact hx_not_A' 3 h3)
          (fun w hw ↦ hred' w (mem_union_right _ (by simpa [A', A_clean] using hw)))
          (fun w hw ↦ hblue' w (by simpa [A', A_clean] using hw))
          (by rw [hV₀_card, hA'4_eq]; have := (hbal 4).1; omega)
          (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 2 3 (by decide)).mono (hA'_sub 2) (hA'_sub 3)),
                hA'2_eq, hA'3_eq]; have := (hbal 2).1; have := (hbal 3).1; omega)
        have hdSU : Disjoint (Finset.univ.image S) (V₀ ∪ A' 4 ∪ (A' 2 ∪ A' 3)) := by
          rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨(hS_disj_A' 0).mono_right (erase_subset _ _), hS_disj_A' 4⟩,
            Finset.disjoint_union_right.mpr ⟨hS_disj_A' 2, hS_disj_A' 3⟩⟩
        obtain ⟨hPr_c, hPr_s, hPr_p, hPr_i⟩ := hmerge_T12 hdSU
          (fun T hT ↦ (hPs_p T hT).2.2.1)
          (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩)
          hPs_i
        have hz_not_rest : z₀ ∉ Finset.univ.image S ∪ (V₀ ∪ A' 4 ∪ (A' 2 ∪ A' 3)) := by
          intro hm; simp only [V₀, mem_union] at hm
          rcases hm with hS | ((h0 | h4) | (h2 | h3))
          · exact hz₀_not_S hS
          · exact (mem_erase.mp h0).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (hA'_sub 4 h4)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (hA'_sub 2 h2)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ (hA'_sub 3 h3)
        have hwz_not_rest : w_z ∉ Finset.univ.image S ∪ (V₀ ∪ A' 4 ∪ (A' 2 ∪ A' 3)) := by
          intro hm; simp only [V₀, mem_union] at hm
          rcases hm with hS | ((h0 | h4) | (h2 | h3))
          · exact Finset.disjoint_left.mp (hS_disj_A' 1) hS hw_z
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) (hA'_sub 1 hw_z)
              (hA'_sub 0 (erase_subset _ _ h0))
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) (hA'_sub 1 hw_z) (hA'_sub 4 h4)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) (hA'_sub 1 hw_z) (hA'_sub 2 h2)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) (hA'_sub 1 hw_z) (hA'_sub 3 h3)
        obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
          (show (0 : Fin 5) ≠ 1 by decide) hz₀ (hA'_sub 1 hw_z) (Or.inl hTuz_clq)
          hz_not_rest hwz_not_rest hPr_s hPr_p hPr_i
        have hnot_xy : ∀ T ∈ insert ({u, z₀, w_z} : Finset V) (T12 ∪ P_star), x₀ ∉ T ∧ y₀ ∉ T := by
          intro T hT; have hs := hPu_s T hT
          refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
          · have hmem := hs hx
            simp only [V₀, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | hS | ((h0 | h4) | (h2 | h3))
            · exact hsub.1.2.1 4 hsub.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 hz₀
            · exact hx_not_A' 1 hw_z
            · exact hx_not_S hS
            · exact hx_not_A' 0 (erase_subset _ _ h0)
            · exact hx_not_A' 4 h4
            · exact hx_not_A' 2 h2
            · exact hx_not_A' 3 h3
          · have hmem := hs hy
            simp only [V₀, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | hS | ((h0 | h4) | (h2 | h3))
            · exact hsub.1.2.1 1 hsub.2.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 hz₀
            · exact hy_not_A' 1 hw_z
            · exact hy_not_S hS
            · exact hy_not_A' 0 (erase_subset _ _ h0)
            · exact hy_not_A' 4 h4
            · exact hy_not_A' 2 h2
            · exact hy_not_A' 3 h3
        have h01_rest_emp : crossEdges (A 0) (A 1) ∩ (T12 ∪ P_star).biUnion triangleEdges = ∅ := by
          rw [Finset.union_biUnion, inter_union_distrib_left, h01_T12_emp, empty_union]
          refine cross_inter_eq_empty_of_disjoint (hsub.1.2.2.1 0 1 (by decide)) fun T hT ↦ Or.inr ?_
          rw [Finset.disjoint_left]; intro z hzT hz1
          rcases mem_insert.mp ((hPs_p T hT).2.2.1 hzT) with rfl | hp
          · exact hsub.1.2.1 1 hz1
          · simp only [mem_union] at hp
            rcases hp with (h0 | h4) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) (hA'_sub 0 (erase_subset _ _ h0)) hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) (hA'_sub 4 h4) hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) (hA'_sub 2 h2) hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 1 (by decide)) (hA'_sub 3 h3) hz1
        have h01_sub : crossEdges (A 0) (A 1) ∩
            (insert ({u, z₀, w_z} : Finset V) (T12 ∪ P_star)).biUnion triangleEdges ⊆ {s(z₀, w_z)} :=
          cross_inter_insert_subset_singleton (hsub.1.2.2.1 0 1 (by decide))
            (fun hu ↦ (mem_union.mp hu).elim (hsub.1.2.1 0) (hsub.1.2.1 1)) h01_rest_emp
        exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
          (by rw [hPu_c, hPr_c, hPs_c, hV₀_card]; omega) hPu_p hPu_i
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
              (fun T hT hx ↦ False.elim ((hnot_xy T hT).1 hx)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
              (fun T hT hy ↦ False.elim ((hnot_xy T hT).2 hy)) e he⟩)
          (Or.inr ⟨fun hm ↦ by
              have hEq := mem_singleton.mp (h01_sub hm)
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hy_not_A' 1 (h2 ▸ hw_z)
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (h2 ▸ hsub.2.2.1),
            (Finset.card_le_card h01_sub).trans (by simp), hA0_t,
            fun e he ↦ by rw [mem_singleton.mp (h01_sub he)]; simp⟩)
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (fun T hT hzT ↦ by
                rcases mem_insert.mp hT with rfl | hTr
                · rw [Finset.disjoint_left]; intro z hze hz04
                  rcases mem_erase.mp hze with ⟨hzz, hzm⟩
                  simp only [mem_insert, mem_singleton, hzz, false_or] at hzm
                  rcases hzm with rfl | rfl
                  · exact (mem_union.mp hz04).elim (hsub.1.2.1 0) (hsub.1.2.1 4)
                  · exact (mem_union.mp hz04).elim
                      (Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) (hA'_sub 1 hw_z))
                      (Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) (hA'_sub 1 hw_z))
                · exact False.elim (hz_not_rest (by
                    rcases mem_insert.mp (hPr_s T hTr hzT) with h | hp
                    · exact False.elim (hsub.1.2.1 0 (h ▸ hz₀))
                    · exact hp))) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (fun T hT hx ↦ False.elim ((hnot_xy T hT).1 hx)) e he⟩)
      · -- `u z₀` is BLUE: pair `z₀` with `w_z ∈ A' 2`, and `V₀` into `W_R := A' 1 ∪ A' 4`, `W_B := ((A' 2).erase w_z) ∪ A' 3`!
        obtain ⟨w_z, hw_z⟩ := Finset.card_pos.mp
          (by rw [hA'2_eq]; have := (hbal 2).1; omega : 0 < (A' 2).card)
        have hTuz_clq : Gᶜ.IsNClique 3 ({u, z₀, w_z} : Finset V) :=
          is3Clique_iff.mpr ⟨u, z₀, w_z,
            (compl_adj G u z₀).mpr ⟨fun h ↦ hsub.1.2.1 0 (h ▸ hz₀), huz₀⟩,
            (compl_adj G u w_z).mpr ⟨fun h ↦ hsub.1.2.1 2 (h ▸ hA'_sub 2 hw_z),
              hblue' w_z (mem_union_left _ (by simpa [A', A_clean] using hw_z))⟩,
            (compl_adj G z₀ w_z).mpr
              ⟨fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (h ▸ hA'_sub 2 hw_z),
               hsub.2.2.2.2.2 0 2 (Or.inl (by decide)) z₀ hz₀ w_z (hA'_sub 2 hw_z) (by
                 intro hEq; rw [Sym2.eq_iff] at hEq
                 rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
                 · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ hsub.2.1
                 · exact hx_not_A' 2 hw_z)⟩, rfl⟩
        let W_R := A' 1 ∪ A' 4
        let W_B := ((A' 2).erase w_z) ∪ A' 3
        obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 0
          ((erase_subset _ _).trans (hA'_sub 0))
          (show W_R ⊆ A (0 + 1) ∪ A (0 + 4) from union_subset_union (hA'_sub 1) (hA'_sub 4))
          (show W_B ⊆ A (0 + 2) ∪ A (0 + 3) from union_subset_union
            ((erase_subset _ _).trans (hA'_sub 2)) (hA'_sub 3))
          (fun hx ↦ by
            rcases mem_union.mp hx with hV | hB
            · exact hx_not_A' 0 (erase_subset _ _ hV)
            · rcases mem_union.mp hB with h2 | h3
              · exact hx_not_A' 2 (erase_subset _ _ h2)
              · exact hx_not_A' 3 h3)
          (fun w hw ↦ hred' w (by simpa [W_R, A', A_clean] using hw))
          (fun w hw ↦ hblue' w (by
            rcases mem_union.mp hw with h2 | h3
            · exact mem_union_left _ (by simpa [A', A_clean] using erase_subset _ _ h2)
            · exact mem_union_right _ (by simpa [A', A_clean] using h3)))
          (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 1 4 (by decide)).mono (hA'_sub 1) (hA'_sub 4)),
                hA'1_eq, hA'4_eq]; have := (hbal 1).1; have := (hbal 4).1; omega)
          (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 2 3 (by decide)).mono
                ((erase_subset _ _).trans (hA'_sub 2)) (hA'_sub 3)),
                card_erase_of_mem hw_z, hA'2_eq, hA'3_eq]; have := (hbal 2).1; have := (hbal 3).1; omega)
        have hdSU : Disjoint (Finset.univ.image S) (V₀ ∪ W_R ∪ W_B) := by
          rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨(hS_disj_A' 0).mono_right (erase_subset _ _),
            Finset.disjoint_union_right.mpr ⟨hS_disj_A' 1, hS_disj_A' 4⟩⟩,
            Finset.disjoint_union_right.mpr ⟨(hS_disj_A' 2).mono_right (erase_subset _ _), hS_disj_A' 3⟩⟩
        obtain ⟨hPr_c, hPr_s, hPr_p, hPr_i⟩ := hmerge_T12 hdSU
          (fun T hT ↦ (hPs_p T hT).2.2.1)
          (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩)
          hPs_i
        have hz_not_rest : z₀ ∉ Finset.univ.image S ∪ (V₀ ∪ W_R ∪ W_B) := by
          intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
          rcases hm with hS | ((h0 | (h1 | h4)) | (h2 | h3))
          · exact hz₀_not_S hS
          · exact (mem_erase.mp h0).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (hA'_sub 1 h1)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (hA'_sub 4 h4)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (hA'_sub 2 (erase_subset _ _ h2))
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ (hA'_sub 3 h3)
        have hwz_not_rest : w_z ∉ Finset.univ.image S ∪ (V₀ ∪ W_R ∪ W_B) := by
          intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
          rcases hm with hS | ((h0 | (h1 | h4)) | (h2 | h3))
          · exact Finset.disjoint_left.mp (hS_disj_A' 2) hS hw_z
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 0 (by decide)) (hA'_sub 2 hw_z)
              (hA'_sub 0 (erase_subset _ _ h0))
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) (hA'_sub 2 hw_z) (hA'_sub 1 h1)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) (hA'_sub 2 hw_z) (hA'_sub 4 h4)
          · exact (mem_erase.mp h2).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 3 (by decide)) (hA'_sub 2 hw_z) (hA'_sub 3 h3)
        obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
          (show (0 : Fin 5) ≠ 2 by decide) hz₀ (hA'_sub 2 hw_z) (Or.inr hTuz_clq)
          hz_not_rest hwz_not_rest hPr_s hPr_p hPr_i
        have hnot_xy : ∀ T ∈ insert ({u, z₀, w_z} : Finset V) (T12 ∪ P_star), x₀ ∉ T ∧ y₀ ∉ T := by
          intro T hT; have hs := hPu_s T hT
          refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
          · have hmem := hs hx
            simp only [V₀, W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | hS | ((h0 | (h1 | h4)) | (h2 | h3))
            · exact hsub.1.2.1 4 hsub.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 hz₀
            · exact hx_not_A' 2 hw_z
            · exact hx_not_S hS
            · exact hx_not_A' 0 (erase_subset _ _ h0)
            · exact hx_not_A' 1 h1
            · exact hx_not_A' 4 h4
            · exact hx_not_A' 2 (erase_subset _ _ h2)
            · exact hx_not_A' 3 h3
          · have hmem := hs hy
            simp only [V₀, W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | hS | ((h0 | (h1 | h4)) | (h2 | h3))
            · exact hsub.1.2.1 1 hsub.2.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 hz₀
            · exact hy_not_A' 2 hw_z
            · exact hy_not_S hS
            · exact hy_not_A' 0 (erase_subset _ _ h0)
            · exact hy_not_A' 1 h1
            · exact hy_not_A' 4 h4
            · exact hy_not_A' 2 (erase_subset _ _ h2)
            · exact hy_not_A' 3 h3
        have hz_er_disj : ∀ (b : Fin 5), (b = 1 ∨ b = 4) →
            ∀ T ∈ insert ({u, z₀, w_z} : Finset V) (T12 ∪ P_star), z₀ ∈ T →
              Disjoint (T.erase z₀) (A 0 ∪ A b) := by
          intro b hb T hT hzT
          rcases mem_insert.mp hT with rfl | hTr
          · rw [Finset.disjoint_left]; intro z hze hz0b
            rcases mem_erase.mp hze with ⟨hzz, hzm⟩
            simp only [mem_insert, mem_singleton, hzz, false_or] at hzm
            rcases hzm with rfl | rfl
            · exact (mem_union.mp hz0b).elim (hsub.1.2.1 0) (hsub.1.2.1 b)
            · exact (mem_union.mp hz0b).elim
                (Finset.disjoint_left.mp (hsub.1.2.2.1 2 0 (by decide)) (hA'_sub 2 hw_z))
                (Finset.disjoint_left.mp (hsub.1.2.2.1 2 b (by rcases hb with rfl | rfl <;> decide))
                  (hA'_sub 2 hw_z))
          · exfalso
            rcases mem_insert.mp (hPr_s T hTr hzT) with h | hp
            · exact hsub.1.2.1 0 (h ▸ hz₀)
            · exact hz_not_rest hp
        exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
          (by rw [hPu_c, hPr_c, hPs_c, hV₀_card]; omega) hPu_p hPu_i
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
              (fun T hT hx ↦ False.elim ((hnot_xy T hT).1 hx)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
              (fun T hT hy ↦ False.elim ((hnot_xy T hT).2 hy)) e he⟩)
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
              (hz_er_disj 1 (Or.inl rfl)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
              (fun T hT hy ↦ False.elim ((hnot_xy T hT).2 hy)) e he⟩)
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (hz_er_disj 4 (Or.inr rfl)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (fun T hT hx ↦ False.elim ((hnot_xy T hT).1 hx)) e he⟩)

/-- Normalized Case 3 of `lem_pentagon_balanced_mistake` (`0` bad transversals in `A_clean`,
normalized via dihedral reflection so `i₀ ∈ {2, 1}` or `i₀ = 0` with
`(G.Adj u x₀ ∧ G.Adj u y₀) ∨ ¬ G.Adj u x₀`). -/
private lemma balanced_mistake_case3_norm {G : SimpleGraph V} {u x₀ y₀ : V}
    {A : Fin 5 → Finset V} (hsub : IsSubStrictOneFlip G u A x₀ y₀)
    {t : ℕ} (ht : t = 3 ∨ t = 4)
    (hbal : ∀ i : Fin 5, t ≤ (A i).card ∧ (A i).card ≤ t + 1)
    {i₀ : Fin 5}
    (hred_c : ∀ x ∈ (if i₀ + 1 = 1 then (A 1).erase y₀ else if i₀ + 1 = 4 then (A 4).erase x₀ else A (i₀ + 1)) ∪
      (if i₀ + 4 = 1 then (A 1).erase y₀ else if i₀ + 4 = 4 then (A 4).erase x₀ else A (i₀ + 4)),
      G.Adj u x)
    (hblue_c : ∀ x ∈ (if i₀ + 2 = 1 then (A 1).erase y₀ else if i₀ + 2 = 4 then (A 4).erase x₀ else A (i₀ + 2)) ∪
      (if i₀ + 3 = 1 then (A 1).erase y₀ else if i₀ + 3 = 4 then (A 4).erase x₀ else A (i₀ + 3)),
      ¬ G.Adj u x)
    (hi₀_norm : i₀ = 2 ∨ i₀ = 1 ∨ (i₀ = 0 ∧ ((G.Adj u x₀ ∧ G.Adj u y₀) ∨ ¬ G.Adj u x₀))) :
    (∃ (p : V → Fin 5) (k₀ : Fin 5),
      (A k₀).card = t ∧
      blobMultiset p = blobMultiset (extendPart A k₀) ∧
      IsOneFlipPentagonBlowup G p) ∨
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
  classical
  have ht3 : 3 ≤ t := by omega
  have ht5 : t ≤ 5 := by omega
  obtain ⟨z₀, hz₀⟩ := hsub.1.1 0
  rcases hi₀_norm with rfl | rfl | ⟨rfl, h0_cases⟩
  · -- Subcase 3a (`i₀ = 2`, `L1361–L1367`):
    have hu_R2 : ∀ x ∈ A 3 ∪ (A 1).erase y₀, G.Adj u x := by
      intro x hx; exact hred_c x (by simpa using hx)
    have hu_B2 : ∀ x ∈ (A 4).erase x₀ ∪ A 0, ¬ G.Adj u x := by
      intro x hx; exact hblue_c x (by simpa using hx)
    by_cases hA2_t1 : (A 2).card = t + 1
    · -- `|A 2| = t + 1`:
      right
      let W_R := A 3 ∪ (A 1).erase y₀
      let W_B := (A 4).erase x₀ ∪ (A 0).erase z₀
      obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 2
        (Subset.refl (A 2))
        (show W_R ⊆ A (2 + 1) ∪ A (2 + 4) from union_subset_union (Subset.refl _) (erase_subset _ _))
        (show W_B ⊆ A (2 + 2) ∪ A (2 + 3) from union_subset_union (erase_subset _ _) (erase_subset _ _))
        (fun hx ↦ by
          rcases mem_union.mp hx with h2 | hB
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
          · rcases mem_union.mp hB with h4 | h0
            · exact (mem_erase.mp h4).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0))
        hu_R2
        (fun w hw ↦ hu_B2 w ((union_subset_union (Subset.refl _) (erase_subset _ _)) hw))
        (by rw [hA2_t1, card_union_of_disjoint ((hsub.1.2.2.1 3 1 (by decide)).mono (Subset.refl _) (erase_subset _ _)),
              card_erase_of_mem hsub.2.2.1]; have := (hbal 3).1; have := (hbal 1).1; omega)
        (by rw [hA2_t1, card_union_of_disjoint ((hsub.1.2.2.1 4 0 (by decide)).mono (erase_subset _ _) (erase_subset _ _)),
              card_erase_of_mem hsub.2.1, card_erase_of_mem hz₀]; have := (hbal 4).1; have := (hbal 0).1; omega)
      have hnot_xyz : ∀ T ∈ P_star, x₀ ∉ T ∧ y₀ ∉ T ∧ z₀ ∉ T := by
        intro T hT; have hs := (hPs_p T hT).2.2.1
        refine ⟨fun hx ↦ ?_, fun hy ↦ ?_, fun hz ↦ ?_⟩
        · rcases mem_insert.mp (hs hx) with h | hp
          · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
          · simp only [W_R, W_B, mem_union] at hp
            rcases hp with (h2 | (h3 | h1)) | (h4 | h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (erase_subset _ _ h1)
            · exact (mem_erase.mp h4).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
        · rcases mem_insert.mp (hs hy) with h | hp
          · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
          · simp only [W_R, W_B, mem_union] at hp
            rcases hp with (h2 | (h3 | h1)) | (h4 | h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 h2
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 h3
            · exact (mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1 (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 (erase_subset _ _ h0)
        · rcases mem_insert.mp (hs hz) with h | hp
          · exact hsub.1.2.1 0 (h ▸ hz₀)
          · simp only [W_R, W_B, mem_union] at hp
            rcases hp with (h2 | (h3 | h1)) | (h4 | h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ h2
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ h3
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (erase_subset _ _ h1)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (erase_subset _ _ h4)
            · exact (mem_erase.mp h0).1 rfl
      exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
        (hPs_c.trans hA2_t1)
        (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
            (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
            (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
            (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
            (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
            (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
            (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he⟩)
    · have hA2_t : (A 2).card = t := by have := hbal 2; omega
      by_cases hux : G.Adj u x₀
      · -- `|A 2| = t`, `u x₀` RED: `T_ux := {u, x₀, b₃}` (`b₃ ∈ A 3`):
        right
        obtain ⟨b₃, hb₃⟩ := hsub.1.1 3
        have hTux_clq : G.IsNClique 3 ({u, x₀, b₃} : Finset V) :=
          is3Clique_iff.mpr ⟨u, x₀, b₃, hux, hu_R2 b₃ (mem_union_left _ hb₃),
            hsub.2.2.2.2.1 4 3 (Or.inr (by decide)) x₀ hsub.2.1 b₃ hb₃, rfl⟩
        let W_R := (A 3).erase b₃ ∪ (A 1).erase y₀
        let W_B := (A 4).erase x₀ ∪ (A 0).erase z₀
        obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 2
          (Subset.refl (A 2))
          (show W_R ⊆ A (2 + 1) ∪ A (2 + 4) from union_subset_union (erase_subset _ _) (erase_subset _ _))
          (show W_B ⊆ A (2 + 2) ∪ A (2 + 3) from union_subset_union (erase_subset _ _) (erase_subset _ _))
          (fun hx ↦ by
            rcases mem_union.mp hx with h2 | hB
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
            · rcases mem_union.mp hB with h4 | h0
              · exact (mem_erase.mp h4).1 rfl
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0))
          (fun w hw ↦ hu_R2 w ((union_subset_union (erase_subset _ _) (Subset.refl _)) hw))
          (fun w hw ↦ hu_B2 w ((union_subset_union (Subset.refl _) (erase_subset _ _)) hw))
          (by rw [hA2_t, card_union_of_disjoint ((hsub.1.2.2.1 3 1 (by decide)).mono (erase_subset _ _) (erase_subset _ _)),
                card_erase_of_mem hb₃, card_erase_of_mem hsub.2.2.1]; have := (hbal 3).1; have := (hbal 1).1; omega)
          (by rw [hA2_t, card_union_of_disjoint ((hsub.1.2.2.1 4 0 (by decide)).mono (erase_subset _ _) (erase_subset _ _)),
                card_erase_of_mem hsub.2.1, card_erase_of_mem hz₀]; have := (hbal 4).1; have := (hbal 0).1; omega)
        have hx_notU : x₀ ∉ A 2 ∪ W_R ∪ W_B := by
          intro hm; simp only [W_R, W_B, mem_union] at hm
          rcases hm with (h2 | (h3 | h1)) | (h4 | h0)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 (erase_subset _ _ h3)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (erase_subset _ _ h1)
          · exact (mem_erase.mp h4).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
        have hb3_notU : b₃ ∉ A 2 ∪ W_R ∪ W_B := by
          intro hm; simp only [W_R, W_B, mem_union] at hm
          rcases hm with (h2 | (h3 | h1)) | (h4 | h0)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 2 (by decide)) hb₃ h2
          · exact (mem_erase.mp h3).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 1 (by decide)) hb₃ (erase_subset _ _ h1)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 4 (by decide)) hb₃ (erase_subset _ _ h4)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 0 (by decide)) hb₃ (erase_subset _ _ h0)
        obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
          (show (4 : Fin 5) ≠ 3 by decide) hsub.2.1 hb₃ (Or.inl hTux_clq) hx_notU hb3_notU
          (fun T hT ↦ (hPs_p T hT).2.2.1)
          (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
        have hnot_yz : ∀ T ∈ insert ({u, x₀, b₃} : Finset V) P_star, y₀ ∉ T ∧ z₀ ∉ T := by
          intro T hT; have hs := hPu_s T hT
          refine ⟨fun hy ↦ ?_, fun hz ↦ ?_⟩
          · have hmem := hs hy
            simp only [W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | (h2 | (h3 | h1)) | (h4 | h0)
            · exact hsub.1.2.1 1 hsub.2.2.1
            · exact (G.ne_of_adj hsub.2.2.2.1) rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 hb₃
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 h2
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 (erase_subset _ _ h3)
            · exact (mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1 (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 (erase_subset _ _ h0)
          · have hmem := hs hz
            simp only [W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | (h2 | (h3 | h1)) | (h4 | h0)
            · exact hsub.1.2.1 0 hz₀
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ hsub.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ hb₃
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ h2
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ (erase_subset _ _ h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (erase_subset _ _ h1)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (erase_subset _ _ h4)
            · exact (mem_erase.mp h0).1 rfl
        have hx_er_disj : ∀ (a : Fin 5), (a = 0 ∨ a = 1) →
            ∀ T ∈ insert ({u, x₀, b₃} : Finset V) P_star, x₀ ∈ T →
              Disjoint (T.erase x₀) (A a ∪ A 4) := by
          intro a ha T hT hxT
          rcases mem_insert.mp hT with rfl | hTs
          · rw [Finset.disjoint_left]; intro z hze hza4
            rcases mem_erase.mp hze with ⟨hzx, hzm⟩
            simp only [mem_insert, mem_singleton, hzx, false_or] at hzm
            rcases hzm with rfl | rfl
            · exact (mem_union.mp hza4).elim (hsub.1.2.1 a) (hsub.1.2.1 4)
            · exact (mem_union.mp hza4).elim
                (Finset.disjoint_left.mp (hsub.1.2.2.1 3 a (by rcases ha with rfl | rfl <;> decide)) hb₃)
                (Finset.disjoint_left.mp (hsub.1.2.2.1 3 4 (by decide)) hb₃)
          · exfalso
            rcases mem_insert.mp ((hPs_p T hTs).2.2.1 hxT) with h | hp
            · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
            · exact hx_notU hp
        exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
          (by rw [hPu_c, hPs_c, hA2_t]) hPu_p hPu_i
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 1 4 (by decide))
              (hx_er_disj 1 (Or.inr rfl)) e (by rwa [crossEdges_comm]),
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
              (fun T hT hy ↦ False.elim ((hnot_yz T hT).1 hy)) e he⟩)
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
              (fun T hT hz ↦ False.elim ((hnot_yz T hT).2 hz)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
              (fun T hT hy ↦ False.elim ((hnot_yz T hT).1 hy)) e he⟩)
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (fun T hT hz ↦ False.elim ((hnot_yz T hT).2 hz)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (hx_er_disj 0 (Or.inl rfl)) e he⟩)
      · by_cases huy : G.Adj u y₀
        · -- `|A 2| = t`, `¬ G.Adj u x₀`, `G.Adj u y₀`: 1-flip escape at `i₀ = 2`!
          refine Or.inl ⟨extendPart A 2, 2, hA2_t, rfl,
            isOneFlip_extendPart_of_subStrictOneFlip hsub (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
          · rcases mem_union.mp hx with h3 | h1
            · exact hu_R2 x (mem_union_left _ h3)
            · by_cases hxy : x = y₀
              · exact hxy ▸ huy
              · exact hu_R2 x (mem_union_right _ (mem_erase.mpr ⟨hxy, h1⟩))
          · rcases mem_union.mp hx with h4 | h0
            · by_cases hxx : x = x₀
              · exact hxx ▸ hux
              · exact hu_B2 x (mem_union_left _ (mem_erase.mpr ⟨hxx, h4⟩))
            · exact hu_B2 x (mem_union_right _ h0)
        · -- `|A 2| = t`, `¬ G.Adj u x₀`, `¬ G.Adj u y₀`:
          by_cases hA1_t : (A 1).card = t
          · -- `|A 1| = t` (`L1365–L1366`): `T_uy := {u, y₀, a₄}` (`a₄ ∈ (A 4).erase x₀`):
            right
            obtain ⟨a₄, ha₄_er⟩ := Finset.card_pos.mp
              (by rw [card_erase_of_mem hsub.2.1]; have := (hbal 4).1; omega : 0 < ((A 4).erase x₀).card)
            have ha₄ : a₄ ∈ A 4 := (mem_erase.mp ha₄_er).2
            have ha₄_ne : a₄ ≠ x₀ := (mem_erase.mp ha₄_er).1
            have hTuy_clq : Gᶜ.IsNClique 3 ({u, y₀, a₄} : Finset V) :=
              is3Clique_iff.mpr ⟨u, y₀, a₄,
                (compl_adj G u y₀).mpr ⟨fun h ↦ hsub.1.2.1 1 (h ▸ hsub.2.2.1), huy⟩,
                (compl_adj G u a₄).mpr ⟨fun h ↦ hsub.1.2.1 4 (h ▸ ha₄), hu_B2 a₄ (mem_union_left _ ha₄_er)⟩,
                (compl_adj G y₀ a₄).mpr
                  ⟨fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1 (h ▸ ha₄),
                   hsub.2.2.2.2.2 1 4 (Or.inr (by decide)) y₀ hsub.2.2.1 a₄ ha₄ (by
                     intro hEq; rw [Sym2.eq_iff] at hEq
                     rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                     · exact (G.ne_of_adj hsub.2.2.2.1) h1.symm
                     · exact ha₄_ne h2)⟩, rfl⟩
            let W_R := A 3 ∪ (A 1).erase y₀
            let W_B := ((A 4).erase x₀).erase a₄ ∪ (A 0).erase z₀
            obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 2
              (Subset.refl (A 2))
              (show W_R ⊆ A (2 + 1) ∪ A (2 + 4) from union_subset_union (Subset.refl _) (erase_subset _ _))
              (show W_B ⊆ A (2 + 2) ∪ A (2 + 3) from union_subset_union
                ((erase_subset _ _).trans (erase_subset _ _)) (erase_subset _ _))
              (fun hx ↦ by
                rcases mem_union.mp hx with h2 | hB
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
                · rcases mem_union.mp hB with h4 | h0
                  · exact (mem_erase.mp (erase_subset _ _ h4)).1 rfl
                  · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0))
              hu_R2
              (fun w hw ↦ hu_B2 w ((union_subset_union (erase_subset _ _) (erase_subset _ _)) hw))
              (by rw [hA2_t, card_union_of_disjoint ((hsub.1.2.2.1 3 1 (by decide)).mono (Subset.refl _) (erase_subset _ _)),
                    card_erase_of_mem hsub.2.2.1]; have := (hbal 3).1; have := (hbal 1).1; omega)
              (by rw [hA2_t, card_union_of_disjoint ((hsub.1.2.2.1 4 0 (by decide)).mono
                    ((erase_subset _ _).trans (erase_subset _ _)) (erase_subset _ _)),
                    card_erase_of_mem ha₄_er, card_erase_of_mem hsub.2.1, card_erase_of_mem hz₀]
                  have := (hbal 4).1; have := (hbal 0).1; omega)
            have hy_notU : y₀ ∉ A 2 ∪ W_R ∪ W_B := by
              intro hm; simp only [W_R, W_B, mem_union] at hm
              rcases hm with (h2 | (h3 | h1)) | (h4 | h0)
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 h2
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 h3
              · exact (mem_erase.mp h1).1 rfl
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1
                  (erase_subset _ _ (erase_subset _ _ h4))
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 (erase_subset _ _ h0)
            have ha4_notU : a₄ ∉ A 2 ∪ W_R ∪ W_B := by
              intro hm; simp only [W_R, W_B, mem_union] at hm
              rcases hm with (h2 | (h3 | h1)) | (h4 | h0)
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) ha₄ h2
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) ha₄ h3
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) ha₄ (erase_subset _ _ h1)
              · exact (mem_erase.mp h4).1 rfl
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) ha₄ (erase_subset _ _ h0)
            obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
              (show (1 : Fin 5) ≠ 4 by decide) hsub.2.2.1 ha₄ (Or.inr hTuy_clq) hy_notU ha4_notU
              (fun T hT ↦ (hPs_p T hT).2.2.1)
              (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
            have hnot_xz : ∀ T ∈ insert ({u, y₀, a₄} : Finset V) P_star, x₀ ∉ T ∧ z₀ ∉ T := by
              intro T hT; have hs := hPu_s T hT
              refine ⟨fun hx ↦ ?_, fun hz ↦ ?_⟩
              · have hmem := hs hx
                simp only [W_R, W_B, mem_insert, mem_union] at hmem
                rcases hmem with rfl | rfl | rfl | (h2 | (h3 | h1)) | (h4 | h0)
                · exact hsub.1.2.1 4 hsub.2.1
                · exact (G.ne_of_adj hsub.2.2.2.1) rfl
                · exact ha₄_ne.symm rfl
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (erase_subset _ _ h1)
                · exact (mem_erase.mp (erase_subset _ _ h4)).1 rfl
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
              · have hmem := hs hz
                simp only [W_R, W_B, mem_insert, mem_union] at hmem
                rcases hmem with rfl | rfl | rfl | (h2 | (h3 | h1)) | (h4 | h0)
                · exact hsub.1.2.1 0 hz₀
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ hsub.2.2.1
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ ha₄
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ h2
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ h3
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (erase_subset _ _ h1)
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀
                    (erase_subset _ _ (erase_subset _ _ h4))
                · exact (mem_erase.mp h0).1 rfl
            have h41_star_emp : crossEdges (A 4) (A 1) ∩ P_star.biUnion triangleEdges = ∅ := by
              refine cross_inter_eq_empty_of_disjoint (hsub.1.2.2.1 4 1 (by decide)) fun T hT ↦ ?_
              -- `(T ∩ (W_R ∪ W_B)).card = 1`, while `T ∩ A 4 ⊆ T ∩ W_B` and `T ∩ A 1 ⊆ T ∩ W_R`!
              by_contra! hboth
              obtain ⟨x4, hx4T, hx4A⟩ := Finset.not_disjoint_iff.mp hboth.1
              obtain ⟨y1, hy1T, hy1A⟩ := Finset.not_disjoint_iff.mp hboth.2
              have hx4W : x4 ∈ T ∩ (W_R ∪ W_B) := by
                refine mem_inter.mpr ⟨hx4T, ?_⟩
                rcases mem_insert.mp ((hPs_p T hT).2.2.1 hx4T) with rfl | hp
                · exact False.elim (hsub.1.2.1 4 hx4A)
                · simp only [mem_union] at hp
                  rcases hp with (h2 | hR) | hB
                  · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hx4A h2)
                  · exact mem_union_left _ hR
                  · exact mem_union_right _ hB
              have hy1W : y1 ∈ T ∩ (W_R ∪ W_B) := by
                refine mem_inter.mpr ⟨hy1T, ?_⟩
                rcases mem_insert.mp ((hPs_p T hT).2.2.1 hy1T) with rfl | hp
                · exact False.elim (hsub.1.2.1 1 hy1A)
                · simp only [mem_union] at hp
                  rcases hp with (h2 | hR) | hB
                  · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hy1A h2)
                  · exact mem_union_left _ hR
                  · exact mem_union_right _ hB
              have hxy_eq := Finset.card_le_one.mp (le_of_eq (hPs_p T hT).2.2.2.2.1) x4 hx4W y1 hy1W
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hx4A (hxy_eq ▸ hy1A)
            have h41_sub : crossEdges (A 4) (A 1) ∩
                (insert ({u, y₀, a₄} : Finset V) P_star).biUnion triangleEdges ⊆ {s(y₀, a₄)} :=
              cross_inter_insert_subset_singleton (hsub.1.2.2.1 4 1 (by decide))
                (fun hu ↦ (mem_union.mp hu).elim (hsub.1.2.1 4) (hsub.1.2.1 1)) h41_star_emp
            exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
              (by rw [hPu_c, hPs_c, hA2_t]) hPu_p hPu_i
              (Or.inr ⟨fun hm ↦ by
                  have hEq := mem_singleton.mp (h41_sub hm)
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact (G.ne_of_adj hsub.2.2.2.1) h1
                  · exact ha₄_ne h1.symm,
                (Finset.card_le_card h41_sub).trans (by simp), hA1_t,
                fun e he ↦ by rw [mem_singleton.mp (h41_sub he)]; simp⟩)
              (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
                  (fun T hT hz ↦ False.elim ((hnot_xz T hT).2 hz)) e he,
                not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
                  (fun T hT hyT ↦ by
                    rcases mem_insert.mp hT with rfl | hTs
                    · rw [Finset.disjoint_left]; intro z hze hz01
                      rcases mem_erase.mp hze with ⟨hzy, hzm⟩
                      simp only [mem_insert, mem_singleton, hzy, false_or] at hzm
                      rcases hzm with rfl | rfl
                      · exact (mem_union.mp hz01).elim (hsub.1.2.1 0) (hsub.1.2.1 1)
                      · exact (mem_union.mp hz01).elim
                          (Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) ha₄)
                          (Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) ha₄)
                    · exfalso
                      rcases mem_insert.mp ((hPs_p T hTs).2.2.1 hyT) with h | hp
                      · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
                      · exact hy_notU hp) e he⟩)
              (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
                  (fun T hT hz ↦ False.elim ((hnot_xz T hT).2 hz)) e he,
                not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
                  (fun T hT hx ↦ False.elim ((hnot_xz T hT).1 hx)) e he⟩)
          · -- `|A 1| = t + 1` (`L1367`): Re-apex `G` at `y₀` with `B := (A 0, (A 1).erase y₀, insert u (A 2), A 3, A 4)`!
            have hA1_t1 : (A 1).card = t + 1 := by have := hbal 1; omega
            let B (k : Fin 5) : Finset V :=
              if k = 1 then (A 1).erase y₀ else if k = 2 then insert u (A 2) else A k
            have hB_card : ∀ k : Fin 5, (B k).card = (A (Equiv.swap (1 : Fin 5) 2 k)).card := by
              intro k; fin_cases k
              · dsimp only [B]; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp
              · dsimp only [B]; simp [card_erase_of_mem hsub.2.2.1, hA1_t1, hA2_t]
              · dsimp only [B]; simp [card_insert_of_notMem (hsub.1.2.1 2), hA1_t1, hA2_t]
              · dsimp only [B]; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp
              · dsimp only [B]; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp
            have hB_bal : ∀ k : Fin 5, t ≤ (B k).card ∧ (B k).card ≤ t + 1 := by
              intro k; rw [hB_card k]; exact hbal _
            have hB_part : IsSubPartition y₀ B := by
              refine ⟨fun k ↦ Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < t) (hB_bal k).1),
                fun k hyB ↦ ?_, fun i j hij ↦ ?_, ?_⟩
              · dsimp only [B] at hyB; split_ifs at hyB with h1 h2
                · exact (mem_erase.mp hyB).1 rfl
                · rcases mem_insert.mp hyB with h | hy2
                  · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
                  · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 hy2
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 k (Ne.symm h1)) hsub.2.2.1 hyB
              · rw [Finset.disjoint_left]; intro z hzi hzj
                have hzu_i : z = u → i = 2 := by
                  rintro rfl; by_contra hi2
                  dsimp only [B] at hzi; split_ifs at hzi with h1
                  · exact hsub.1.2.1 1 (erase_subset _ _ hzi)
                  · exact hsub.1.2.1 i hzi
                have hzu_j : z = u → j = 2 := by
                  rintro rfl; by_contra hj2
                  dsimp only [B] at hzj; split_ifs at hzj with h1
                  · exact hsub.1.2.1 1 (erase_subset _ _ hzj)
                  · exact hsub.1.2.1 j hzj
                by_cases hzu : z = u
                · exact hij ((hzu_i hzu).trans (hzu_j hzu).symm)
                · have hzAi : z ∈ A i := by
                    dsimp only [B] at hzi; split_ifs at hzi with h1 h2
                    · subst h1; exact erase_subset _ _ hzi
                    · subst h2; exact (mem_insert.mp hzi).resolve_left hzu
                    · exact hzi
                  have hzAj : z ∈ A j := by
                    dsimp only [B] at hzj; split_ifs at hzj with h1 h2
                    · subst h1; exact erase_subset _ _ hzj
                    · subst h2; exact (mem_insert.mp hzj).resolve_left hzu
                    · exact hzj
                  exact Finset.disjoint_left.mp (hsub.1.2.2.1 i j hij) hzAi hzAj
              · ext z; simp only [mem_biUnion, mem_univ, true_and, mem_erase, and_true]
                constructor
                · rintro ⟨k, hzk⟩; intro rfl
                  dsimp only [B] at hzk; split_ifs at hzk with h1 h2
                  · exact (mem_erase.mp hzk).1 rfl
                  · rcases mem_insert.mp hzk with h | hy2
                    · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
                    · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 hy2
                  · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 k (Ne.symm h1)) hsub.2.2.1 hzk
                · intro hzy
                  by_cases hzu : z = u
                  · subst hzu; exact ⟨2, by dsimp only [B]; simp⟩
                  · obtain ⟨k, _, hzk⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hzu, mem_univ z⟩)
                    refine ⟨k, ?_⟩
                    dsimp only [B]; split_ifs with h1 h2
                    · subst h1; exact mem_erase.mpr ⟨hzy, hzk⟩
                    · subst h2; exact mem_insert_of_mem hzk
                    · exact hzk
            have hB_pent : IsSubPentagon G y₀ B := by
              refine ⟨hB_part, fun i j h14 x hx y hy ↦ ?_, fun i j h23 x hx y hy ↦ ?_⟩
              · by_cases hxu : x = u
                · subst hxu
                  have hi2 : i = 2 := by
                    by_contra hi; dsimp only [B] at hx; split_ifs at hx with h1
                    · exact hsub.1.2.1 1 (erase_subset _ _ hx)
                    · exact hsub.1.2.1 i hx
                  subst hi2
                  have hj31 : j = 3 ∨ j = 1 := by clear * - h14; revert j h14; decide
                  rcases hj31 with rfl | rfl
                  · exact hu_R2 y (mem_union_left _ (by simpa [B] using hy))
                  · exact hu_R2 y (mem_union_right _ (by simpa [B] using hy))
                · by_cases hyu : y = u
                  · subst hyu
                    have hj2 : j = 2 := by
                      by_contra hj; dsimp only [B] at hy; split_ifs at hy with h1
                      · exact hsub.1.2.1 1 (erase_subset _ _ hy)
                      · exact hsub.1.2.1 j hy
                    subst hj2
                    have hi13 : i = 1 ∨ i = 3 := by clear * - h14; revert i h14; decide
                    rcases hi13 with rfl | rfl
                    · exact (hu_R2 x (mem_union_right _ (by simpa [B] using hx))).symm
                    · exact (hu_R2 x (mem_union_left _ (by simpa [B] using hx))).symm
                  · have hxA : x ∈ A i := by
                      dsimp only [B] at hx; split_ifs at hx with h1 h2
                      · subst h1; exact erase_subset _ _ hx
                      · subst h2; exact (mem_insert.mp hx).resolve_left hxu
                      · exact hx
                    have hyA : y ∈ A j := by
                      dsimp only [B] at hy; split_ifs at hy with h1 h2
                      · subst h1; exact erase_subset _ _ hy
                      · subst h2; exact (mem_insert.mp hy).resolve_left hyu
                      · exact hy
                    exact hsub.2.2.2.2.1 i j h14 x hxA y hyA
              · by_cases hxu : x = u
                · subst hxu
                  have hi2 : i = 2 := by
                    by_contra hi; dsimp only [B] at hx; split_ifs at hx with h1
                    · exact hsub.1.2.1 1 (erase_subset _ _ hx)
                    · exact hsub.1.2.1 i hx
                  subst hi2
                  have hj40 : j = 4 ∨ j = 0 := by clear * - h23; revert j h23; decide
                  rcases hj40 with rfl | rfl
                  · have hy4 : y ∈ A 4 := by dsimp only [B] at hy; simpa using hy
                    by_cases hyx0 : y = x₀
                    · exact hyx0 ▸ hux
                    · exact hu_B2 y (mem_union_left _ (mem_erase.mpr ⟨hyx0, hy4⟩))
                  · exact hu_B2 y (mem_union_right _ (by dsimp only [B] at hy; simpa using hy))
                · by_cases hyu : y = u
                  · subst hyu
                    have hj2 : j = 2 := by
                      by_contra hj; dsimp only [B] at hy; split_ifs at hy with h1
                      · exact hsub.1.2.1 1 (erase_subset _ _ hy)
                      · exact hsub.1.2.1 j hy
                    subst hj2
                    have hi40 : i = 4 ∨ i = 0 := by clear * - h23; revert i h23; decide
                    intro hadj
                    rcases hi40 with rfl | rfl
                    · have hx4 : x ∈ A 4 := by dsimp only [B] at hx; simpa using hx
                      by_cases hxx0 : x = x₀
                      · exact hux (hxx0 ▸ hadj.symm)
                      · exact hu_B2 x (mem_union_left _ (mem_erase.mpr ⟨hxx0, hx4⟩)) hadj.symm
                    · exact hu_B2 x (mem_union_right _ (by dsimp only [B] at hx; simpa using hx)) hadj.symm
                  · have hxA : x ∈ A i := by
                      dsimp only [B] at hx; split_ifs at hx with h1 h2
                      · subst h1; exact erase_subset _ _ hx
                      · subst h2; exact (mem_insert.mp hx).resolve_left hxu
                      · exact hx
                    have hyA : y ∈ A j := by
                      dsimp only [B] at hy; split_ifs at hy with h1 h2
                      · subst h1; exact erase_subset _ _ hy
                      · subst h2; exact (mem_insert.mp hy).resolve_left hyu
                      · exact hy
                    refine hsub.2.2.2.2.2 i j h23 x hxA y hyA fun hEq ↦ ?_
                    rw [Sym2.eq_iff] at hEq
                    rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
                    · exact hB_part.2.1 j hy
                    · exact hB_part.2.1 i hx
            rcases lem_pentagon_balanced hB_pent ht3 ht5 hB_bal with
              ⟨k, hpk⟩ | ⟨k, hBk_t, h1fk⟩ | hpackB
            · exact False.elim (not_isPentagonBlowup_reapex_y0 hsub hB_part rfl rfl
                (by have := (hbal 4).1; omega) k hpk)
            · left
              refine ⟨extendPart B k, 2, hA2_t, ?_, h1fk⟩
              have hk_ne2 : k ≠ 2 := fun h ↦ by
                subst h
                have : (B 2).card = t + 1 := by rw [hB_card 2]; simpa using hA1_t1
                omega
              let σ : Fin 5 ≃ Fin 5 := if k = 1 then Equiv.refl (Fin 5) else Equiv.swap 1 k
              have hcard_eq : ∀ j : Fin 5,
                  (blobSet (extendPart B k) j).card = (blobSet (extendPart A 2) (σ j)).card := by
                intro j
                rw [card_blobSet_extendPart hB_part k j, card_blobSet_extendPart hsub.1 2 (σ j)]
                by_cases hk1 : k = 1
                · subst hk1; simp only [σ, ↓reduceIte, Equiv.refl_apply]
                  fin_cases j
                  · dsimp only [B]; simp
                  · dsimp only [B]; simp [card_erase_of_mem hsub.2.2.1, hA1_t1]
                  · dsimp only [B]; simp [card_insert_of_notMem (hsub.1.2.1 2), hA2_t]
                  · dsimp only [B]; simp
                  · dsimp only [B]; simp
                · simp only [σ, hk1, ↓reduceIte]
                  have hAk_t : (A k).card = t := by
                    have hswap_k : Equiv.swap (1 : Fin 5) 2 k = k :=
                      Equiv.swap_apply_of_ne_of_ne hk1 hk_ne2
                    rw [hB_card k, hswap_k] at hBk_t; exact hBk_t
                  by_cases hjk : j = k
                  · subst hjk
                    have hsw : Equiv.swap (1 : Fin 5) j j = 1 := Equiv.swap_apply_right 1 j
                    have h12 : (1 : Fin 5) ≠ 2 := by decide
                    simp [hsw, h12, hBk_t, hA1_t1]
                  · by_cases hj1 : j = 1
                    · subst hj1
                      have hsw : Equiv.swap (1 : Fin 5) k 1 = k := Equiv.swap_apply_left 1 k
                      simp [hjk, hsw, hk_ne2, B, card_erase_of_mem hsub.2.2.1, hA1_t1, hAk_t]
                    · have hsw : Equiv.swap (1 : Fin 5) k j = j :=
                        Equiv.swap_apply_of_ne_of_ne hj1 hjk
                      rw [hsw]; simp only [hjk, ↓reduceIte]
                      by_cases hj2 : j = 2
                      · subst hj2
                        have h21 : (2 : Fin 5) ≠ 1 := by decide
                        simp [B, h21, card_insert_of_notMem (hsub.1.2.1 2)]
                      · simp [B, hj1, hj2]
              unfold blobMultiset; simp_rw [hcard_eq]
              let f (j : Fin 5) := (blobSet (extendPart A 2) j).card
              change Multiset.ofList ((List.finRange 5).map (f ∘ σ)) =
                Multiset.ofList ((List.finRange 5).map f)
              rw [← List.map_map]
              refine Multiset.coe_eq_coe.mpr (List.Perm.map f ?_)
              refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange 5).map σ.injective)
                (List.nodup_finRange 5)).mpr fun j ↦ ?_
              simp only [List.mem_map, List.mem_finRange, true_and]
              exact iff_of_true ⟨σ.symm j, σ.apply_symm_apply j⟩ trivial
            · right
              have hsumB : (∑ i : Fin 5, ((B i).card).choose 2) =
                  ∑ i : Fin 5, ((A i).card).choose 2 := by
                simp_rw [hB_card]
                exact Fintype.sum_equiv (Equiv.swap (1 : Fin 5) 2) _ _ (fun _ ↦ rfl)
              rwa [hsumB] at hpackB
  · -- Subcase 3b (`i₀ = 1`, `L1370–L1375`):
    have hu_R1 : ∀ x ∈ A 2 ∪ A 0, G.Adj u x := by
      intro x hx; exact hred_c x (by simpa using hx)
    have hu_B1 : ∀ x ∈ A 3 ∪ (A 4).erase x₀, ¬ G.Adj u x := by
      intro x hx; exact hblue_c x (by simpa using hx)
    by_cases hux : G.Adj u x₀
    · -- `u x₀` RED (`L1372–L1374` — our repaired `(A 0, A 4, A 3)` / `5×4` case!):
      right
      obtain ⟨a₀, ha₀_er⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem hz₀]; have := (hbal 0).1; omega : 0 < ((A 0).erase z₀).card)
      have ha₀ : a₀ ∈ A 0 := (mem_erase.mp ha₀_er).2
      have ha₀_ne_z : a₀ ≠ z₀ := (mem_erase.mp ha₀_er).1
      have hTux_clq : G.IsNClique 3 ({u, x₀, a₀} : Finset V) :=
        is3Clique_iff.mpr ⟨u, x₀, a₀, hux, hu_R1 a₀ (mem_union_right _ ha₀),
          hsub.2.2.2.2.1 4 0 (Or.inl (by decide)) x₀ hsub.2.1 a₀ ha₀, rfl⟩
      obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := Finset.exists_subset_card_eq (hbal 1).1
      obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 1
        hV₀_sub
        (show A 2 ⊆ A (1 + 1) ∪ A (1 + 4) from subset_union_left)
        (show A 3 ⊆ A (1 + 2) ∪ A (1 + 3) from subset_union_left)
        (fun hx ↦ by
          rcases mem_union.mp hx with hV | h3
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (hV₀_sub hV)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3)
        (fun w hw ↦ hu_R1 w (mem_union_left _ hw))
        (fun w hw ↦ hu_B1 w (mem_union_left _ hw))
        (by rw [hV₀_card]; exact (hbal 2).1)
        (by rw [hV₀_card]; exact (hbal 3).1)
      have hx_notU : x₀ ∉ V₀ ∪ A 2 ∪ A 3 := by
        intro hm; simp only [mem_union] at hm
        rcases hm with (h1 | h2) | h3
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (hV₀_sub h1)
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3
      have ha0_notU : a₀ ∉ V₀ ∪ A 2 ∪ A 3 := by
        intro hm; simp only [mem_union] at hm
        rcases hm with (h1 | h2) | h3
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) ha₀ (hV₀_sub h1)
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) ha₀ h2
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) ha₀ h3
      obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
        (show (4 : Fin 5) ≠ 0 by decide) hsub.2.1 ha₀ (Or.inl hTux_clq) hx_notU ha0_notU
        (fun T hT ↦ (hPs_p T hT).2.2.1)
        (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
      have hz_not : ∀ T ∈ insert ({u, x₀, a₀} : Finset V) P_star, z₀ ∉ T := by
        intro T hT hz; have hmem := hPu_s T hT hz
        simp only [mem_insert, mem_union] at hmem
        rcases hmem with rfl | rfl | rfl | (h1 | h2) | h3
        · exact hsub.1.2.1 0 hz₀
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ hsub.2.1
        · exact ha₀_ne_z.symm rfl
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (hV₀_sub h1)
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ h2
        · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ h3
      have hy_er_disj : ∀ (b : Fin 5), (b = 0 ∨ b = 4) →
          ∀ T ∈ insert ({u, x₀, a₀} : Finset V) P_star, y₀ ∈ T →
            Disjoint (T.erase y₀) (A b ∪ A 1) := by
        intro b hb T hT hyT
        rcases mem_insert.mp hT with rfl | hTs
        · exfalso
          simp only [mem_insert, mem_singleton] at hyT
          rcases hyT with rfl | h | h
          · exact hsub.1.2.1 1 hsub.2.2.1
          · exact (G.ne_of_adj hsub.2.2.2.1) h.symm
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 (h ▸ ha₀)
        · rw [Finset.disjoint_left]; intro z hze hzb1
          rcases mem_erase.mp hze with ⟨hzy, hzT⟩
          have hyV : y₀ ∈ V₀ := by
            rcases mem_insert.mp ((hPs_p T hTs).2.2.1 hyT) with h | hp
            · exact False.elim (hsub.1.2.1 1 (h ▸ hsub.2.2.1))
            · simp only [mem_union] at hp
              rcases hp with (hV | h2) | h3
              · exact hV
              · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 h2)
              · exact False.elim (Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 h3)
          rcases mem_insert.mp ((hPs_p T hTs).2.2.1 hzT) with rfl | hp
          · exact (mem_union.mp hzb1).elim (hsub.1.2.1 b) (hsub.1.2.1 1)
          · simp only [mem_union] at hp
            rcases hp with (hzV | hz2) | hz3
            · exact hzy (Finset.card_le_one.mp (le_of_eq (hPs_p T hTs).2.2.2.1)
                z (mem_inter.mpr ⟨hzT, hzV⟩) y₀ (mem_inter.mpr ⟨hyT, hyV⟩))
            · exact (mem_union.mp hzb1).elim
                (Finset.disjoint_left.mp (hsub.1.2.2.1 2 b (by rcases hb with rfl | rfl <;> decide)) hz2)
                (Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) hz2)
            · exact (mem_union.mp hzb1).elim
                (Finset.disjoint_left.mp (hsub.1.2.2.1 3 b (by rcases hb with rfl | rfl <;> decide)) hz3)
                (Finset.disjoint_left.mp (hsub.1.2.2.1 3 1 (by decide)) hz3)
      have hstar_disj_4 : ∀ T ∈ P_star, Disjoint T (A 4) := by
        intro T hT; rw [Finset.disjoint_left]; intro z hzT hz4
        rcases mem_insert.mp ((hPs_p T hT).2.2.1 hzT) with rfl | hp
        · exact hsub.1.2.1 4 hz4
        · simp only [mem_union] at hp
          rcases hp with (h1 | h2) | h3
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) (hV₀_sub h1) hz4
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) h2 hz4
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 4 (by decide)) h3 hz4
      have h04_sub : crossEdges (A 0) (A 4) ∩
          (insert ({u, x₀, a₀} : Finset V) P_star).biUnion triangleEdges ⊆ {s(x₀, a₀)} :=
        cross_inter_insert_subset_singleton (hsub.1.2.2.1 0 4 (by decide))
          (fun hu ↦ (mem_union.mp hu).elim (hsub.1.2.1 0) (hsub.1.2.1 4))
          (cross_inter_eq_empty_of_disjoint (hsub.1.2.2.1 0 4 (by decide))
            (fun T hT ↦ Or.inr (hstar_disj_4 T hT)))
      have h34_emp : crossEdges (A 3) (A 4) ∩
          (insert ({u, x₀, a₀} : Finset V) P_star).biUnion triangleEdges = ∅ := by
        refine cross_inter_eq_empty_of_disjoint (hsub.1.2.2.1 3 4 (by decide)) fun T hT ↦ ?_
        rcases mem_insert.mp hT with rfl | hTs
        · left; rw [Finset.disjoint_left]; intro z hz hz3
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hsub.1.2.1 3 hz3
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 hz3
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) ha₀ hz3
        · exact Or.inr (hstar_disj_4 T hTs)
      exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
        (by rw [hPu_c, hPs_c, hV₀_card]) hPu_p hPu_i
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
            (fun T hT hxT ↦ by
              rcases mem_insert.mp hT with rfl | hTs
              · rw [Finset.disjoint_left]; intro z hze hz41
                rcases mem_erase.mp hze with ⟨hzx, hzm⟩
                simp only [mem_insert, mem_singleton, hzx, false_or] at hzm
                rcases hzm with rfl | rfl
                · exact (mem_union.mp hz41).elim (hsub.1.2.1 4) (hsub.1.2.1 1)
                · exact (mem_union.mp hz41).elim
                    (Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) ha₀)
                    (Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) ha₀)
              · exact False.elim (Finset.disjoint_left.mp (hstar_disj_4 T hTs) hxT hsub.2.1)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
            (hy_er_disj 4 (Or.inr rfl)) e he⟩)
        (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
            (fun T hT hz ↦ False.elim (hz_not T hT hz)) e he,
          not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
            (hy_er_disj 0 (Or.inl rfl)) e he⟩)
        (Or.inr ⟨fun hm ↦ by
            have hEq := mem_singleton.mp (h04_sub hm)
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (h1 ▸ hsub.2.1)
            · exact ha₀_ne_z h1.symm,
          (Finset.card_le_card h04_sub).trans (by simp),
          Or.inr ⟨fun e he ↦ by rw [mem_singleton.mp (h04_sub he)]; simp, h34_emp⟩⟩)
    · -- `¬ G.Adj u x₀`:
      by_cases hA1_t : (A 1).card = t
      · -- `|A 1| = t`: 1-flip escape at `i₀ = 1`!
        refine Or.inl ⟨extendPart A 1, 1, hA1_t, rfl,
          isOneFlip_extendPart_of_subStrictOneFlip hsub hu_R1 fun x hx ↦ ?_⟩
        rcases mem_union.mp hx with h3 | h4
        · exact hu_B1 x (mem_union_left _ h3)
        · by_cases hxx : x = x₀
          · exact hxx ▸ hux
          · exact hu_B1 x (mem_union_right _ (mem_erase.mpr ⟨hxx, h4⟩))
      · -- `|A 1| = t + 1` (`L1374`): Re-apex `G` at `y₀` with `B := (A 0, insert u ((A 1).erase y₀), A 2, A 3, A 4)`!
        have hA1_t1 : (A 1).card = t + 1 := by have := hbal 1; omega
        let B (k : Fin 5) : Finset V :=
          if k = 1 then insert u ((A 1).erase y₀) else A k
        have hB_card : ∀ k : Fin 5, (B k).card = (A k).card := by
          intro k; dsimp only [B]; split_ifs with h1
          · subst h1
            have hu_not_er : u ∉ (A 1).erase y₀ := fun hm ↦ hsub.1.2.1 1 (erase_subset _ _ hm)
            rw [card_insert_of_notMem hu_not_er, card_erase_of_mem hsub.2.2.1, hA1_t1]; omega
          · rfl
        have hB_bal : ∀ k : Fin 5, t ≤ (B k).card ∧ (B k).card ≤ t + 1 := by
          intro k; rw [hB_card k]; exact hbal k
        have hB_part : IsSubPartition y₀ B := by
          refine ⟨fun k ↦ Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < t) (hB_bal k).1),
            fun k hyB ↦ ?_, fun i j hij ↦ ?_, ?_⟩
          · dsimp only [B] at hyB; split_ifs at hyB with h1
            · rcases mem_insert.mp hyB with h | hy1
              · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
              · exact (mem_erase.mp hy1).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 k (Ne.symm h1)) hsub.2.2.1 hyB
          · rw [Finset.disjoint_left]; intro z hzi hzj
            by_cases hzu : z = u
            · subst hzu
              have hi1 : i = 1 := by
                by_contra hi; simp only [B, hi, ↓reduceIte] at hzi; exact hsub.1.2.1 i hzi
              have hj1 : j = 1 := by
                by_contra hj; simp only [B, hj, ↓reduceIte] at hzj; exact hsub.1.2.1 j hzj
              exact hij (hi1.trans hj1.symm)
            · have hzAi : z ∈ A i := by
                dsimp only [B] at hzi; split_ifs at hzi with h1
                · subst h1; exact erase_subset _ _ ((mem_insert.mp hzi).resolve_left hzu)
                · exact hzi
              have hzAj : z ∈ A j := by
                dsimp only [B] at hzj; split_ifs at hzj with h1
                · subst h1; exact erase_subset _ _ ((mem_insert.mp hzj).resolve_left hzu)
                · exact hzj
              exact Finset.disjoint_left.mp (hsub.1.2.2.1 i j hij) hzAi hzAj
          · ext z; simp only [mem_biUnion, mem_univ, true_and, mem_erase, and_true]
            constructor
            · rintro ⟨k, hzk⟩; intro rfl
              dsimp only [B] at hzk; split_ifs at hzk with h1
              · rcases mem_insert.mp hzk with h | hy1
                · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
                · exact (mem_erase.mp hy1).1 rfl
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 k (Ne.symm h1)) hsub.2.2.1 hzk
            · intro hzy
              by_cases hzu : z = u
              · subst hzu; exact ⟨1, by simp [B]⟩
              · obtain ⟨k, _, hzk⟩ := mem_biUnion.mp (hsub.1.2.2.2.symm ▸ mem_erase.mpr ⟨hzu, mem_univ z⟩)
                refine ⟨k, ?_⟩
                dsimp only [B]; split_ifs with h1
                · subst h1; exact mem_insert_of_mem (mem_erase.mpr ⟨hzy, hzk⟩)
                · exact hzk
        have hB_pent : IsSubPentagon G y₀ B := by
          refine ⟨hB_part, fun i j h14 x hx y hy ↦ ?_, fun i j h23 x hx y hy ↦ ?_⟩
          · by_cases hxu : x = u
            · subst hxu
              have hi1 : i = 1 := by
                by_contra hi; simp only [B, hi, ↓reduceIte] at hx; exact hsub.1.2.1 i hx
              subst hi1
              have hj20 : j = 2 ∨ j = 0 := by clear * - h14; revert j h14; decide
              rcases hj20 with rfl | rfl
              · exact hu_R1 y (mem_union_left _ (by dsimp only [B] at hy; simpa using hy))
              · exact hu_R1 y (mem_union_right _ (by dsimp only [B] at hy; simpa using hy))
            · by_cases hyu : y = u
              · subst hyu
                have hj1 : j = 1 := by
                  by_contra hj; simp only [B, hj, ↓reduceIte] at hy; exact hsub.1.2.1 j hy
                subst hj1
                have hi02 : i = 0 ∨ i = 2 := by clear * - h14; revert i h14; decide
                rcases hi02 with rfl | rfl
                · exact (hu_R1 x (mem_union_right _ (by dsimp only [B] at hx; simpa using hx))).symm
                · exact (hu_R1 x (mem_union_left _ (by dsimp only [B] at hx; simpa using hx))).symm
              · have hxA : x ∈ A i := by
                  dsimp only [B] at hx; split_ifs at hx with h1
                  · subst h1; exact erase_subset _ _ ((mem_insert.mp hx).resolve_left hxu)
                  · exact hx
                have hyA : y ∈ A j := by
                  dsimp only [B] at hy; split_ifs at hy with h1
                  · subst h1; exact erase_subset _ _ ((mem_insert.mp hy).resolve_left hyu)
                  · exact hy
                exact hsub.2.2.2.2.1 i j h14 x hxA y hyA
          · by_cases hxu : x = u
            · subst hxu
              have hi1 : i = 1 := by
                by_contra hi; simp only [B, hi, ↓reduceIte] at hx; exact hsub.1.2.1 i hx
              subst hi1
              have hj34 : j = 3 ∨ j = 4 := by clear * - h23; revert j h23; decide
              rcases hj34 with rfl | rfl
              · exact hu_B1 y (mem_union_left _ (by dsimp only [B] at hy; simpa using hy))
              · have hy4 : y ∈ A 4 := by dsimp only [B] at hy; simpa using hy
                by_cases hyx0 : y = x₀
                · exact hyx0 ▸ hux
                · exact hu_B1 y (mem_union_right _ (mem_erase.mpr ⟨hyx0, hy4⟩))
            · by_cases hyu : y = u
              · subst hyu
                have hj1 : j = 1 := by
                  by_contra hj; simp only [B, hj, ↓reduceIte] at hy; exact hsub.1.2.1 j hy
                subst hj1
                have hi34 : i = 3 ∨ i = 4 := by clear * - h23; revert i h23; decide
                intro hadj
                rcases hi34 with rfl | rfl
                · exact hu_B1 x (mem_union_left _ (by dsimp only [B] at hx; simpa using hx)) hadj.symm
                · have hx4 : x ∈ A 4 := by dsimp only [B] at hx; simpa using hx
                  by_cases hxx0 : x = x₀
                  · exact hux (hxx0 ▸ hadj.symm)
                  · exact hu_B1 x (mem_union_right _ (mem_erase.mpr ⟨hxx0, hx4⟩)) hadj.symm
              · have hxA : x ∈ A i := by
                  dsimp only [B] at hx; split_ifs at hx with h1
                  · subst h1; exact erase_subset _ _ ((mem_insert.mp hx).resolve_left hxu)
                  · exact hx
                have hyA : y ∈ A j := by
                  dsimp only [B] at hy; split_ifs at hy with h1
                  · subst h1; exact erase_subset _ _ ((mem_insert.mp hy).resolve_left hyu)
                  · exact hy
                refine hsub.2.2.2.2.2 i j h23 x hxA y hyA fun hEq ↦ ?_
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact hB_part.2.1 j hy
                · exact hB_part.2.1 i hx
        rcases lem_pentagon_balanced hB_pent ht3 ht5 hB_bal with
          ⟨k, hpk⟩ | ⟨k, hBk_t, h1fk⟩ | hpackB
        · exact False.elim (not_isPentagonBlowup_reapex_y0 hsub hB_part rfl rfl
            (by have := (hbal 4).1; omega) k hpk)
        · left
          refine ⟨extendPart B k, k, hB_card k ▸ hBk_t, ?_, h1fk⟩
          unfold blobMultiset
          congr 2; funext j
          rw [card_blobSet_extendPart hB_part k j, card_blobSet_extendPart hsub.1 k j, hB_card j]
        · right; simp_rw [hB_card] at hpackB; exact hpackB
  · -- Subcase 3c (`i₀ = 0`, `L1378–L1395`):
    have hu_R0 : ∀ x ∈ (A 1).erase y₀ ∪ (A 4).erase x₀, G.Adj u x := by
      intro x hx; exact hred_c x (by simpa using hx)
    have hu_B0 : ∀ x ∈ A 2 ∪ A 3, ¬ G.Adj u x := by
      intro x hx; exact hblue_c x (by simpa using hx)
    rcases h0_cases with ⟨hux, huy⟩ | hux_not
    · -- `G.Adj u x₀ ∧ G.Adj u y₀`:
      by_cases hA0_t : (A 0).card = t
      · -- `|A 0| = t`: 1-flip escape at `i₀ = 0`!
        refine Or.inl ⟨extendPart A 0, 0, hA0_t, rfl,
          isOneFlip_extendPart_of_subStrictOneFlip hsub (fun x hx ↦ ?_) hu_B0⟩
        rcases mem_union.mp hx with h1 | h4
        · by_cases hxy : x = y₀
          · exact hxy ▸ huy
          · exact hu_R0 x (mem_union_left _ (mem_erase.mpr ⟨hxy, h1⟩))
        · by_cases hxx : x = x₀
          · exact hxx ▸ hux
          · exact hu_R0 x (mem_union_right _ (mem_erase.mpr ⟨hxx, h4⟩))
      · -- `|A 0| = t + 1` (`L1383–L1386`): pure apex packing `insert {u, x₀, y₀} P_star`!
        right
        have hA0_t1 : (A 0).card = t + 1 := by have := hbal 0; omega
        have hTxy_clq : G.IsNClique 3 ({u, x₀, y₀} : Finset V) :=
          is3Clique_iff.mpr ⟨u, x₀, y₀, hux, huy, hsub.2.2.2.1, rfl⟩
        let W_R := (A 1).erase y₀ ∪ (A 4).erase x₀
        let W_B := A 2 ∪ A 3
        obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 0
          (Subset.refl (A 0))
          (show W_R ⊆ A (0 + 1) ∪ A (0 + 4) from union_subset_union (erase_subset _ _) (erase_subset _ _))
          (show W_B ⊆ A (0 + 2) ∪ A (0 + 3) from Subset.refl _)
          (fun hx ↦ by
            rcases mem_union.mp hx with h0 | hB
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 h0
            · rcases mem_union.mp hB with h2 | h3
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3)
          hu_R0 hu_B0
          (by rw [hA0_t1, card_union_of_disjoint ((hsub.1.2.2.1 1 4 (by decide)).mono (erase_subset _ _) (erase_subset _ _)),
                card_erase_of_mem hsub.2.2.1, card_erase_of_mem hsub.2.1]
              have := (hbal 1).1; have := (hbal 4).1; omega)
          (by rw [hA0_t1, card_union_of_disjoint (hsub.1.2.2.1 2 3 (by decide))]
              have := (hbal 2).1; have := (hbal 3).1; omega)
        have hx_notU : x₀ ∉ A 0 ∪ W_R ∪ W_B := by
          intro hm; simp only [W_R, W_B, mem_union] at hm
          rcases hm with (h0 | (h1 | h4)) | (h2 | h3)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 h0
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (erase_subset _ _ h1)
          · exact (mem_erase.mp h4).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 h2
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3
        have hy_notU : y₀ ∉ A 0 ∪ W_R ∪ W_B := by
          intro hm; simp only [W_R, W_B, mem_union] at hm
          rcases hm with (h0 | (h1 | h4)) | (h2 | h3)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 h0
          · exact (mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1 (erase_subset _ _ h4)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 h2
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 h3
        obtain ⟨hP_c, _, hP_p, hP_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
          (show (4 : Fin 5) ≠ 1 by decide) hsub.2.1 hsub.2.2.1 (Or.inl hTxy_clq) hx_notU hy_notU
          (fun T hT ↦ (hPs_p T hT).2.2.1)
          (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
        have hlow := fpack_subStrict_apex_covering_chord hsub
          (fun i ↦ le_trans ht3 (hbal i).1)
          (fun i ↦ le_trans (hbal i).2 (by omega))
          (fun i j ↦ by have := (hbal i).2; have := (hbal j).1; omega)
          hP_p hP_i
          (mem_biUnion.mpr ⟨{u, x₀, y₀}, mem_insert_self _ _,
            mem_triangleEdges_iff.mpr ⟨G.ne_of_adj hsub.2.2.2.1, by simp, by simp⟩⟩)
        rw [hP_c, hPs_c, hA0_t1] at hlow; push_cast at hlow ⊢; linarith
    · -- `¬ G.Adj u x₀` (`L1388–L1395`): `T_ux := {u, x₀, a₂}` (`a₂ ∈ A 2`):
      right
      obtain ⟨a₂, ha₂⟩ := hsub.1.1 2
      have hTux_clq : Gᶜ.IsNClique 3 ({u, x₀, a₂} : Finset V) :=
        is3Clique_iff.mpr ⟨u, x₀, a₂,
          (compl_adj G u x₀).mpr ⟨fun h ↦ hsub.1.2.1 4 (h ▸ hsub.2.1), hux_not⟩,
          (compl_adj G u a₂).mpr ⟨fun h ↦ hsub.1.2.1 2 (h ▸ ha₂), hu_B0 a₂ (mem_union_left _ ha₂)⟩,
          (compl_adj G x₀ a₂).mpr
            ⟨fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 (h ▸ ha₂),
             hsub.2.2.2.2.2 4 2 (Or.inr (by decide)) x₀ hsub.2.1 a₂ ha₂ (by
               intro hEq; rw [Sym2.eq_iff] at hEq
               rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
               · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) ha₂ (h ▸ hsub.2.2.1)
               · exact (G.ne_of_adj hsub.2.2.2.1) h)⟩, rfl⟩
      by_cases hA0_t1 : (A 0).card = t + 1
      · -- `|A 0| = t + 1`: `V₀ := (A 0).erase z₀` (`card = t`):
        let V₀ := (A 0).erase z₀
        have hV₀_card : V₀.card = t := by rw [card_erase_of_mem hz₀, hA0_t1]; omega
        let W_R := (A 1).erase y₀ ∪ (A 4).erase x₀
        let W_B := (A 2).erase a₂ ∪ A 3
        obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 0
          (erase_subset _ _)
          (show W_R ⊆ A (0 + 1) ∪ A (0 + 4) from union_subset_union (erase_subset _ _) (erase_subset _ _))
          (show W_B ⊆ A (0 + 2) ∪ A (0 + 3) from union_subset_union (erase_subset _ _) (Subset.refl _))
          (fun hx ↦ by
            rcases mem_union.mp hx with h0 | hB
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
            · rcases mem_union.mp hB with h2 | h3
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 (erase_subset _ _ h2)
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3)
          hu_R0
          (fun w hw ↦ hu_B0 w ((union_subset_union (erase_subset _ _) (Subset.refl _)) hw))
          (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 1 4 (by decide)).mono (erase_subset _ _) (erase_subset _ _)),
                card_erase_of_mem hsub.2.2.1, card_erase_of_mem hsub.2.1]
              have := (hbal 1).1; have := (hbal 4).1; omega)
          (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 2 3 (by decide)).mono (erase_subset _ _) (Subset.refl _)),
                card_erase_of_mem ha₂]; have := (hbal 2).1; have := (hbal 3).1; omega)
        have hx_notU : x₀ ∉ V₀ ∪ W_R ∪ W_B := by
          intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
          rcases hm with (h0 | (h1 | h4)) | (h2 | h3)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (erase_subset _ _ h1)
          · exact (mem_erase.mp h4).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 (erase_subset _ _ h2)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3
        have ha2_notU : a₂ ∉ V₀ ∪ W_R ∪ W_B := by
          intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
          rcases hm with (h0 | (h1 | h4)) | (h2 | h3)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 0 (by decide)) ha₂ (erase_subset _ _ h0)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) ha₂ (erase_subset _ _ h1)
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) ha₂ (erase_subset _ _ h4)
          · exact (mem_erase.mp h2).1 rfl
          · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 3 (by decide)) ha₂ h3
        obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
          (show (4 : Fin 5) ≠ 2 by decide) hsub.2.1 ha₂ (Or.inr hTux_clq) hx_notU ha2_notU
          (fun T hT ↦ (hPs_p T hT).2.2.1)
          (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
        have hnot_yz : ∀ T ∈ insert ({u, x₀, a₂} : Finset V) P_star, y₀ ∉ T ∧ z₀ ∉ T := by
          intro T hT; have hs := hPu_s T hT
          refine ⟨fun hy ↦ ?_, fun hz ↦ ?_⟩
          · have hmem := hs hy
            simp only [V₀, W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | (h0 | (h1 | h4)) | (h2 | h3)
            · exact hsub.1.2.1 1 hsub.2.2.1
            · exact (G.ne_of_adj hsub.2.2.2.1) rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 ha₂
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 (erase_subset _ _ h0)
            · exact (mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1 (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 (erase_subset _ _ h2)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 h3
          · have hmem := hs hz
            simp only [V₀, W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | (h0 | (h1 | h4)) | (h2 | h3)
            · exact hsub.1.2.1 0 hz₀
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ hsub.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ ha₂
            · exact (mem_erase.mp h0).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (erase_subset _ _ h1)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (erase_subset _ _ h2)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ h3
        have hx_er_disj : ∀ (b : Fin 5), (b = 0 ∨ b = 1) →
            ∀ T ∈ insert ({u, x₀, a₂} : Finset V) P_star, x₀ ∈ T →
              Disjoint (T.erase x₀) (A b ∪ A 4) := by
          intro b hb T hT hxT
          rcases mem_insert.mp hT with rfl | hTs
          · rw [Finset.disjoint_left]; intro z hze hzb4
            rcases mem_erase.mp hze with ⟨hzx, hzm⟩
            simp only [mem_insert, mem_singleton, hzx, false_or] at hzm
            rcases hzm with rfl | rfl
            · exact (mem_union.mp hzb4).elim (hsub.1.2.1 b) (hsub.1.2.1 4)
            · exact (mem_union.mp hzb4).elim
                (Finset.disjoint_left.mp (hsub.1.2.2.1 2 b (by rcases hb with rfl | rfl <;> decide)) ha₂)
                (Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) ha₂)
          · exfalso
            rcases mem_insert.mp ((hPs_p T hTs).2.2.1 hxT) with h | hp
            · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
            · exact hx_notU hp
        exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
          (by rw [hPu_c, hPs_c, hV₀_card]) hPu_p hPu_i
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 1 4 (by decide))
              (hx_er_disj 1 (Or.inr rfl)) e (by rwa [crossEdges_comm]),
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
              (fun T hT hy ↦ False.elim ((hnot_yz T hT).1 hy)) e he⟩)
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
              (fun T hT hz ↦ False.elim ((hnot_yz T hT).2 hz)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
              (fun T hT hy ↦ False.elim ((hnot_yz T hT).1 hy)) e he⟩)
          (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (fun T hT hz ↦ False.elim ((hnot_yz T hT).2 hz)) e he,
            not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
              (hx_er_disj 0 (Or.inl rfl)) e he⟩)
      · -- `|A 0| = t`: `V₀ := (A 0).erase z₀` (`card = t - 1`), plus `T_ux = {u, x₀, a₂}` and `T_uz`:
        have hA0_t : (A 0).card = t := by have := hbal 0; omega
        let V₀ := (A 0).erase z₀
        have hV₀_card : V₀.card = t - 1 := by rw [card_erase_of_mem hz₀, hA0_t]
        by_cases huz₀ : G.Adj u z₀
        · -- `u z₀` RED: `w_z ∈ (A 1).erase y₀`, `W_R := (A 4).erase x₀`, `W_B := (A 2).erase a₂ ∪ A 3`:
          obtain ⟨w_z, hw_z_er⟩ := Finset.card_pos.mp
            (by rw [card_erase_of_mem hsub.2.2.1]; have := (hbal 1).1; omega : 0 < ((A 1).erase y₀).card)
          have hw_z : w_z ∈ A 1 := (mem_erase.mp hw_z_er).2
          have hw_z_ne : w_z ≠ y₀ := (mem_erase.mp hw_z_er).1
          have hTuz_clq : G.IsNClique 3 ({u, z₀, w_z} : Finset V) :=
            is3Clique_iff.mpr ⟨u, z₀, w_z, huz₀, hu_R0 w_z (mem_union_left _ hw_z_er),
              hsub.2.2.2.2.1 0 1 (Or.inl (by decide)) z₀ hz₀ w_z hw_z, rfl⟩
          let W_R := (A 4).erase x₀
          let W_B := (A 2).erase a₂ ∪ A 3
          obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 0
            (erase_subset _ _)
            (show W_R ⊆ A (0 + 1) ∪ A (0 + 4) from (erase_subset _ _).trans subset_union_right)
            (show W_B ⊆ A (0 + 2) ∪ A (0 + 3) from union_subset_union (erase_subset _ _) (Subset.refl _))
            (fun hx ↦ by
              rcases mem_union.mp hx with h0 | hB
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
              · rcases mem_union.mp hB with h2 | h3
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 (erase_subset _ _ h2)
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3)
            (fun w hw ↦ hu_R0 w (mem_union_right _ hw))
            (fun w hw ↦ hu_B0 w ((union_subset_union (erase_subset _ _) (Subset.refl _)) hw))
            (by rw [hV₀_card, card_erase_of_mem hsub.2.1]; have := (hbal 4).1; omega)
            (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 2 3 (by decide)).mono (erase_subset _ _) (Subset.refl _)),
                  card_erase_of_mem ha₂]; have := (hbal 2).1; have := (hbal 3).1; omega)
          have hx_notU0 : x₀ ∉ V₀ ∪ W_R ∪ W_B := by
            intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
            rcases hm with (h0 | h4) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
            · exact (mem_erase.mp h4).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 (erase_subset _ _ h2)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3
          have ha2_notU0 : a₂ ∉ V₀ ∪ W_R ∪ W_B := by
            intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
            rcases hm with (h0 | h4) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 0 (by decide)) ha₂ (erase_subset _ _ h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) ha₂ (erase_subset _ _ h4)
            · exact (mem_erase.mp h2).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 3 (by decide)) ha₂ h3
          obtain ⟨hP1_c, hP1_s, hP1_p, hP1_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
            (show (4 : Fin 5) ≠ 2 by decide) hsub.2.1 ha₂ (Or.inr hTux_clq) hx_notU0 ha2_notU0
            (fun T hT ↦ (hPs_p T hT).2.2.1)
            (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
          have hz_notU1 : z₀ ∉ insert x₀ (insert a₂ (V₀ ∪ W_R ∪ W_B)) := by
            intro hm; simp only [V₀, W_R, W_B, mem_insert, mem_union] at hm
            rcases hm with rfl | rfl | (h0 | h4) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ hsub.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ ha₂
            · exact (mem_erase.mp h0).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (erase_subset _ _ h2)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ h3
          have hwz_notU1 : w_z ∉ insert x₀ (insert a₂ (V₀ ∪ W_R ∪ W_B)) := by
            intro hm; simp only [V₀, W_R, W_B, mem_insert, mem_union] at hm
            rcases hm with rfl | rfl | (h0 | h4) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hw_z hsub.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hw_z ha₂
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hw_z (erase_subset _ _ h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hw_z (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hw_z (erase_subset _ _ h2)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hw_z h3
          obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
            (show (0 : Fin 5) ≠ 1 by decide) hz₀ hw_z (Or.inl hTuz_clq) hz_notU1 hwz_notU1
            hP1_s hP1_p hP1_i
          have hy_not : ∀ T ∈ insert ({u, z₀, w_z} : Finset V) (insert ({u, x₀, a₂} : Finset V) P_star),
              y₀ ∉ T := by
            intro T hT hy; have hmem := hPu_s T hT hy
            simp only [V₀, W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | (h0 | h4) | (h2 | h3)
            · exact hsub.1.2.1 1 hsub.2.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 hz₀
            · exact hw_z_ne.symm rfl
            · exact (G.ne_of_adj hsub.2.2.2.1) rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 ha₂
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 (erase_subset _ _ h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1 (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 (erase_subset _ _ h2)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 h3
          have h01_rest_emp : crossEdges (A 0) (A 1) ∩
              (insert ({u, x₀, a₂} : Finset V) P_star).biUnion triangleEdges = ∅ := by
            refine cross_inter_eq_empty_of_disjoint (hsub.1.2.2.1 0 1 (by decide)) fun T hT ↦ Or.inr ?_
            rw [Finset.disjoint_left]; intro z hzT hz1
            have hmem := hP1_s T hT hzT
            simp only [V₀, W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | (h0 | h4) | (h2 | h3)
            · exact hsub.1.2.1 1 hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) ha₂ hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) (erase_subset _ _ h0) hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) (erase_subset _ _ h4) hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) (erase_subset _ _ h2) hz1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 3 1 (by decide)) h3 hz1
          have h01_sub : crossEdges (A 0) (A 1) ∩
              (insert ({u, z₀, w_z} : Finset V) (insert ({u, x₀, a₂} : Finset V) P_star)).biUnion triangleEdges ⊆
                {s(z₀, w_z)} :=
            cross_inter_insert_subset_singleton (hsub.1.2.2.1 0 1 (by decide))
              (fun hu ↦ (mem_union.mp hu).elim (hsub.1.2.1 0) (hsub.1.2.1 1)) h01_rest_emp
          have hx_er_disj : ∀ (b : Fin 5), (b = 0 ∨ b = 1) →
              ∀ T ∈ insert ({u, z₀, w_z} : Finset V) (insert ({u, x₀, a₂} : Finset V) P_star),
                x₀ ∈ T → Disjoint (T.erase x₀) (A b ∪ A 4) := by
            intro b hb T hT hxT
            rcases mem_insert.mp hT with rfl | hT1
            · exfalso
              simp only [mem_insert, mem_singleton] at hxT
              rcases hxT with rfl | h | h
              · exact hsub.1.2.1 4 hsub.2.1
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (h ▸ hz₀)
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (h ▸ hw_z)
            · rcases mem_insert.mp hT1 with rfl | hTs
              · rw [Finset.disjoint_left]; intro z hze hzb4
                rcases mem_erase.mp hze with ⟨hzx, hzm⟩
                simp only [mem_insert, mem_singleton, hzx, false_or] at hzm
                rcases hzm with rfl | rfl
                · exact (mem_union.mp hzb4).elim (hsub.1.2.1 b) (hsub.1.2.1 4)
                · exact (mem_union.mp hzb4).elim
                    (Finset.disjoint_left.mp (hsub.1.2.2.1 2 b (by rcases hb with rfl | rfl <;> decide)) ha₂)
                    (Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) ha₂)
              · exfalso
                rcases mem_insert.mp ((hPs_p T hTs).2.2.1 hxT) with h | hp
                · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
                · exact hx_notU0 hp
          exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
            (by rw [hPu_c, hP1_c, hPs_c, hV₀_card]; omega) hPu_p hPu_i
            (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 1 4 (by decide))
                (hx_er_disj 1 (Or.inr rfl)) e (by rwa [crossEdges_comm]),
              not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
                (fun T hT hy ↦ False.elim (hy_not T hT hy)) e he⟩)
            (Or.inr ⟨fun hm ↦ by
                have hEq := mem_singleton.mp (h01_sub hm)
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hw_z_ne h2.symm
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (h2 ▸ hsub.2.2.1),
              (Finset.card_le_card h01_sub).trans (by simp), hA0_t,
              fun e he ↦ by rw [mem_singleton.mp (h01_sub he)]; simp⟩)
            (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
                (fun T hT hzT ↦ by
                  rcases mem_insert.mp hT with rfl | hT1
                  · rw [Finset.disjoint_left]; intro z hze hz04
                    rcases mem_erase.mp hze with ⟨hzz, hzm⟩
                    simp only [mem_insert, mem_singleton, hzz, false_or] at hzm
                    rcases hzm with rfl | rfl
                    · exact (mem_union.mp hz04).elim (hsub.1.2.1 0) (hsub.1.2.1 4)
                    · exact (mem_union.mp hz04).elim
                        (Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hw_z)
                        (Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hw_z)
                  · exfalso
                    rcases mem_insert.mp (hP1_s T hT1 hzT) with h | hp
                    · exact hsub.1.2.1 0 (h ▸ hz₀)
                    · exact hz_notU1 hp) e he,
              not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
                (hx_er_disj 0 (Or.inl rfl)) e he⟩)
        · -- `u z₀` BLUE: `b₂ ∈ (A 2).erase a₂`, `W_R := (A 1).erase y₀ ∪ (A 4).erase x₀`, `W_B := ((A 2).erase a₂).erase b₂ ∪ A 3`:
          obtain ⟨b₂, hb₂_er⟩ := Finset.card_pos.mp
            (by rw [card_erase_of_mem ha₂]; have := (hbal 2).1; omega : 0 < ((A 2).erase a₂).card)
          have hb₂ : b₂ ∈ A 2 := (mem_erase.mp hb₂_er).2
          have hb₂_ne : b₂ ≠ a₂ := (mem_erase.mp hb₂_er).1
          have hTuz_clq : Gᶜ.IsNClique 3 ({u, z₀, b₂} : Finset V) :=
            is3Clique_iff.mpr ⟨u, z₀, b₂,
              (compl_adj G u z₀).mpr ⟨fun h ↦ hsub.1.2.1 0 (h ▸ hz₀), huz₀⟩,
              (compl_adj G u b₂).mpr ⟨fun h ↦ hsub.1.2.1 2 (h ▸ hb₂), hu_B0 b₂ (mem_union_left _ hb₂)⟩,
              (compl_adj G z₀ b₂).mpr
                ⟨fun h ↦ Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ (h ▸ hb₂),
                 hsub.2.2.2.2.2 0 2 (Or.inl (by decide)) z₀ hz₀ b₂ hb₂ (by
                   intro hEq; rw [Sym2.eq_iff] at hEq
                   rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
                   · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ hsub.2.1
                   · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) hb₂ hsub.2.1)⟩, rfl⟩
          let W_R := (A 1).erase y₀ ∪ (A 4).erase x₀
          let W_B := ((A 2).erase a₂).erase b₂ ∪ A 3
          obtain ⟨P_star, hPs_c, hPs_p, hPs_i⟩ := exists_subStrict_star_packing hsub 0
            (erase_subset _ _)
            (show W_R ⊆ A (0 + 1) ∪ A (0 + 4) from union_subset_union (erase_subset _ _) (erase_subset _ _))
            (show W_B ⊆ A (0 + 2) ∪ A (0 + 3) from union_subset_union
              ((erase_subset _ _).trans (erase_subset _ _)) (Subset.refl _))
            (fun hx ↦ by
              rcases mem_union.mp hx with h0 | hB
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
              · rcases mem_union.mp hB with h2 | h3
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1
                    (erase_subset _ _ (erase_subset _ _ h2))
                · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3)
            hu_R0
            (fun w hw ↦ hu_B0 w ((union_subset_union ((erase_subset _ _).trans (erase_subset _ _))
              (Subset.refl _)) hw))
            (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 1 4 (by decide)).mono (erase_subset _ _) (erase_subset _ _)),
                  card_erase_of_mem hsub.2.2.1, card_erase_of_mem hsub.2.1]
                have := (hbal 1).1; have := (hbal 4).1; omega)
            (by rw [hV₀_card, card_union_of_disjoint ((hsub.1.2.2.1 2 3 (by decide)).mono
                  ((erase_subset _ _).trans (erase_subset _ _)) (Subset.refl _)),
                  card_erase_of_mem hb₂_er, card_erase_of_mem ha₂]
                have := (hbal 2).1; have := (hbal 3).1; omega)
          have hx_notU0 : x₀ ∉ V₀ ∪ W_R ∪ W_B := by
            intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
            rcases hm with (h0 | (h1 | h4)) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (erase_subset _ _ h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 1 (by decide)) hsub.2.1 (erase_subset _ _ h1)
            · exact (mem_erase.mp h4).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1
                (erase_subset _ _ (erase_subset _ _ h2))
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 3 (by decide)) hsub.2.1 h3
          have ha2_notU0 : a₂ ∉ V₀ ∪ W_R ∪ W_B := by
            intro hm; simp only [V₀, W_R, W_B, mem_union] at hm
            rcases hm with (h0 | (h1 | h4)) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 0 (by decide)) ha₂ (erase_subset _ _ h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) ha₂ (erase_subset _ _ h1)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) ha₂ (erase_subset _ _ h4)
            · exact (mem_erase.mp (erase_subset _ _ h2)).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 3 (by decide)) ha₂ h3
          obtain ⟨hP1_c, hP1_s, hP1_p, hP1_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
            (show (4 : Fin 5) ≠ 2 by decide) hsub.2.1 ha₂ (Or.inr hTux_clq) hx_notU0 ha2_notU0
            (fun T hT ↦ (hPs_p T hT).2.2.1)
            (fun T hT ↦ ⟨(hPs_p T hT).1, (hPs_p T hT).2.1, (hPs_p T hT).2.2.2.2.2⟩) hPs_i
          have hz_notU1 : z₀ ∉ insert x₀ (insert a₂ (V₀ ∪ W_R ∪ W_B)) := by
            intro hm; simp only [V₀, W_R, W_B, mem_insert, mem_union] at hm
            rcases hm with rfl | rfl | (h0 | (h1 | h4)) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ hsub.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀ ha₂
            · exact (mem_erase.mp h0).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 1 (by decide)) hz₀ (erase_subset _ _ h1)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 4 (by decide)) hz₀ (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 2 (by decide)) hz₀
                (erase_subset _ _ (erase_subset _ _ h2))
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 0 3 (by decide)) hz₀ h3
          have hb2_notU1 : b₂ ∉ insert x₀ (insert a₂ (V₀ ∪ W_R ∪ W_B)) := by
            intro hm; simp only [V₀, W_R, W_B, mem_insert, mem_union] at hm
            rcases hm with rfl | rfl | (h0 | (h1 | h4)) | (h2 | h3)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) hb₂ hsub.2.1
            · exact hb₂_ne rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 0 (by decide)) hb₂ (erase_subset _ _ h0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 1 (by decide)) hb₂ (erase_subset _ _ h1)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) hb₂ (erase_subset _ _ h4)
            · exact (mem_erase.mp h2).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 2 3 (by decide)) hb₂ h3
          obtain ⟨hPu_c, hPu_s, hPu_p, hPu_i⟩ := insert_apex_triangle hsub.1.2.1 hsub.1.2.2.1
            (show (0 : Fin 5) ≠ 2 by decide) hz₀ hb₂ (Or.inr hTuz_clq) hz_notU1 hb2_notU1
            hP1_s hP1_p hP1_i
          have hy_not : ∀ T ∈ insert ({u, z₀, b₂} : Finset V) (insert ({u, x₀, a₂} : Finset V) P_star),
              y₀ ∉ T := by
            intro T hT hy; have hmem := hPu_s T hT hy
            simp only [V₀, W_R, W_B, mem_insert, mem_union] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | (h0 | (h1 | h4)) | (h2 | h3)
            · exact hsub.1.2.1 1 hsub.2.2.1
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 hz₀
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 hb₂
            · exact (G.ne_of_adj hsub.2.2.2.1) rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1 ha₂
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 0 (by decide)) hsub.2.2.1 (erase_subset _ _ h0)
            · exact (mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 4 (by decide)) hsub.2.2.1 (erase_subset _ _ h4)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 2 (by decide)) hsub.2.2.1
                (erase_subset _ _ (erase_subset _ _ h2))
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 3 (by decide)) hsub.2.2.1 h3
          have hx_er_disj : ∀ (b : Fin 5), (b = 0 ∨ b = 1) →
              ∀ T ∈ insert ({u, z₀, b₂} : Finset V) (insert ({u, x₀, a₂} : Finset V) P_star),
                x₀ ∈ T → Disjoint (T.erase x₀) (A b ∪ A 4) := by
            intro b hb T hT hxT
            rcases mem_insert.mp hT with rfl | hT1
            · exfalso
              simp only [mem_insert, mem_singleton] at hxT
              rcases hxT with rfl | h | h
              · exact hsub.1.2.1 4 hsub.2.1
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 0 (by decide)) hsub.2.1 (h ▸ hz₀)
              · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 2 (by decide)) hsub.2.1 (h ▸ hb₂)
            · rcases mem_insert.mp hT1 with rfl | hTs
              · rw [Finset.disjoint_left]; intro z hze hzb4
                rcases mem_erase.mp hze with ⟨hzx, hzm⟩
                simp only [mem_insert, mem_singleton, hzx, false_or] at hzm
                rcases hzm with rfl | rfl
                · exact (mem_union.mp hzb4).elim (hsub.1.2.1 b) (hsub.1.2.1 4)
                · exact (mem_union.mp hzb4).elim
                    (Finset.disjoint_left.mp (hsub.1.2.2.1 2 b (by rcases hb with rfl | rfl <;> decide)) ha₂)
                    (Finset.disjoint_left.mp (hsub.1.2.2.1 2 4 (by decide)) ha₂)
              · exfalso
                rcases mem_insert.mp ((hPs_p T hTs).2.2.1 hxT) with h | hp
                · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
                · exact hx_notU0 hp
          have hz_er_disj : ∀ (b : Fin 5), (b = 1 ∨ b = 4) →
              ∀ T ∈ insert ({u, z₀, b₂} : Finset V) (insert ({u, x₀, a₂} : Finset V) P_star),
                z₀ ∈ T → Disjoint (T.erase z₀) (A 0 ∪ A b) := by
            intro b hb T hT hzT
            rcases mem_insert.mp hT with rfl | hT1
            · rw [Finset.disjoint_left]; intro z hze hz0b
              rcases mem_erase.mp hze with ⟨hzz, hzm⟩
              simp only [mem_insert, mem_singleton, hzz, false_or] at hzm
              rcases hzm with rfl | rfl
              · exact (mem_union.mp hz0b).elim (hsub.1.2.1 0) (hsub.1.2.1 b)
              · exact (mem_union.mp hz0b).elim
                  (Finset.disjoint_left.mp (hsub.1.2.2.1 2 0 (by decide)) hb₂)
                  (Finset.disjoint_left.mp (hsub.1.2.2.1 2 b (by rcases hb with rfl | rfl <;> decide)) hb₂)
            · exfalso
              rcases mem_insert.mp (hP1_s T hT1 hzT) with h | hp
              · exact hsub.1.2.1 0 (h ▸ hz₀)
              · exact hz_notU1 hp
          exact fpack_of_base_and_apex_packing hsub ht hbal hz₀
            (by rw [hPu_c, hP1_c, hPs_c, hV₀_card]; omega) hPu_p hPu_i
            (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 1 4 (by decide))
                (hx_er_disj 1 (Or.inr rfl)) e (by rwa [crossEdges_comm]),
              not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
                (fun T hT hy ↦ False.elim (hy_not T hT hy)) e he⟩)
            (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
                (hz_er_disj 1 (Or.inl rfl)) e he,
              not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
                (fun T hT hy ↦ False.elim (hy_not T hT hy)) e he⟩)
            (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
                (hz_er_disj 4 (Or.inr rfl)) e he,
              not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
                (hx_er_disj 0 (Or.inl rfl)) e he⟩)

/-- **Lemma 5.8 (`lem:pentagon-balanced-mistake`, `arXiv:2008.05311` L1010–L1020 & L1312–L1396,
`0` `sorry`s)**:
Extending a strict 1-flip balanced pentagon blow-up (`t ∈ {3, 4}`, `t ≤ |A_i| ≤ t + 1`). -/
theorem lem_pentagon_balanced_mistake {G : SimpleGraph V} {u x₀ y₀ : V} {A : Fin 5 → Finset V}
    (hsub : IsSubStrictOneFlip G u A x₀ y₀)
    {t : ℕ} (ht : t = 3 ∨ t = 4)
    (hbal : ∀ i : Fin 5, t ≤ (A i).card ∧ (A i).card ≤ t + 1) :
    (∃ (p : V → Fin 5) (i₀ : Fin 5),
      (A i₀).card = t ∧
      blobMultiset p = blobMultiset (extendPart A i₀) ∧
      IsOneFlipPentagonBlowup G p) ∨
    3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
  classical
  let A_clean (i : Fin 5) : Finset V :=
    if i = 1 then (A 1).erase y₀ else if i = 4 then (A 4).erase x₀ else A i
  have hAc_sub : ∀ i : Fin 5, A_clean i ⊆ A i := by
    intro i; dsimp only [A_clean]; split_ifs with h1 h4
    · subst h1; exact erase_subset _ _
    · subst h4; exact erase_subset _ _
    · exact Subset.refl _
  have hAc_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A_clean i) (A_clean j) :=
    fun i j hij ↦ (hsub.1.2.2.1 i j hij).mono (hAc_sub i) (hAc_sub j)
  have hAc_card : ∀ i : Fin 5,
      ((i = 1 ∨ i = 4) ∧ t - 1 ≤ (A_clean i).card) ∨
      (i ≠ 1 ∧ i ≠ 4 ∧ t ≤ (A_clean i).card) := by
    intro i
    by_cases h1 : i = 1
    · subst h1; left; refine ⟨Or.inl rfl, ?_⟩
      simp only [A_clean, ↓reduceIte, card_erase_of_mem hsub.2.2.1]; have := (hbal 1).1; omega
    · by_cases h4 : i = 4
      · subst h4; left; refine ⟨Or.inr rfl, ?_⟩
        have h41 : (4 : Fin 5) ≠ 1 := by decide
        simp only [A_clean, h41, ↓reduceIte, card_erase_of_mem hsub.2.1]; have := (hbal 4).1; omega
      · right; refine ⟨h1, h4, ?_⟩
        simp only [A_clean, h1, h4, ↓reduceIte]; exact (hbal i).1
  have hAc_ge2 : ∀ i : Fin 5, 2 ≤ (A_clean i).card := by
    intro i; rcases hAc_card i with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hAc_ne : ∀ i : Fin 5, (A_clean i).Nonempty :=
    fun i ↦ Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hAc_ge2 i))
  have hx_not_Ac : ∀ i : Fin 5, x₀ ∉ A_clean i := by
    intro i hm
    by_cases h4 : i = 4
    · subst h4; have h41 : (4 : Fin 5) ≠ 1 := by decide
      simp only [A_clean, h41, ↓reduceIte, mem_erase] at hm; exact hm.1 rfl
    · exact Finset.disjoint_left.mp (hsub.1.2.2.1 4 i (Ne.symm h4)) hsub.2.1 (hAc_sub i hm)
  have hy_not_Ac : ∀ i : Fin 5, y₀ ∉ A_clean i := by
    intro i hm
    by_cases h1 : i = 1
    · subst h1; simp only [A_clean, ↓reduceIte, mem_erase] at hm; exact hm.1 rfl
    · exact Finset.disjoint_left.mp (hsub.1.2.2.1 1 i (Ne.symm h1)) hsub.2.2.1 (hAc_sub i hm)
  have hAc_red : ∀ i j : Fin 5, (j - i = 1 ∨ j - i = 4) →
      ∀ x ∈ A_clean i, ∀ y ∈ A_clean j, G.Adj x y :=
    fun i j h14 x hx y hy ↦ hsub.2.2.2.2.1 i j h14 x (hAc_sub i hx) y (hAc_sub j hy)
  have hAc_blue : ∀ i j : Fin 5, (j - i = 2 ∨ j - i = 3) →
      ∀ x ∈ A_clean i, ∀ y ∈ A_clean j, ¬ G.Adj x y := by
    intro i j h23 x hx y hy
    refine hsub.2.2.2.2.2 i j h23 x (hAc_sub i hx) y (hAc_sub j hy) fun heq ↦ ?_
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hx_not_Ac i hx
    · exact hx_not_Ac j hy
  -- Case 1 (`L1324–L1327`): 2 disjoint bad transversals in `A_clean`:
  by_cases hbad2 : ∃ S₁ S₂ : Fin 5 → V,
      (∀ i : Fin 5, S₁ i ∈ A_clean i ∧ S₂ i ∈ A_clean i ∧ S₁ i ≠ S₂ i) ∧
      hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₁ i))) ∧
      hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₂ i)))
  · right
    obtain ⟨S₁, S₂, hS12, hb1, hb2⟩ := hbad2
    let m := t - 3
    have hrem_ge : ∀ i : Fin 5, m ≤ (A_clean i \ {S₁ i, S₂ i}).card := by
      intro i
      have hs2 : ({S₁ i, S₂ i} : Finset V) ⊆ A_clean i := by
        intro z hz; simp at hz; rcases hz with rfl | rfl
        · exact (hS12 i).1
        · exact (hS12 i).2.1
      rw [Finset.card_sdiff_of_subset hs2, card_pair (hS12 i).2.2]
      rcases hAc_card i with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
    choose R hR_sub hR_card using fun i ↦ Finset.exists_subset_card_eq (hrem_ge i)
    let eR (i : Fin 5) : Fin m ≃ {v // v ∈ R i} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card i])).symm
    let S_ext (r : Fin m) (i : Fin 5) : V := (eR i r).1
    have hS_ext_Ac : ∀ (r : Fin m) (i : Fin 5), S_ext r i ∈ A_clean i :=
      fun r i ↦ (mem_sdiff.mp (hR_sub i (eR i r).2)).1
    have hS_ext_ne12 : ∀ (r : Fin m) (i : Fin 5), S_ext r i ≠ S₁ i ∧ S_ext r i ≠ S₂ i := by
      intro r i
      have hnot := (mem_sdiff.mp (hR_sub i (eR i r).2)).2
      simp only [mem_insert, mem_singleton, not_or] at hnot; exact hnot
    have h0_sub : ({S₁ 0, S₂ 0} ∪ R 0 : Finset V) ⊆ A 0 := by
      refine union_subset ?_ ((hR_sub 0).trans (sdiff_subset.trans (hAc_sub 0)))
      intro z hz; simp at hz; rcases hz with rfl | rfl
      · exact hAc_sub 0 (hS12 0).1
      · exact hAc_sub 0 (hS12 0).2.1
    have h0_disj : Disjoint ({S₁ 0, S₂ 0} : Finset V) (R 0) :=
      Finset.disjoint_right.mpr fun _ hz ↦ (mem_sdiff.mp (hR_sub 0 hz)).2
    obtain ⟨z₀, hz₀_sd⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset h0_sub, card_union_of_disjoint h0_disj,
        card_pair (hS12 0).2.2, hR_card 0]
      have := (hbal 0).1; omega : 0 < (A 0 \ ({S₁ 0, S₂ 0} ∪ R 0)).card)
    have hz₀ : z₀ ∈ A 0 := (mem_sdiff.mp hz₀_sd).1
    have hz₀_not : z₀ ∉ ({S₁ 0, S₂ 0} : Finset V) ∪ R 0 := (mem_sdiff.mp hz₀_sd).2
    obtain ⟨T1a, T1b, h1_ne, h1_int, hu1a, hu1b, hc1a, hc1b, hs1a, hs1b, hk1a, hk1b, _⟩ :=
      obs_quintuple_sets_two hsub.1.2.1 hsub.1.2.2.1 hAc_sub hAc_red hAc_blue
        (fun i ↦ (hS12 i).1) hb1
    obtain ⟨T2a, T2b, h2_ne, h2_int, hu2a, hu2b, hc2a, hc2b, hs2a, hs2b, hk2a, hk2b, _⟩ :=
      obs_quintuple_sets_two hsub.1.2.1 hsub.1.2.2.1 hAc_sub hAc_red hAc_blue
        (fun i ↦ (hS12 i).2.1) hb2
    choose Text hText using fun r : Fin m ↦
      obs_quintuple_sets_one hsub.1.2.1 hsub.1.2.2.1 hAc_sub hAc_red hAc_blue (hS_ext_Ac r)
    have hdisj_pools : ∀ {f g : Fin 5 → V},
        (∀ i, f i ∈ A_clean i) → (∀ i, g i ∈ A_clean i) → (∀ i, f i ≠ g i) →
        Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
      intro f g hf hg hfg; rw [Finset.disjoint_left]; intro z hzf hzg
      obtain ⟨i, _, rfl⟩ := mem_image.mp hzf; obtain ⟨j, _, hEq⟩ := mem_image.mp hzg
      by_cases hij : i = j
      · subst hij; exact hfg i hEq.symm
      · exact Finset.disjoint_left.mp (hAc_disj i j hij) (hf i) (hEq ▸ hg j)
    have hpool_12 := hdisj_pools (fun i ↦ (hS12 i).1) (fun i ↦ (hS12 i).2.1) (fun i ↦ (hS12 i).2.2)
    have hpool_1r : ∀ r : Fin m, Disjoint (Finset.univ.image S₁) (Finset.univ.image (S_ext r)) :=
      fun r ↦ hdisj_pools (fun i ↦ (hS12 i).1) (hS_ext_Ac r) (fun i ↦ (hS_ext_ne12 r i).1.symm)
    have hpool_2r : ∀ r : Fin m, Disjoint (Finset.univ.image S₂) (Finset.univ.image (S_ext r)) :=
      fun r ↦ hdisj_pools (fun i ↦ (hS12 i).2.1) (hS_ext_Ac r) (fun i ↦ (hS_ext_ne12 r i).2.symm)
    have hpool_rr : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ →
        Disjoint (Finset.univ.image (S_ext r₁)) (Finset.univ.image (S_ext r₂)) :=
      fun {r₁ r₂} hne ↦ hdisj_pools (hS_ext_Ac r₁) (hS_ext_Ac r₂) fun i h ↦
        hne ((eR i).injective (Subtype.ext h))
    have hinter_of_disj : ∀ {X₁ X₂ U₁ U₂ : Finset V},
        X₁ ⊆ insert u U₁ → X₂ ⊆ insert u U₂ → Disjoint U₁ U₂ → X₁ ∩ X₂ ⊆ {u} := by
      intro X₁ X₂ U₁ U₂ h1 h2 hd z hz
      rcases mem_inter.mp hz with ⟨z1, z2⟩
      rcases mem_insert.mp (h1 z1) with rfl | u1
      · exact mem_singleton_self _
      · rcases mem_insert.mp (h2 z2) with rfl | u2
        · exact mem_singleton_self _
        · exact False.elim (Finset.disjoint_left.mp hd u1 u2)
    have hnot_sub_u : ∀ {T : Finset V}, (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) → ¬ (T ⊆ {u}) := by
      intro T hcl hsu
      have hc3 : T.card = 3 := hcl.elim (fun h ↦ h.2) (fun h ↦ h.2)
      have hle1 := Finset.card_le_card hsu; rw [card_singleton] at hle1; omega
    let P12 : Finset (Finset V) := {T1a, T1b} ∪ {T2a, T2b}
    have hdisj_1_2 : Disjoint ({T1a, T1b} : Finset (Finset V)) {T2a, T2b} := by
      rw [Finset.disjoint_left]; intro T hT1 hT2
      have hs1 : T ⊆ insert u (Finset.univ.image S₁) := by
        simp at hT1; rcases hT1 with rfl | rfl <;> assumption
      have hs2 : T ⊆ insert u (Finset.univ.image S₂) := by
        simp at hT2; rcases hT2 with rfl | rfl <;> assumption
      have hc : G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T := by
        simp at hT1; rcases hT1 with rfl | rfl <;> assumption
      exact hnot_sub_u hc (by simpa using hinter_of_disj hs1 hs2 hpool_12)
    let P_ext : Finset (Finset V) := Finset.univ.image Text
    have hText_inj : Function.Injective Text := by
      intro r₁ r₂ hEq; by_contra hne
      have hr1 : Text r₁ ⊆ insert u (Finset.univ.image (S_ext r₂)) := by
        rw [hEq]; exact (hText r₂).2.2.1
      have hsub_u := hinter_of_disj (hText r₁).2.2.1 hr1 (hpool_rr hne)
      rw [Finset.inter_self] at hsub_u
      exact hnot_sub_u (hText r₁).2.1 hsub_u
    have hdisj_12_ext : Disjoint P12 P_ext := by
      rw [Finset.disjoint_left]; intro T h12 hE
      obtain ⟨r, _, rfl⟩ := mem_image.mp hE
      rcases mem_union.mp h12 with h1 | h2
      · have hs1 : Text r ⊆ insert u (Finset.univ.image S₁) := by
          simp at h1; rcases h1 with h | h <;> rwa [h]
        exact hnot_sub_u (hText r).2.1 (by simpa using hinter_of_disj hs1 (hText r).2.2.1 (hpool_1r r))
      · have hs2 : Text r ⊆ insert u (Finset.univ.image S₂) := by
          simp at h2; rcases h2 with h | h <;> rwa [h]
        exact hnot_sub_u (hText r).2.1 (by simpa using hinter_of_disj hs2 (hText r).2.2.1 (hpool_2r r))
    let P_u := P12 ∪ P_ext
    have hPu_card : P_u.card = t + 1 := by
      dsimp only [P_u, P12, P_ext]
      rw [card_union_of_disjoint hdisj_12_ext, card_union_of_disjoint hdisj_1_2,
        card_pair h1_ne, card_pair h2_ne, card_image_of_injective _ hText_inj,
        Finset.card_univ, Fintype.card_fin]; omega
    have hPu_prop : ∀ T ∈ P_u, u ∈ T ∧ (G.IsNClique 3 T ∨ Gᶜ.IsNClique 3 T) ∧
        ∀ i : Fin 5, (T ∩ A i).card ≤ 1 := by
      intro T hT
      rcases mem_union.mp hT with h12 | hE
      · rcases mem_union.mp h12 with h1 | h2
        · simp only [mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact ⟨hu1a, hc1a, hk1a⟩
          · exact ⟨hu1b, hc1b, hk1b⟩
        · simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact ⟨hu2a, hc2a, hk2a⟩
          · exact ⟨hu2b, hc2b, hk2b⟩
      · obtain ⟨r, _, rfl⟩ := mem_image.mp hE
        exact ⟨(hText r).1, (hText r).2.1, (hText r).2.2.2⟩
    have hPu_int : ∀ T₁ ∈ P_u, ∀ T₂ ∈ P_u, T₁ ≠ T₂ → T₁ ∩ T₂ ⊆ {u} := by
      intro T₁ h1 T₂ h2 hne
      rcases mem_union.mp h1 with h1_12 | h1E <;> rcases mem_union.mp h2 with h2_12 | h2E
      · rcases mem_union.mp h1_12 with h1a | h1b <;> rcases mem_union.mp h2_12 with h2a | h2b
        · simp only [mem_insert, mem_singleton] at h1a h2a
          rcases h1a with rfl | rfl <;> rcases h2a with rfl | rfl
          · exact False.elim (hne rfl)
          · exact h1_int
          · rw [inter_comm]; exact h1_int
          · exact False.elim (hne rfl)
        · have s1 : T₁ ⊆ insert u (Finset.univ.image S₁) := by
            simp at h1a; rcases h1a with rfl | rfl <;> assumption
          have s2 : T₂ ⊆ insert u (Finset.univ.image S₂) := by
            simp at h2b; rcases h2b with rfl | rfl <;> assumption
          exact hinter_of_disj s1 s2 hpool_12
        · have s1 : T₁ ⊆ insert u (Finset.univ.image S₂) := by
            simp at h1b; rcases h1b with rfl | rfl <;> assumption
          have s2 : T₂ ⊆ insert u (Finset.univ.image S₁) := by
            simp at h2a; rcases h2a with rfl | rfl <;> assumption
          exact hinter_of_disj s1 s2 hpool_12.symm
        · simp only [mem_insert, mem_singleton] at h1b h2b
          rcases h1b with rfl | rfl <;> rcases h2b with rfl | rfl
          · exact False.elim (hne rfl)
          · exact h2_int
          · rw [inter_comm]; exact h2_int
          · exact False.elim (hne rfl)
      · obtain ⟨r, _, rfl⟩ := mem_image.mp h2E
        rcases mem_union.mp h1_12 with h1a | h1b
        · have s1 : T₁ ⊆ insert u (Finset.univ.image S₁) := by
            simp at h1a; rcases h1a with rfl | rfl <;> assumption
          exact hinter_of_disj s1 (hText r).2.2.1 (hpool_1r r)
        · have s1 : T₁ ⊆ insert u (Finset.univ.image S₂) := by
            simp at h1b; rcases h1b with rfl | rfl <;> assumption
          exact hinter_of_disj s1 (hText r).2.2.1 (hpool_2r r)
      · obtain ⟨r, _, rfl⟩ := mem_image.mp h1E
        rcases mem_union.mp h2_12 with h2a | h2b
        · have s2 : T₂ ⊆ insert u (Finset.univ.image S₁) := by
            simp at h2a; rcases h2a with rfl | rfl <;> assumption
          exact hinter_of_disj (hText r).2.2.1 s2 (hpool_1r r).symm
        · have s2 : T₂ ⊆ insert u (Finset.univ.image S₂) := by
            simp at h2b; rcases h2b with rfl | rfl <;> assumption
          exact hinter_of_disj (hText r).2.2.1 s2 (hpool_2r r).symm
      · obtain ⟨r₁, _, rfl⟩ := mem_image.mp h1E; obtain ⟨r₂, _, rfl⟩ := mem_image.mp h2E
        exact hinter_of_disj (hText r₁).2.2.1 (hText r₂).2.2.1
          (hpool_rr fun h ↦ hne (congrArg Text h))
    have hnot_xyz : ∀ T ∈ P_u, x₀ ∉ T ∧ y₀ ∉ T ∧ z₀ ∉ T := by
      have hS_avoid : ∀ {f : Fin 5 → V} (hf : ∀ i, f i ∈ A_clean i) (hf0 : f 0 ∈ ({S₁ 0, S₂ 0} : Finset V) ∪ R 0)
          {T : Finset V} (hTs : T ⊆ insert u (Finset.univ.image f)),
          x₀ ∉ T ∧ y₀ ∉ T ∧ z₀ ∉ T := by
        intro f hf hf0 T hTs
        refine ⟨fun hx ↦ ?_, fun hy ↦ ?_, fun hz ↦ ?_⟩
        · rcases mem_insert.mp (hTs hx) with h | hzf
          · exact hsub.1.2.1 4 (h ▸ hsub.2.1)
          · obtain ⟨i, _, hEq⟩ := mem_image.mp hzf; exact hx_not_Ac i (hEq ▸ hf i)
        · rcases mem_insert.mp (hTs hy) with h | hzf
          · exact hsub.1.2.1 1 (h ▸ hsub.2.2.1)
          · obtain ⟨i, _, hEq⟩ := mem_image.mp hzf; exact hy_not_Ac i (hEq ▸ hf i)
        · rcases mem_insert.mp (hTs hz) with h | hzf
          · exact hsub.1.2.1 0 (h ▸ hz₀)
          · obtain ⟨i, _, hEq⟩ := mem_image.mp hzf
            by_cases hi0 : i = 0
            · subst hi0; exact hz₀_not (hEq ▸ hf0)
            · exact Finset.disjoint_left.mp (hsub.1.2.2.1 i 0 hi0) (hAc_sub i (hf i)) (hEq.symm ▸ hz₀)
      intro T hT
      rcases mem_union.mp hT with h12 | hE
      · rcases mem_union.mp h12 with h1 | h2
        · simp only [mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact hS_avoid (fun i ↦ (hS12 i).1) (by simp) hs1a
          · exact hS_avoid (fun i ↦ (hS12 i).1) (by simp) hs1b
        · simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl
          · exact hS_avoid (fun i ↦ (hS12 i).2.1) (by simp) hs2a
          · exact hS_avoid (fun i ↦ (hS12 i).2.1) (by simp) hs2b
      · obtain ⟨r, _, rfl⟩ := mem_image.mp hE
        exact hS_avoid (hS_ext_Ac r) (mem_union_right _ (eR 0 r).2) (hText r).2.2.1
    exact fpack_of_base_and_apex_packing hsub ht hbal hz₀ hPu_card hPu_prop hPu_int
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
          (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 4 1 (by decide))
          (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
          (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 1 (by decide))
          (fun T hT hy ↦ False.elim ((hnot_xyz T hT).2.1 hy)) e he⟩)
      (Or.inl fun e he ↦ ⟨not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
          (fun T hT hz ↦ False.elim ((hnot_xyz T hT).2.2 hz)) e he,
        not_mem_cross_inter_of_erase_disjoint (hsub.1.2.2.1 0 4 (by decide))
          (fun T hT hx ↦ False.elim ((hnot_xyz T hT).1 hx)) e he⟩)
  · -- At most 1 bad transversal in `A_clean`:
    by_cases hbad1 : ∃ S : Fin 5 → V, (∀ i : Fin 5, S i ∈ A_clean i) ∧
        hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S i)))
    · -- Case 2 (`L1330–L1354`): exactly 1 bad transversal `S` in `A_clean`:
      obtain ⟨S, hS_mem, hS_bad⟩ := hbad1
      obtain ⟨T1a, T1b, h1_ne, h1_int, hu1a, hu1b, hc1a, hc1b, hs1a, hs1b, hk1a, hk1b, h01_or_04⟩ :=
        obs_quintuple_sets_two hsub.1.2.1 hsub.1.2.2.1 hAc_sub hAc_red hAc_blue hS_mem hS_bad
      let A' (i : Fin 5) : Finset V := (A_clean i).erase (S i)
      have hA'_ne : ∀ i : Fin 5, (A' i).Nonempty := fun i ↦
        Finset.card_pos.mp (by rw [card_erase_of_mem (hS_mem i)]; have := hAc_ge2 i; omega)
      have hA'_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A' i) (A' j) :=
        fun i j hij ↦ (hAc_disj i j hij).mono (erase_subset _ _) (erase_subset _ _)
      have hA'_nobad : ¬ ∃ S₂ : Fin 5 → V, (∀ i : Fin 5, S₂ i ∈ A' i) ∧
          hasPentagonBadConfig (fun i ↦ decide (G.Adj u (S₂ i))) := by
        rintro ⟨S₂, hS₂_mem, hS₂_bad⟩
        exact hbad2 ⟨S, S₂, fun i ↦ ⟨hS_mem i, (mem_erase.mp (hS₂_mem i)).2,
          (mem_erase.mp (hS₂_mem i)).1.symm⟩, hS_bad, hS₂_bad⟩
      obtain ⟨i₀, hred', hblue'⟩ := prop_no_bad_configs_sets G u A' hA'_ne hA'_disj hA'_nobad
      have hS_A : ∀ i : Fin 5, S i ∈ A i ∧ S i ≠ x₀ ∧ S i ≠ y₀ := fun i ↦
        ⟨hAc_sub i (hS_mem i), fun h ↦ hx_not_Ac i (h ▸ hS_mem i), fun h ↦ hy_not_Ac i (h ▸ hS_mem i)⟩
      -- Helper showing `A'_refl k = A' (-k)`:
      have hA'_refl_eq : ∀ k : Fin 5,
          ((if k = 1 then (A (-1)).erase x₀ else if k = 4 then (A (-4)).erase y₀ else A (-k)).erase (S (-k))) =
            A' (-k) := by
        intro k; dsimp only [A', A_clean]
        fin_cases k
        · rfl
        · have h41 : (4 : Fin 5) ≠ 1 := by decide
          show ((A 4).erase x₀).erase (S 4) =
            (if (4 : Fin 5) = 1 then (A 1).erase y₀ else if (4 : Fin 5) = 4 then (A 4).erase x₀ else A 4).erase (S 4)
          simp [h41]
        · rfl
        · rfl
        · have h41 : (4 : Fin 5) ≠ 1 := by decide
          show ((A 1).erase y₀).erase (S 1) =
            (if (1 : Fin 5) = 1 then (A 1).erase y₀ else if (1 : Fin 5) = 4 then (A 4).erase x₀ else A 1).erase (S 1)
          simp
      have himg_S_refl : Finset.univ.image (fun k : Fin 5 ↦ S (-k)) = Finset.univ.image S := by
        ext z; simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩
      have hrefl_case2 : (-i₀ = 2 ∨ -i₀ = 1 ∨
          (-i₀ = 0 ∧ crossEdges (A (-0)) (A (-1)) ∩ ({T1a, T1b} : Finset (Finset V)).biUnion triangleEdges = ∅)) →
          3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
        intro hnorm_neg
        have hout := balanced_mistake_case2_norm hsub.refl ht (fun i ↦ hbal (-i))
          (S := fun k ↦ S (-k))
          (fun i ↦ ⟨(hS_A (-i)).1, (hS_A (-i)).2.2, (hS_A (-i)).2.1⟩)
          h1_ne h1_int hu1a hu1b hc1a hc1b
          (himg_S_refl.symm ▸ hs1a) (himg_S_refl.symm ▸ hs1b)
          (fun k ↦ hk1a (-k)) (fun k ↦ hk1b (-k))
          (i₀ := -i₀)
          (fun x hx ↦ by
            rw [hA'_refl_eq (-i₀ + 1), hA'_refl_eq (-i₀ + 4),
              (fin5_neg_add_sub i₀).1.1, (fin5_neg_add_sub i₀).1.2, neg_neg, neg_neg, union_comm] at hx
            exact hred' x hx)
          (fun x hx ↦ by
            rw [hA'_refl_eq (-i₀ + 2), hA'_refl_eq (-i₀ + 3),
              (fin5_neg_add_sub i₀).2.1, (fin5_neg_add_sub i₀).2.2, neg_neg, neg_neg, union_comm] at hx
            exact hblue' x hx)
          hnorm_neg
        have hsum : (∑ i : Fin 5, ((A (-i)).card).choose 2) = ∑ i : Fin 5, ((A i).card).choose 2 :=
          Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ (fun _ ↦ rfl)
        rwa [hsum] at hout
      fin_cases i₀
      · rcases h01_or_04 with h01 | h04
        · exact Or.inr (balanced_mistake_case2_norm hsub ht hbal hS_A h1_ne h1_int hu1a hu1b
            hc1a hc1b hs1a hs1b hk1a hk1b hred' hblue' (Or.inr (Or.inr ⟨rfl, h01⟩)))
        · exact Or.inr (hrefl_case2 (Or.inr (Or.inr ⟨by decide, h04⟩)))
      · exact Or.inr (balanced_mistake_case2_norm hsub ht hbal hS_A h1_ne h1_int hu1a hu1b
          hc1a hc1b hs1a hs1b hk1a hk1b hred' hblue' (Or.inr (Or.inl rfl)))
      · exact Or.inr (balanced_mistake_case2_norm hsub ht hbal hS_A h1_ne h1_int hu1a hu1b
          hc1a hc1b hs1a hs1b hk1a hk1b hred' hblue' (Or.inl rfl))
      · exact Or.inr (hrefl_case2 (Or.inl (by decide)))
      · exact Or.inr (hrefl_case2 (Or.inr (Or.inl (by decide))))
    · -- Case 3 (`L1358–L1395`): 0 bad transversals in `A_clean`:
      obtain ⟨i₀, hred_c, hblue_c⟩ := prop_no_bad_configs_sets G u A_clean hAc_ne hAc_disj hbad1
      have hAc_refl_eq : ∀ k : Fin 5,
          (if k = 1 then (A (-1)).erase x₀ else if k = 4 then (A (-4)).erase y₀ else A (-k)) =
            A_clean (-k) := by
        intro k; dsimp only [A_clean]
        fin_cases k
        · rfl
        · have h41 : (4 : Fin 5) ≠ 1 := by decide
          show (A 4).erase x₀ = if (4 : Fin 5) = 1 then (A 1).erase y₀ else if (4 : Fin 5) = 4 then (A 4).erase x₀ else A 4
          simp [h41]
        · rfl
        · rfl
        · show (A 1).erase y₀ = if (1 : Fin 5) = 1 then (A 1).erase y₀ else if (1 : Fin 5) = 4 then (A 4).erase x₀ else A 1
          simp
      have hrefl_case3 : (-i₀ = 2 ∨ -i₀ = 1 ∨ (-i₀ = 0 ∧ ((G.Adj u y₀ ∧ G.Adj u x₀) ∨ ¬ G.Adj u y₀))) →
          (∃ (p : V → Fin 5) (k₀ : Fin 5),
            (A k₀).card = t ∧
            blobMultiset p = blobMultiset (extendPart A k₀) ∧
            IsOneFlipPentagonBlowup G p) ∨
          3 * ((∑ i : Fin 5, ((A i).card).choose 2 : ℕ) : ℝ) + 3 * ((t + 2 : ℕ) : ℝ) ≤ fpack G := by
        intro hnorm_neg
        refine refl_balanced_mistake_out hsub.1
          (balanced_mistake_case3_norm hsub.refl ht (fun i ↦ hbal (-i))
            (i₀ := -i₀)
            (fun x hx ↦ by
              rw [hAc_refl_eq (-i₀ + 1), hAc_refl_eq (-i₀ + 4),
                (fin5_neg_add_sub i₀).1.1, (fin5_neg_add_sub i₀).1.2, neg_neg, neg_neg, union_comm] at hx
              exact hred_c x hx)
            (fun x hx ↦ by
              rw [hAc_refl_eq (-i₀ + 2), hAc_refl_eq (-i₀ + 3),
                (fin5_neg_add_sub i₀).2.1, (fin5_neg_add_sub i₀).2.2, neg_neg, neg_neg, union_comm] at hx
              exact hblue_c x hx)
            hnorm_neg)
      fin_cases i₀
      · by_cases hux : G.Adj u x₀
        · by_cases huy : G.Adj u y₀
          · exact balanced_mistake_case3_norm hsub ht hbal hred_c hblue_c
              (Or.inr (Or.inr ⟨rfl, Or.inl ⟨hux, huy⟩⟩))
          · exact hrefl_case3 (Or.inr (Or.inr ⟨by decide, Or.inr huy⟩))
        · exact balanced_mistake_case3_norm hsub ht hbal hred_c hblue_c
            (Or.inr (Or.inr ⟨rfl, Or.inr hux⟩))
      · exact balanced_mistake_case3_norm hsub ht hbal hred_c hblue_c (Or.inr (Or.inl rfl))
      · exact balanced_mistake_case3_norm hsub ht hbal hred_c hblue_c (Or.inl rfl)
      · exact hrefl_case3 (Or.inl (by decide))
      · exact hrefl_case3 (Or.inr (Or.inl (by decide)))

end BalancedMistake

/-! ### 8. Table 1 (`table:C`), Theorem 5.1 (`thm:pentagon`), and Lemma 2.11 (`lem:pentagon`) -/

section PentagonChainObstruction

/-- Insertion into a sorted `List ℕ`. -/
def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

/-- Canonical insertion sort on `List ℕ` for permutation-invariant Table 1 lookup. -/
def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (sortNatList xs)

private lemma insNat_comm (a b : ℕ) : ∀ l : List ℕ, insNat a (insNat b l) = insNat b (insNat a l)
  | [] => by
    dsimp only [insNat]
    by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
    · have h : a = b := le_antisymm hab hba; subst h; simp
    · simp [hab, hba]
    · simp [hab, hba]
    · omega
  | c :: cs => by
    dsimp only [insNat]
    by_cases hac : a ≤ c <;> by_cases hbc : b ≤ c
    · simp only [hac, hbc, ↓reduceIte, insNat]
      by_cases hab : a ≤ b <;> by_cases hba : b ≤ a
      · have h : a = b := le_antisymm hab hba; subst h; simp
      · simp [hab, hba]
      · simp [hab, hba]
      · omega
    · simp only [hac, hbc, ↓reduceIte, insNat]
      have hnot : ¬ b ≤ a := by omega
      simp only [hnot, ↓reduceIte]
    · simp only [hac, hbc, ↓reduceIte, insNat]
      have hnot : ¬ a ≤ b := by omega
      simp only [hnot, ↓reduceIte]
    · simp only [hac, hbc, ↓reduceIte, insNat]
      rw [insNat_comm a b cs]

private lemma sortNatList_perm_eq {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    sortNatList l₁ = sortNatList l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [sortNatList, ih]
  | swap x y l => simp [sortNatList, insNat_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma perm_insNat (x : ℕ) : ∀ l : List ℕ, (x :: l).Perm (insNat x l)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp only [insNat]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans ((perm_insNat x ys).cons y)

private lemma perm_sortNatList : ∀ l : List ℕ, l.Perm (sortNatList l)
  | [] => List.Perm.refl _
  | x :: xs => ((perm_sortNatList xs).cons x).trans (perm_insNat x (sortNatList xs))

/-- The 16 unstarred pentagon-blow-up blob-size vectors $\mathcal{B}_1$ of Table 1 (`arXiv:2008.05311` L1035–L1064). -/
def B1Raw : List (List ℕ) :=
  [[3, 3, 3, 4, 4], [2, 3, 4, 4, 4], [3, 3, 3, 3, 5],
   [3, 3, 4, 4, 4], [2, 4, 4, 4, 4], [3, 3, 3, 4, 5],
   [3, 4, 4, 4, 4], [3, 3, 4, 4, 5],
   [4, 4, 4, 4, 4], [3, 4, 4, 4, 5],
   [4, 4, 4, 4, 5], [3, 4, 4, 5, 5],
   [4, 4, 4, 5, 5],
   [4, 4, 5, 5, 5],
   [4, 5, 5, 5, 5],
   [5, 5, 5, 5, 5]]

/-- The 5 starred 1-flip pentagon-blow-up blob-size vectors $\mathcal{B}_2$ of Table 1 (`arXiv:2008.05311` L1036–L1054). -/
def B2Raw : List (List ℕ) :=
  [[3, 3, 3, 4, 4],
   [3, 3, 4, 4, 4],
   [3, 4, 4, 4, 4],
   [4, 4, 4, 4, 4],
   [4, 4, 4, 4, 5]]

private lemma b1Raw_bounds : ∀ L ∈ B1Raw, ∀ x ∈ L, 2 ≤ x ∧ x ≤ 5 := by decide
private lemma b2Raw_bounds : ∀ L ∈ B2Raw, ∀ x ∈ L, 2 ≤ x ∧ x ≤ 5 := by decide

/-- Family $\mathcal{C}_1$ (`arXiv:2008.05311` L924): pentagon blow-ups with blob-size multiset in $\mathcal{B}_1$. -/
def IsInFamilyC1 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ part : V → Fin 5, IsPentagonBlowup G part ∧
    sortNatList (List.ofFn fun i : Fin 5 ↦ (blobSet part i).card) ∈ B1Raw

/-- Family $\mathcal{C}_2$ (`arXiv:2008.05311` L925): strict 1-flip pentagon blow-ups with blob-size multiset in $\mathcal{B}_2$. -/
def IsInFamilyC2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ part : V → Fin 5, IsOneFlipPentagonBlowup G part ∧ ¬ IsPentagonBlowup G part ∧
    sortNatList (List.ofFn fun i : Fin 5 ↦ (blobSet part i).card) ∈ B2Raw

/-- Full Table 1 family $\mathcal{C} = \mathcal{C}_1 \cup \mathcal{C}_2$ (`arXiv:2008.05311` §5). -/
def IsInFamilyC {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsInFamilyC1 G ∨ IsInFamilyC2 G

private def bumpVec (v : Fin 5 → ℕ) (i₀ : Fin 5) : Fin 5 → ℕ :=
  fun j ↦ if j = i₀ then v j + 1 else v j

private def validPentNextProp (w : Fin 5 → ℕ) : Prop :=
  sortNatList (List.ofFn w) ∈ B1Raw ∨
  ((∀ i : Fin 5, 2 ≤ w i) ∧
   (∀ i j : Fin 5, w i ≤ w j + 2) ∧
   let n1 := ∑ i : Fin 5, w i
   n1 * (n1 - 1) < 4 * (3 * ∑ i : Fin 5, (w i).choose 2))

private instance instDecidableValidPentNextProp (w : Fin 5 → ℕ) :
    Decidable (validPentNextProp w) := by
  unfold validPentNextProp; infer_instance

private def validOneFlipNextProp (w : Fin 5 → ℕ) : Prop :=
  validPentNextProp w ∧
  (sortNatList (List.ofFn w) ∈ B2Raw ∨
   ((∀ i : Fin 5, 3 ≤ w i ∧ w i ≤ 6) ∧
    (∀ i j : Fin 5, w i ≤ w j + 1) ∧
    let n1 := ∑ i : Fin 5, w i
    n1 * (n1 - 1) < 4 * (3 * (∑ i : Fin 5, (w i).choose 2) + 3)))

private instance instDecidableValidOneFlipNextProp (w : Fin 5 → ℕ) :
    Decidable (validOneFlipNextProp w) := by
  unfold validOneFlipNextProp; infer_instance

private def vec5 (a₀ a₁ a₂ a₃ a₄ : ℕ) (i : Fin 5) : ℕ :=
  if i = 0 then a₀ else if i = 1 then a₁ else if i = 2 then a₂ else if i = 3 then a₃ else a₄

/-- Finite `1,024`-case kernel-`decide` certificate verifying every $\mathcal{B}_1$ row of Table 1! -/
private lemma fin4_table1_b1_cert :
    ∀ d₀ d₁ d₂ d₃ d₄ : Fin 4,
      let v : Fin 5 → ℕ := vec5 (d₀.val + 2) (d₁.val + 2) (d₂.val + 2) (d₃.val + 2) (d₄.val + 2)
      let n : ℕ := ∑ i : Fin 5, v i
      let sc : ℕ := ∑ i : Fin 5, (v i).choose 2
      sortNatList (List.ofFn v) ∈ B1Raw →
      -- (1) Lemma 5.5 (`lem_pentagon_balanced`):
      (∃ t ∈ ({3, 4, 5} : Finset ℕ),
        (∀ i : Fin 5, t ≤ v i ∧ v i ≤ t + 1) ∧
        (∀ i₀ : Fin 5, validPentNextProp (bumpVec v i₀)) ∧
        (∀ i₀ : Fin 5, v i₀ = t → validOneFlipNextProp (bumpVec v i₀)) ∧
        (n + 1) * n < 4 * (3 * sc + 3 * (t + 2))) ∨
      -- (2) Lemma 5.6 (`lem_pentagon_two_to_five`):
      (((∀ i : Fin 5, 3 ≤ v i ∧ v i ≤ 5) ∨
        (∃ i₂ : Fin 5, v i₂ = 2 ∧ ∀ j : Fin 5, j ≠ i₂ → 3 ≤ v j ∧ v j ≤ 4)) ∧
       (∀ i₀ : Fin 5, v i₀ ≤ 3 → validPentNextProp (bumpVec v i₀)) ∧
       (∀ i₀ : Fin 5, v i₀ = 2 → validOneFlipNextProp (bumpVec v i₀)) ∧
       (n + 1) * n < 4 * (3 * sc + 12)) ∨
      -- (3) Lemma 5.7 (`lem_pentagon_three_four_four_four_five`):
      (∃ i₃ i₅ : Fin 5, i₃ ≠ i₅ ∧ v i₃ = 3 ∧ v i₅ = 5 ∧
        (∀ j : Fin 5, j ≠ i₃ → j ≠ i₅ → v j = 4) ∧
        (∀ i₀ : Fin 5, v i₀ ≤ 4 → validPentNextProp (bumpVec v i₀)) ∧
        (∀ i₀ : Fin 5, v i₀ = 3 → validOneFlipNextProp (bumpVec v i₀)) ∧
        (n + 1) * n < 4 * (3 * sc + 15)) := by
  decide

/-- Finite `1,024`-case kernel-`decide` certificate verifying every $\mathcal{B}_2$ row of Table 1! -/
private lemma fin4_table1_b2_cert :
    ∀ d₀ d₁ d₂ d₃ d₄ : Fin 4,
      let v : Fin 5 → ℕ := vec5 (d₀.val + 2) (d₁.val + 2) (d₂.val + 2) (d₃.val + 2) (d₄.val + 2)
      let n : ℕ := ∑ i : Fin 5, v i
      let sc : ℕ := ∑ i : Fin 5, (v i).choose 2
      sortNatList (List.ofFn v) ∈ B2Raw →
      ∃ t ∈ ({3, 4} : Finset ℕ),
        (∀ i : Fin 5, t ≤ v i ∧ v i ≤ t + 1) ∧
        (∀ i₀ : Fin 5, v i₀ = t → validOneFlipNextProp (bumpVec v i₀)) ∧
        (n + 1) * n < 4 * (3 * sc + 3 * (t + 2)) := by
  decide

private lemma isSubPartition_map_succAbove {n : ℕ} (u : Fin (n + 1)) {part : Fin n → Fin 5}
    (hsurj : Function.Surjective part) :
    IsSubPartition u (fun i : Fin 5 ↦ (blobSet part i).map u.succAboveEmb) := by
  refine ⟨fun i ↦ ?_, fun i ↦ notMem_map_succAbove u _, fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hsurj i
    exact ⟨u.succAbove x, mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩, rfl⟩⟩
  · rw [Finset.disjoint_left]; intro z hzi hzj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hzi
    obtain ⟨y, hy, hEq⟩ := mem_map.mp hzj
    have hxy : y = x := u.succAboveEmb.injective hEq
    subst hxy
    exact Finset.disjoint_left.mp (pairwise_disjoint_blobSet part hij) hx hy
  · ext z; simp only [mem_biUnion, mem_univ, true_and, mem_map, Fin.coe_succAboveEmb, mem_erase, and_true]
    constructor
    · rintro ⟨i, x, _, rfl⟩; exact Fin.succAbove_ne u x
    · intro hzu
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hzu
      exact ⟨part x, x, mem_filter.mpr ⟨mem_univ x, rfl⟩, rfl⟩

private lemma subPentagon_of_deleteVertex {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (u : Fin (n + 1))
    {part : Fin n → Fin 5} (hp : IsPentagonBlowup (deleteVertex G u) part) :
    IsSubPentagon G u (fun i : Fin 5 ↦ (blobSet part i).map u.succAboveEmb) := by
  refine ⟨isSubPartition_map_succAbove u hp.1,
    fun i j h14 x hx y hy ↦ ?_, fun i j h23 x hx y hy ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hp.2.1 a b (by rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]; exact h14)
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hp.2.2 a b (by rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]; exact h23)

private lemma subStrictOneFlip_of_deleteVertex {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (u : Fin (n + 1))
    {part : Fin n → Fin 5} {x₀ y₀ : Fin n}
    (hn : IsNormalizedStrictOneFlip (deleteVertex G u) part x₀ y₀) :
    IsSubStrictOneFlip G u (fun i : Fin 5 ↦ (blobSet part i).map u.succAboveEmb)
      (u.succAbove x₀) (u.succAbove y₀) := by
  refine ⟨isSubPartition_map_succAbove u hn.1,
    mem_map.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ x₀, hn.2.1⟩, rfl⟩,
    mem_map.mpr ⟨y₀, mem_filter.mpr ⟨mem_univ y₀, hn.2.2.1⟩, rfl⟩,
    hn.2.2.2.1,
    fun i j h14 x hx y hy ↦ ?_,
    fun i j h23 x hx y hy hne ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hn.2.2.2.2.1 a b (by rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]; exact h14)
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    refine hn.2.2.2.2.2 a b (by rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]; exact h23) fun hEq ↦ hne ?_
    rw [Sym2.eq_iff] at hEq ⊢
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private lemma familyC_of_validPentNext {m : ℕ} {G : SimpleGraph (Fin m)}
    (hfpack : fpack G ≤ (m : ℝ) * ((m : ℝ) - 1) / 4)
    {p : Fin m → Fin 5} (hp : IsPentagonBlowup G p)
    {w : Fin 5 → ℕ}
    (hw_perm : (List.ofFn fun i : Fin 5 ↦ (blobSet p i).card).Perm (List.ofFn w))
    (hvalid : validPentNextProp w) :
    IsInFamilyC G := by
  rcases hvalid with hB1 | ⟨hge2, hdiff2, hstrict_pack⟩
  · exact Or.inl ⟨p, hp, (sortNatList_perm_eq hw_perm).trans rfl ▸ hB1⟩
  · exfalso
    have hmem_w : ∀ i : Fin 5, (blobSet p i).card ∈ List.ofFn w := fun i ↦
      hw_perm.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hp_ge2 : ∀ i : Fin 5, 2 ≤ (blobSet p i).card := by
      intro i; obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hmem_w i); rw [← hj]; exact hge2 j
    have hp_diff2 : ∀ i j : Fin 5, (blobSet p i).card ≤ (blobSet p j).card + 2 := by
      intro i j
      obtain ⟨i', hi'⟩ := List.mem_ofFn.mp (hmem_w i)
      obtain ⟨j', hj'⟩ := List.mem_ofFn.mp (hmem_w j)
      rw [← hi', ← hj']; exact hdiff2 i' j'
    have hpack_eq := prop_pentagon_packing_a hp hp_ge2 hp_diff2
    have hsum_w : (∑ i : Fin 5, w i) = m := by
      have h1 : (List.ofFn fun i : Fin 5 ↦ (blobSet p i).card).sum = (List.ofFn w).sum :=
        hw_perm.sum_eq
      rw [List.sum_ofFn, List.sum_ofFn] at h1
      rw [← h1, sum_card_blobSet p, Fintype.card_fin]
    have hsum_c2 : (∑ i : Fin 5, ((blobSet p i).card).choose 2) = ∑ i : Fin 5, (w i).choose 2 := by
      have h1 := (hw_perm.map (fun x : ℕ ↦ x.choose 2)).sum_eq
      have hmapL : ∀ f : Fin 5 → ℕ, (List.ofFn f).map (fun x ↦ x.choose 2) =
          List.ofFn (fun i ↦ (f i).choose 2) := fun f ↦ by simp
      rw [hmapL, hmapL, List.sum_ofFn, List.sum_ofFn] at h1; exact h1
    dsimp only at hstrict_pack
    rw [hsum_w] at hstrict_pack
    rw [hsum_c2] at hpack_eq
    have hm1 : 1 ≤ m := by
      have h2 := hp_ge2 0
      have hle : (blobSet p 0).card ≤ m :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      omega
    have hcast : ((m * (m - 1) : ℕ) : ℝ) < ((4 * (3 * ∑ i : Fin 5, (w i).choose 2) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hstrict_pack
    rw [Nat.cast_mul, Nat.cast_sub hm1] at hcast
    push_cast at hcast hpack_eq
    linarith

private lemma familyC_of_validOneFlipNext {m : ℕ} {G : SimpleGraph (Fin m)}
    (hfpack : fpack G ≤ (m : ℝ) * ((m : ℝ) - 1) / 4)
    {p : Fin m → Fin 5} (h1f : IsOneFlipPentagonBlowup G p)
    {w : Fin 5 → ℕ}
    (hw_perm : (List.ofFn fun i : Fin 5 ↦ (blobSet p i).card).Perm (List.ofFn w))
    (hvalid : validOneFlipNextProp w) :
    IsInFamilyC G := by
  by_cases hp : IsPentagonBlowup G p
  · exact familyC_of_validPentNext hfpack hp hw_perm hvalid.1
  · rcases hvalid.2 with hB2 | ⟨h36, hdiff1, hstrict_pack⟩
    · exact Or.inr ⟨p, h1f, hp, (sortNatList_perm_eq hw_perm) ▸ hB2⟩
    · exfalso
      have hmem_w : ∀ i : Fin 5, (blobSet p i).card ∈ List.ofFn w := fun i ↦
        hw_perm.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hp_36 : ∀ i : Fin 5, 3 ≤ (blobSet p i).card ∧ (blobSet p i).card ≤ 6 := by
        intro i; obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hmem_w i); rw [← hj]; exact h36 j
      have hp_diff1 : ∀ i j : Fin 5, (blobSet p i).card ≤ (blobSet p j).card + 1 := by
        intro i j
        obtain ⟨i', hi'⟩ := List.mem_ofFn.mp (hmem_w i)
        obtain ⟨j', hj'⟩ := List.mem_ofFn.mp (hmem_w j)
        rw [← hi', ← hj']; exact hdiff1 i' j'
      have hpack_eq := prop_pentagon_packing_b h1f hp (fun i ↦ (hp_36 i).1) (fun i ↦ (hp_36 i).2) hp_diff1
      have hsum_w : (∑ i : Fin 5, w i) = m := by
        have h1 : (List.ofFn fun i : Fin 5 ↦ (blobSet p i).card).sum = (List.ofFn w).sum :=
          hw_perm.sum_eq
        rw [List.sum_ofFn, List.sum_ofFn] at h1
        rw [← h1, sum_card_blobSet p, Fintype.card_fin]
      have hsum_c2 : (∑ i : Fin 5, ((blobSet p i).card).choose 2) = ∑ i : Fin 5, (w i).choose 2 := by
        have h1 := (hw_perm.map (fun x : ℕ ↦ x.choose 2)).sum_eq
        have hmapL : ∀ f : Fin 5 → ℕ, (List.ofFn f).map (fun x ↦ x.choose 2) =
            List.ofFn (fun i ↦ (f i).choose 2) := fun f ↦ by simp
        rw [hmapL, hmapL, List.sum_ofFn, List.sum_ofFn] at h1; exact h1
      dsimp only at hstrict_pack
      rw [hsum_w] at hstrict_pack
      rw [hsum_c2] at hpack_eq
      have hm1 : 1 ≤ m := by
        have h3 := (hp_36 0).1
        have hle : (blobSet p 0).card ≤ m :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
        omega
      have hcast : ((m * (m - 1) : ℕ) : ℝ) < ((4 * (3 * (∑ i : Fin 5, (w i).choose 2) + 3) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hstrict_pack
      rw [Nat.cast_mul, Nat.cast_sub hm1] at hcast
      push_cast at hcast hpack_eq
      linarith

/-- One-step upward propagation along Table 1 (`thm:pentagon`, `arXiv:2008.05311` §5.3):
if `deleteVertex G u ∈ 𝒞` (`G : SimpleGraph (Fin (j + 1))`) and `fpack G ≤ (j + 1) * j / 4`,
then `G ∈ 𝒞` as well (so in particular `j + 1 ≤ 25`, making `j = 25 → 26` impossible!). -/
theorem familyC_step {j : ℕ} {G : SimpleGraph (Fin (j + 1))} (u : Fin (j + 1))
    (hdel : IsInFamilyC (deleteVertex G u))
    (hfpack : fpack G ≤ ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) / 4) :
    IsInFamilyC G := by
  have hfpack' : fpack G ≤ ((j + 1 : ℕ) : ℝ) * (j : ℝ) / 4 := by
    push_cast at hfpack ⊢; linarith
  rcases hdel with ⟨part, hp, hB1⟩ | ⟨part, h1f, hnot_p, hB2⟩
  · -- `deleteVertex G u ∈ 𝒞₁`:
    let A (i : Fin 5) : Finset (Fin (j + 1)) := (blobSet part i).map u.succAboveEmb
    have hsub : IsSubPentagon G u A := subPentagon_of_deleteVertex u hp
    have hA_card : ∀ i : Fin 5, (A i).card = (blobSet part i).card := fun _ ↦ card_map _
    have hL_eq : (List.ofFn fun i : Fin 5 ↦ (A i).card) =
        (List.ofFn fun i : Fin 5 ↦ (blobSet part i).card) := by
      congr; funext i; exact hA_card i
    have hB1_A : sortNatList (List.ofFn fun i : Fin 5 ↦ (A i).card) ∈ B1Raw := hL_eq ▸ hB1
    have h25 : ∀ i : Fin 5, 2 ≤ (A i).card ∧ (A i).card ≤ 5 := by
      intro i
      exact b1Raw_bounds _ hB1_A ((A i).card)
        ((perm_sortNatList _).subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
    let d (i : Fin 5) : Fin 4 := ⟨(A i).card - 2, by have := h25 i; omega⟩
    have hd_eq : ∀ i : Fin 5, (d i).val + 2 = (A i).card := fun i ↦ by
      dsimp only [d]; have := (h25 i).1; omega
    have hsum_A : (∑ i : Fin 5, (A i).card) = j := by
      simp_rw [hA_card]; rw [sum_card_blobSet part, Fintype.card_fin]
    have hfn : vec5 ((d 0).val + 2) ((d 1).val + 2) ((d 2).val + 2) ((d 3).val + 2) ((d 4).val + 2) =
        fun i : Fin 5 ↦ (A i).card := by
      funext k; fin_cases k <;> simp [vec5, hd_eq]
    have hbmp_eq : ∀ (i₀ : Fin 5),
        (fun k : Fin 5 ↦ (blobSet (extendPart A i₀) k).card) =
          bumpVec (fun k : Fin 5 ↦ (A k).card) i₀ := by
      intro i₀; funext k; rw [card_blobSet_extendPart hsub.1 i₀ k]
      simp only [bumpVec]
    have hcert := fin4_table1_b1_cert (d 0) (d 1) (d 2) (d 3) (d 4) (by simpa only [hfn] using hB1_A)
    simp only [hfn, hsum_A] at hcert
    rcases hcert with ⟨t, ht_set, hbal, hpent_ok, h1f_ok, hpack_gt⟩ |
      ⟨hsizes, hpent_ok, h1f_ok, hpack_gt⟩ |
      ⟨i₃, i₅, h35_ne, hi₃, hi₅, h4, hpent_ok, h1f_ok, hpack_gt⟩
    · have ht35 : 3 ≤ t ∧ t ≤ 5 := by
        simp only [mem_insert, mem_singleton] at ht_set; omega
      rcases lem_pentagon_balanced hsub ht35.1 ht35.2 hbal with
        ⟨i₀, hpi₀⟩ | ⟨i₀, hi₀_t, h1fi₀⟩ | hlow
      · exact familyC_of_validPentNext hfpack hpi₀
          (by rw [hbmp_eq i₀]) (hpent_ok i₀)
      · exact familyC_of_validOneFlipNext hfpack h1fi₀
          (by rw [hbmp_eq i₀]) (h1f_ok i₀ hi₀_t)
      · exfalso
        have hcast : ((((j + 1) * j : ℕ) : ℝ)) <
            ((4 * (3 * (∑ i : Fin 5, ((A i).card).choose 2) + 3 * (t + 2)) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hpack_gt
        push_cast at hcast hfpack' hlow; linarith
    · rcases lem_pentagon_two_to_five hsub hsizes with
        ⟨i₀, hi₀_3, hpi₀⟩ | ⟨i₀, hi₀_2, h1fi₀⟩ | hlow
      · exact familyC_of_validPentNext hfpack hpi₀
          (by rw [hbmp_eq i₀]) (hpent_ok i₀ hi₀_3)
      · exact familyC_of_validOneFlipNext hfpack h1fi₀
          (by rw [hbmp_eq i₀]) (h1f_ok i₀ hi₀_2)
      · exfalso
        have hcast : ((((j + 1) * j : ℕ) : ℝ)) <
            ((4 * (3 * (∑ i : Fin 5, ((A i).card).choose 2) + 12) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hpack_gt
        push_cast at hcast hfpack' hlow; linarith
    · rcases lem_pentagon_three_four_four_four_five hsub h35_ne hi₃ hi₅ h4 with
        ⟨i₀, hi₀_4, hpi₀⟩ | ⟨i₀, hi₀_3, h1fi₀⟩ | hlow
      · exact familyC_of_validPentNext hfpack hpi₀
          (by rw [hbmp_eq i₀]) (hpent_ok i₀ hi₀_4)
      · exact familyC_of_validOneFlipNext hfpack h1fi₀
          (by rw [hbmp_eq i₀]) (h1f_ok i₀ hi₀_3)
      · exfalso
        have hcast : ((((j + 1) * j : ℕ) : ℝ)) <
            ((4 * (3 * (∑ i : Fin 5, ((A i).card).choose 2) + 15) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hpack_gt
        push_cast at hcast hfpack' hlow; linarith
  · -- `deleteVertex G u ∈ 𝒞₂` (strict 1-flip!):
    rcases isOneFlipPentagonBlowup_dichotomy h1f with hp |
      ⟨H₁, p₁, x₀, y₀, hH₁_cases, _, hbm_eq, _, hnorm⟩
    · exact False.elim (hnot_p hp)
    · -- Let `G_tgt := G` if `H₁ = deleteVertex G u`, or `Gᶜ` if `H₁ = (deleteVertex G u)ᶜ = deleteVertex Gᶜ u`!
      have hex_G1 : ∃ G₁ : SimpleGraph (Fin (j + 1)),
          (G₁ = G ∨ G₁ = Gᶜ) ∧ fpack G₁ = fpack G ∧ H₁ = deleteVertex G₁ u := by
        rcases hH₁_cases with rfl | rfl
        · exact ⟨G, Or.inl rfl, rfl, rfl⟩
        · exact ⟨Gᶜ, Or.inr rfl, fpack_compl G, (deleteVertex_compl G u).symm⟩
      obtain ⟨G₁, hG₁_or, hfpack_G1, hH1_del⟩ := hex_G1
      rw [hH1_del] at hnorm
      let A (i : Fin 5) : Finset (Fin (j + 1)) := (blobSet p₁ i).map u.succAboveEmb
      have hsub1 : IsSubStrictOneFlip G₁ u A (u.succAbove x₀) (u.succAbove y₀) :=
        subStrictOneFlip_of_deleteVertex u hnorm
      have hA_card : ∀ i : Fin 5, (A i).card = (blobSet p₁ i).card := fun _ ↦ card_map _
      have hperm_p1 : (List.ofFn fun i : Fin 5 ↦ (A i).card).Perm
          (List.ofFn fun i : Fin 5 ↦ (blobSet part i).card) := by
        have hfn : (List.ofFn fun i : Fin 5 ↦ (A i).card) =
            (List.ofFn fun i : Fin 5 ↦ (blobSet p₁ i).card) := by
          congr; funext i; exact hA_card i
        rw [hfn]; exact Multiset.coe_eq_coe.mp hbm_eq
      have hB2_A : sortNatList (List.ofFn fun i : Fin 5 ↦ (A i).card) ∈ B2Raw :=
        (sortNatList_perm_eq hperm_p1).symm ▸ hB2
      have h25 : ∀ i : Fin 5, 2 ≤ (A i).card ∧ (A i).card ≤ 5 := fun i ↦
        b2Raw_bounds _ hB2_A ((A i).card)
          ((perm_sortNatList _).subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
      let d (i : Fin 5) : Fin 4 := ⟨(A i).card - 2, by have := h25 i; omega⟩
      have hd_eq : ∀ i : Fin 5, (d i).val + 2 = (A i).card := fun i ↦ by
        dsimp only [d]; have := (h25 i).1; omega
      have hsum_A : (∑ i : Fin 5, (A i).card) = j := by
        simp_rw [hA_card]; rw [sum_card_blobSet p₁, Fintype.card_fin]
      have hfn : vec5 ((d 0).val + 2) ((d 1).val + 2) ((d 2).val + 2) ((d 3).val + 2) ((d 4).val + 2) =
          fun i : Fin 5 ↦ (A i).card := by
        funext k; fin_cases k <;> simp [vec5, hd_eq]
      have hcert := fin4_table1_b2_cert (d 0) (d 1) (d 2) (d 3) (d 4) (by simpa only [hfn] using hB2_A)
      simp only [hfn, hsum_A] at hcert
      obtain ⟨t, ht_set, hbal, h1f_ok, hpack_gt⟩ := hcert
      have ht34 : t = 3 ∨ t = 4 := by
        simp only [mem_insert, mem_singleton] at ht_set; exact ht_set
      rcases lem_pentagon_balanced_mistake hsub1 ht34 hbal with
        ⟨p', i₀, hi₀_t, hbm', h1fp'⟩ | hlow
      · -- Convert `(G₁, p')` back to `(G, p_G)` if `G₁ = Gᶜ`:
        have hex_pG : ∃ p_G : Fin (j + 1) → Fin 5,
            IsOneFlipPentagonBlowup G p_G ∧ blobMultiset p_G = blobMultiset (extendPart A i₀) := by
          rcases hG₁_or with rfl | rfl
          · exact ⟨p', h1fp', hbm'⟩
          · refine ⟨fun v ↦ 2 * p' v, ?_,
              (blobMultiset_perm p' doubleEquivFin5).trans hbm'⟩
            have hcc := h1fp'.compl_double
            rwa [compl_compl] at hcc
        obtain ⟨p_G, h1f_G, hbm_G⟩ := hex_pG
        have hperm_G : (List.ofFn fun i : Fin 5 ↦ (blobSet p_G i).card).Perm
            (List.ofFn (bumpVec (fun i : Fin 5 ↦ (A i).card) i₀)) := by
          have h1 : (List.ofFn fun i : Fin 5 ↦ (blobSet p_G i).card).Perm
              (List.ofFn fun i : Fin 5 ↦ (blobSet (extendPart A i₀) i).card) :=
            Multiset.coe_eq_coe.mp hbm_G
          have hfn : (fun i : Fin 5 ↦ (blobSet (extendPart A i₀) i).card) =
              bumpVec (fun i : Fin 5 ↦ (A i).card) i₀ := by
            funext k; exact card_blobSet_extendPart hsub1.1 i₀ k
          rwa [hfn] at h1
        exact familyC_of_validOneFlipNext hfpack h1f_G hperm_G (h1f_ok i₀ hi₀_t)
      · exfalso
        rw [hfpack_G1] at hlow
        have hcast : ((((j + 1) * j : ℕ) : ℝ)) <
            ((4 * (3 * (∑ i : Fin 5, ((A i).card).choose 2) + 3 * (t + 2)) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hpack_gt
        push_cast at hcast hfpack' hlow; linarith

private lemma isInFamilyC_of_pentagonFamily17 {G : SimpleGraph (Fin 17)}
    (h17 : IsInPentagonFamily17 G) : IsInFamilyC G := by
  rcases h17 with ⟨part, hp, hmem⟩ | ⟨part, h1f, hbm⟩
  · left; refine ⟨part, hp, ?_⟩
    unfold blobSet
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2 | h3
    · rw [sortNatList_perm_eq (Multiset.coe_eq_coe.mp h1)]; decide
    · rw [sortNatList_perm_eq (Multiset.coe_eq_coe.mp h2)]; decide
    · rw [sortNatList_perm_eq (Multiset.coe_eq_coe.mp h3)]; decide
  · have hsort : sortNatList (List.ofFn fun i : Fin 5 ↦ (blobSet part i).card) = [3, 3, 3, 4, 4] := by
      unfold blobSet
      rw [sortNatList_perm_eq (Multiset.coe_eq_coe.mp hbm)]; rfl
    by_cases hp : IsPentagonBlowup G part
    · exact Or.inl ⟨part, hp, by rw [hsort]; decide⟩
    · exact Or.inr ⟨part, h1f, hp, by rw [hsort]; decide⟩

/-- **Theorem 5.1 of Gruslys–Letzter (`thm:pentagon`, `arXiv:2008.05311` L927–L929, `0` `sorry`s)**:
No graph in Table 1's family $\mathcal{C}$ on $j$ vertices ($17 \le j \le 25$) can lie in a nested
vertex-deletion chain up to $G_{26}$ satisfying $\operatorname{pack}(G_m) \le m(m - 1) / 4$. -/
theorem thm_pentagon (seq : (j : ℕ) → SimpleGraph (Fin j))
    (hstep : ∀ j : ℕ, 17 ≤ j → j < 26 → ∃ u : Fin (j + 1), seq j = deleteVertex (seq (j + 1)) u)
    (hpack : ∀ j : ℕ, 17 ≤ j → j ≤ 26 → fpack (seq j) ≤ (j : ℝ) * ((j : ℝ) - 1) / 4) :
    ∀ j : ℕ, 17 ≤ j → j ≤ 26 → ¬ IsInFamilyC (seq j) := by
  intro j₀ hj17 hj26 hC0
  have hprop : ∀ m : ℕ, j₀ ≤ m → m ≤ 26 → IsInFamilyC (seq m) := by
    intro m hjm
    induction m, hjm using Nat.le_induction with
    | base => intro _; exact hC0
    | succ k hjk ih =>
      intro hk26
      obtain ⟨u, hu⟩ := hstep k (le_trans hj17 hjk) (by omega)
      have hCk : IsInFamilyC (deleteVertex (seq (k + 1)) u) := hu ▸ ih (by omega)
      exact familyC_step u hCk (hpack (k + 1) (by omega) hk26)
  have hC26 : IsInFamilyC (seq 26) := hprop 26 hj26 le_rfl
  -- Every graph in `IsInFamilyC (Fin m)` has `m = ∑ (blobSet part i).card ≤ 5 * 5 = 25 < 26`!
  rcases hC26 with ⟨part, _, hB1⟩ | ⟨part, _, _, hB2⟩
  · have hle5 : ∀ i : Fin 5, (blobSet part i).card ≤ 5 := fun i ↦
      (b1Raw_bounds _ hB1 _ ((perm_sortNatList _).subset (List.mem_ofFn.mpr ⟨i, rfl⟩))).2
    have hsum := sum_card_blobSet part
    rw [Fintype.card_fin] at hsum
    have h25 : (∑ i : Fin 5, (blobSet part i).card) ≤ ∑ _i : Fin 5, 5 :=
      Finset.sum_le_sum fun i _ ↦ hle5 i
    simp at h25; omega
  · have hle5 : ∀ i : Fin 5, (blobSet part i).card ≤ 5 := fun i ↦
      (b2Raw_bounds _ hB2 _ ((perm_sortNatList _).subset (List.mem_ofFn.mpr ⟨i, rfl⟩))).2
    have hsum := sum_card_blobSet part
    rw [Fintype.card_fin] at hsum
    have h25 : (∑ i : Fin 5, (blobSet part i).card) ≤ ∑ _i : Fin 5, 5 :=
      Finset.sum_le_sum fun i _ ↦ hle5 i
    simp at h25; omega

/-- **Lemma 2.11 of Gruslys–Letzter (`lem:pentagon`, `arXiv:2008.05311` Section 5, `0` `sorry`s)**:
No nested vertex-deletion chain $G_{17} \subseteq \dots \subseteq G_{26}$ satisfying
$\operatorname{pack}(G_j) \le j(j - 1) / 4$ for all $17 \le j \le 26$ can have
$G_{17} \in \mathcal{C}_{17}$. -/
theorem lem_pentagon :
    ∀ (seq : (j : ℕ) → SimpleGraph (Fin j)),
      (∀ j : ℕ, 17 ≤ j → j < 26 → ∃ u : Fin (j + 1), seq j = deleteVertex (seq (j + 1)) u) →
      (∀ j : ℕ, 17 ≤ j → j ≤ 26 → fpack (seq j) ≤ (j : ℝ) * ((j : ℝ) - 1) / 4) →
      ¬ IsInPentagonFamily17 (seq 17) :=
  fun seq hstep hpack h17 ↦
    thm_pentagon seq hstep hpack 17 le_rfl (by decide) (isInFamilyC_of_pentagonFamily17 h17)

end PentagonChainObstruction

end Erdos76
