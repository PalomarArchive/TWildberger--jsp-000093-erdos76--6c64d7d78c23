module

public import Erdos76.Definitions
public import Erdos76.FractionalDuality
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset

/-! # Pillar A.3 (`HR3_TripartiteNibble.lean`): Discrete Bernoulli Engine & Linear-Hypergraph Concentration
Pure `Finset` Bernoulli product expectation, linear 3-uniform triangle-edge hypergraph identities,
and wasteful Rödl nibble second-moment degree concentration (`nibble_z_concentration`). -/
@[expose] public noncomputable section
open Finset SimpleGraph
open scoped NNReal BigOperators Classical
namespace Erdos76
section BernoulliEngine
variable {ι : Type*} [Fintype ι]

def bernoulliWeight (p : ι → ℝ) (ω : ι → Bool) : ℝ := ∏ i : ι, (if ω i then p i else 1 - p i)
def bernoulliExpect (p : ι → ℝ) (X : (ι → Bool) → ℝ) : ℝ := ∑ ω : ι → Bool, bernoulliWeight p ω * X ω
lemma bernoulliWeight_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : ι → Bool) :
    0 ≤ bernoulliWeight p ω := Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith [hp i]
lemma bernoulliExpect_prod (p : ι → ℝ) (g : ι → Bool → ℝ) :
    bernoulliExpect p (fun ω ↦ ∏ i : ι, g i (ω i)) = ∏ i : ι, (p i * g i true + (1 - p i) * g i false) := by
  classical
  unfold bernoulliExpect bernoulliWeight; simp_rw [← Finset.prod_mul_distrib]
  have hpi : Fintype.piFinset (fun _ : ι ↦ (Finset.univ : Finset Bool)) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun _ ↦ Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _
  have hps := (Finset.prod_univ_sum (t := fun _ : ι ↦ (Finset.univ : Finset Bool))
    (f := fun (i : ι) (b : Bool) ↦ (if b then p i else 1 - p i) * g i b)).symm
  rw [← hpi]; exact hps.trans (Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.sum_bool]; simp)
lemma sum_bernoulliWeight_eq_one (p : ι → ℝ) : ∑ ω : ι → Bool, bernoulliWeight p ω = 1 := by
  have h := bernoulliExpect_prod p (fun _ _ ↦ (1 : ℝ)); unfold bernoulliExpect at h; simpa using h
lemma bernoulliExpect_const (p : ι → ℝ) (c : ℝ) : bernoulliExpect p (fun _ ↦ c) = c := by
  unfold bernoulliExpect; rw [← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul]
lemma bernoulliExpect_add (p : ι → ℝ) (X Y : (ι → Bool) → ℝ) :
    bernoulliExpect p (fun ω ↦ X ω + Y ω) = bernoulliExpect p X + bernoulliExpect p Y := by
  unfold bernoulliExpect; simp_rw [mul_add]; rw [Finset.sum_add_distrib]
lemma bernoulliExpect_sub (p : ι → ℝ) (X Y : (ι → Bool) → ℝ) :
    bernoulliExpect p (fun ω ↦ X ω - Y ω) = bernoulliExpect p X - bernoulliExpect p Y := by
  unfold bernoulliExpect; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
lemma bernoulliExpect_mul_const (p : ι → ℝ) (c : ℝ) (X : (ι → Bool) → ℝ) :
    bernoulliExpect p (fun ω ↦ c * X ω) = c * bernoulliExpect p X := by
  unfold bernoulliExpect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma bernoulliExpect_sum {α : Type*} (p : ι → ℝ) (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    bernoulliExpect p (fun ω ↦ ∑ a ∈ s, f a ω) = ∑ a ∈ s, bernoulliExpect p (f a) := by
  unfold bernoulliExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
lemma bernoulliExpect_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {X Y : (ι → Bool) → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) : bernoulliExpect p X ≤ bernoulliExpect p Y :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hXY ω) (bernoulliWeight_nonneg hp ω)

lemma exists_ge_bernoulliExpect {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (X : (ι → Bool) → ℝ) : ∃ ω : ι → Bool, bernoulliExpect p X ≤ X ω := by
  by_contra! hlt
  have hne : ∑ ω : ι → Bool, bernoulliWeight p ω ≠ 0 := by rw [sum_bernoulliWeight_eq_one]; norm_num
  obtain ⟨ω₀, hω₀_mem, hω₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hω₀_pos : 0 < bernoulliWeight p ω₀ := lt_of_le_of_ne (bernoulliWeight_nonneg hp ω₀) (Ne.symm hω₀_ne)
  have hstrict : bernoulliExpect p X < bernoulliExpect p (fun _ ↦ bernoulliExpect p X) :=
    Finset.sum_lt_sum (fun ω _ ↦ mul_le_mul_of_nonneg_left (hlt ω).le (bernoulliWeight_nonneg hp ω))
      ⟨ω₀, hω₀_mem, mul_lt_mul_of_pos_left (hlt ω₀) hω₀_pos⟩
  rw [bernoulliExpect_const] at hstrict; exact lt_irrefl _ hstrict
def indEvent {κ : Type*} (A B : Finset κ) (ω : κ → Bool) : ℝ :=
  if (∀ i ∈ A, ω i = true) ∧ (∀ j ∈ B, ω j = false) then 1 else 0
lemma indEvent_mul_self {κ : Type*} (A B : Finset κ) (ω : κ → Bool) :
    indEvent A B ω * indEvent A B ω = indEvent A B ω := by unfold indEvent; split_ifs <;> ring
lemma indEvent_mul {κ : Type*} [DecidableEq κ] (A₁ B₁ A₂ B₂ : Finset κ) (ω : κ → Bool) :
    indEvent A₁ B₁ ω * indEvent A₂ B₂ ω = indEvent (A₁ ∪ A₂) (B₁ ∪ B₂) ω := by
  unfold indEvent; split_ifs with h1 h2 h3 <;> simp_all [or_imp, forall_and]
lemma bernoulliExpect_indEvent [DecidableEq ι] (p : ι → ℝ) {A B : Finset ι} (hdisj : Disjoint A B) :
    bernoulliExpect p (indEvent A B) = (∏ i ∈ A, p i) * (∏ j ∈ B, (1 - p j)) := by
  let g : ι → Bool → ℝ := fun i b ↦ if i ∈ A then (if b then 1 else 0) else if i ∈ B then (if b then 0 else 1) else 1
  have hEq : ∀ ω : ι → Bool, indEvent A B ω = ∏ i : ι, g i (ω i) := fun ω ↦ by
    unfold indEvent; split_ifs with h
    · symm; refine Finset.prod_eq_one fun i _ ↦ ?_; dsimp only [g]
      by_cases hiA : i ∈ A; · simp [hiA, h.1 i hiA]
      · by_cases hiB : i ∈ B <;> simp [hiA, hiB, h.2 i]
    · symm; rw [not_and_or] at h; rcases h with hA | hB
      · rw [not_forall] at hA; obtain ⟨i₀, hi₀⟩ := hA
        rw [not_imp] at hi₀; obtain ⟨hi₀, hne⟩ := hi₀
        exact Finset.prod_eq_zero (mem_univ i₀) (by simp [g, hi₀, Bool.eq_false_iff.mpr hne])
      · rw [not_forall] at hB; obtain ⟨j₀, hj₀⟩ := hB
        rw [not_imp] at hj₀; obtain ⟨hj₀, hne⟩ := hj₀
        have hj₀A : j₀ ∉ A := Finset.disjoint_right.mp hdisj hj₀
        have htrue : ω j₀ = true := by cases hω : ω j₀ <;> simp_all
        exact Finset.prod_eq_zero (mem_univ j₀) (by simp [g, hj₀A, hj₀, htrue])
  rw [funext hEq, bernoulliExpect_prod]
  have hpt : ∀ i : ι, p i * g i true + (1 - p i) * g i false =
      if i ∈ A then p i else if i ∈ B then 1 - p i else 1 := fun i ↦ by
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [g, hiA, hiB]
  simp_rw [hpt]
  rw [← Finset.prod_sdiff (subset_univ (A ∪ B)), Finset.prod_eq_one (fun i hi ↦ by
    obtain ⟨_, hnot⟩ := mem_sdiff.mp hi; rw [mem_union, not_or] at hnot; simp [hnot.1, hnot.2]),
    one_mul, Finset.prod_union hdisj]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [hi])
    (Finset.prod_congr rfl fun j hj ↦ by simp [Finset.disjoint_right.mp hdisj hj, hj])

lemma bernoulliExpect_chebyshev_upper {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (Z : (ι → Bool) → ℝ) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * bernoulliExpect p (fun ω ↦ if bernoulliExpect p Z + t < Z ω then 1 else 0) ≤
      bernoulliExpect p (fun ω ↦ (Z ω - bernoulliExpect p Z) ^ 2) := by
  rw [← bernoulliExpect_mul_const]; refine bernoulliExpect_mono hp fun ω ↦ ?_
  split_ifs with h; · rw [mul_one]; nlinarith
  · rw [mul_zero]; exact sq_nonneg _
lemma one_sub_sum_le_prod_one_sub {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ 1) : 1 - (∑ a ∈ s, f a) ≤ ∏ a ∈ s, (1 - f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]; have hfa := hf a (mem_insert_self a s)
    have hfs_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx ↦ (hf x (mem_insert_of_mem hx)).1
    have hmul := mul_le_mul_of_nonneg_left (ih fun x hx ↦ hf x (mem_insert_of_mem hx)) (sub_nonneg.mpr hfa.2)
    linarith [hmul, mul_nonneg hfa.1 hfs_nn]
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f),
      Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ ↦ hf b]
lemma disjoint_image_inl_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) : Disjoint (s.image Sum.inl) (t.image Sum.inr) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx₁; obtain ⟨_, _, h⟩ := mem_image.mp hx₂; cases h
lemma disjoint_inl_image_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (t : Finset β) : Disjoint ({Sum.inl a} : Finset (α ⊕ β)) (t.image Sum.inr) := by
  rw [Finset.disjoint_singleton_left, mem_image]; rintro ⟨_, _, h⟩; cases h
end BernoulliEngine

section LinearTriangleHypergraph
variable {V : Type*} [DecidableEq V]

lemma eq_of_two_mem_triangleEdges {T₁ T₂ : Finset V} (hT₁ : T₁.card = 3) (hT₂ : T₂.card = 3)
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (h11 : e₁ ∈ triangleEdges T₁) (h21 : e₂ ∈ triangleEdges T₁)
    (h12 : e₁ ∈ triangleEdges T₂) (h22 : e₂ ∈ triangleEdges T₂) : T₁ = T₂ := by
  induction e₁ using Sym2.ind with
  | _ a b => induction e₂ using Sym2.ind with
    | _ c d =>
      obtain ⟨hab, ha₁, hb₁⟩ := mem_triangleEdges_iff.mp h11; obtain ⟨_, ha₂, hb₂⟩ := mem_triangleEdges_iff.mp h12
      obtain ⟨hcd, hc₁, hd₁⟩ := mem_triangleEdges_iff.mp h21; obtain ⟨_, hc₂, hd₂⟩ := mem_triangleEdges_iff.mp h22
      have hsub3 : ∀ {x : V}, x ∉ ({a, b} : Finset V) → x ∈ T₁ → x ∈ T₂ → T₁ = T₂ := fun {x} hx hx₁ hx₂ ↦ by
        have hc3 : ({x, a, b} : Finset V).card = 3 := by rw [card_insert_of_notMem hx, card_pair hab]
        have hs1 : ({x, a, b} : Finset V) ⊆ T₁ := fun y hy ↦ by
          simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> assumption
        have hs2 : ({x, a, b} : Finset V) ⊆ T₂ := fun y hy ↦ by
          simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hs1 (by omega)).symm.trans
          (Finset.eq_of_subset_of_card_le hs2 (by omega))
      have hnb : ¬ (c ∈ ({a, b} : Finset V) ∧ d ∈ ({a, b} : Finset V)) := by
        rintro ⟨hc, hd⟩; simp only [mem_insert, mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        exacts [hcd rfl, hne rfl, hne Sym2.eq_swap, hcd rfl]
      rcases not_and_or.mp hnb with hc_not | hd_not; exacts [hsub3 hc_not hc₁ hc₂, hsub3 hd_not hd₁ hd₂]

def incTriangles (T_surv : Finset (Finset V)) (e : Sym2 V) : Finset (Finset V) :=
  T_surv.filter (fun T ↦ e ∈ triangleEdges T)
def conflictTriangles (T_surv : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  (T_surv.erase T).filter (fun T' ↦ ¬ Disjoint (triangleEdges T) (triangleEdges T'))
def otherEdges (e : Sym2 V) (T : Finset V) : Finset (Sym2 V) := (triangleEdges T).erase e
lemma card_otherEdges {T_surv : Finset (Finset V)} (hcard : ∀ T' ∈ T_surv, T'.card = 3)
    {e : Sym2 V} {T : Finset V} (hT : T ∈ incTriangles T_surv e) : (otherEdges e T).card = 2 := by
  unfold otherEdges
  rw [card_erase_of_mem (mem_filter.mp hT).2, triangleEdges_card_of_card_three (hcard T (mem_filter.mp hT).1)]
lemma inter_incTriangles_eq_singleton {T_surv : Finset (Finset V)}
    (hcard : ∀ T' ∈ T_surv, T'.card = 3) {T : Finset V} (hT : T ∈ T_surv)
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ triangleEdges T) (he₂ : e₂ ∈ triangleEdges T) :
    incTriangles T_surv e₁ ∩ incTriangles T_surv e₂ = {T} := by
  ext T'; simp only [incTriangles, mem_inter, mem_filter, mem_singleton]
  refine ⟨fun ⟨⟨hT'1, he1'⟩, ⟨_, he2'⟩⟩ ↦
    eq_of_two_mem_triangleEdges (hcard T' hT'1) (hcard T hT) hne he1' he2' he₁ he₂, ?_⟩
  rintro rfl; exact ⟨⟨hT, he₁⟩, ⟨hT, he₂⟩⟩
lemma prod_otherEdges_incTriangles {T_surv : Finset (Finset V)} (hcard : ∀ T' ∈ T_surv, T'.card = 3)
    {e : Sym2 V} {T : Finset V} (hT : T ∈ incTriangles T_surv e) (g : Finset V → ℝ) :
    (∏ T' ∈ (otherEdges e T).biUnion (incTriangles T_surv), g T') * g T =
      ∏ a ∈ otherEdges e T, ∏ T' ∈ incTriangles T_surv a, g T' := by
  obtain ⟨a, b, hab, hab_eq⟩ := card_eq_two.mp (card_otherEdges hcard hT)
  have haT : a ∈ triangleEdges T := mem_of_mem_erase (hab_eq ▸ mem_insert_self a {b})
  have hbT : b ∈ triangleEdges T := mem_of_mem_erase (hab_eq ▸ mem_insert_of_mem (mem_singleton_self b))
  rw [hab_eq, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.prod_pair hab]
  have hpu := Finset.prod_union_inter (s₁ := incTriangles T_surv a) (s₂ := incTriangles T_surv b) (f := g)
  rwa [inter_incTriangles_eq_singleton hcard (mem_filter.mp hT).1 hab haT hbT, Finset.prod_singleton] at hpu
lemma prod_triangleEdges_incTriangles {T_surv : Finset (Finset V)} (hcard : ∀ T' ∈ T_surv, T'.card = 3)
    {T : Finset V} (hT : T ∈ T_surv) (g : Finset V → ℝ) :
    (∏ T' ∈ (triangleEdges T).biUnion (incTriangles T_surv), g T') * (g T) ^ 2 =
      ∏ a ∈ triangleEdges T, ∏ T' ∈ incTriangles T_surv a, g T' := by
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := card_eq_three.mp (triangleEdges_card_of_card_three (hcard T hT))
  have haT : a ∈ triangleEdges T := heq ▸ by simp
  have hbT : b ∈ triangleEdges T := heq ▸ by simp
  have hcT : c ∈ triangleEdges T := heq ▸ by simp
  rw [heq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
    Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  have hint : (incTriangles T_surv b ∪ incTriangles T_surv c) ∩ incTriangles T_surv a = {T} := by
    rw [Finset.union_inter_distrib_right, Finset.inter_comm _ (incTriangles T_surv a),
      inter_incTriangles_eq_singleton hcard hT hab haT hbT, Finset.inter_comm _ (incTriangles T_surv a),
      inter_incTriangles_eq_singleton hcard hT hac haT hcT, Finset.union_idempotent]
  have hpu1 := Finset.prod_union_inter (s₁ := incTriangles T_surv a)
    (s₂ := incTriangles T_surv b ∪ incTriangles T_surv c) (f := g)
  rw [Finset.inter_comm, hint, Finset.prod_singleton] at hpu1
  have hpu2 := Finset.prod_union_inter (s₁ := incTriangles T_surv b) (s₂ := incTriangles T_surv c) (f := g)
  rw [inter_incTriangles_eq_singleton hcard hT hbc hbT hcT, Finset.prod_singleton] at hpu2
  calc
    (∏ T' ∈ incTriangles T_surv a ∪ (incTriangles T_surv b ∪ incTriangles T_surv c), g T') * (g T) ^ 2
      = ((∏ T' ∈ incTriangles T_surv a ∪ (incTriangles T_surv b ∪ incTriangles T_surv c), g T') * g T) * g T := by
        ring
    _ = (∏ T' ∈ incTriangles T_surv a, g T') *
        ((∏ T' ∈ incTriangles T_surv b ∪ incTriangles T_surv c, g T') * g T) := by
        rw [hpu1]; ring
    _ = (∏ T' ∈ incTriangles T_surv a, g T') *
        ((∏ T' ∈ incTriangles T_surv b, g T') * ∏ T' ∈ incTriangles T_surv c, g T') := by
        rw [hpu2]
lemma disjoint_otherEdges {T_surv : Finset (Finset V)} (hcard : ∀ T' ∈ T_surv, T'.card = 3)
    {e : Sym2 V} {T₁ T₂ : Finset V} (h₁ : T₁ ∈ incTriangles T_surv e)
    (h₂ : T₂ ∈ incTriangles T_surv e) (hne : T₁ ≠ T₂) : Disjoint (otherEdges e T₁) (otherEdges e T₂) :=
  Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦ hne (eq_of_two_mem_triangleEdges
    (hcard T₁ (mem_filter.mp h₁).1) (hcard T₂ (mem_filter.mp h₂).1) (mem_erase.mp ha₁).1.symm
    (mem_filter.mp h₁).2 (mem_erase.mp ha₁).2 (mem_filter.mp h₂).2 (mem_erase.mp ha₂).2)

lemma card_inter_otherEdges_cones_le_four {T_surv : Finset (Finset V)}
    (hcard : ∀ T' ∈ T_surv, T'.card = 3) {e : Sym2 V} {T₁ T₂ : Finset V}
    (h₁ : T₁ ∈ incTriangles T_surv e) (h₂ : T₂ ∈ incTriangles T_surv e) (hne : T₁ ≠ T₂) :
    (((otherEdges e T₁).biUnion (incTriangles T_surv)) ∩
      ((otherEdges e T₂).biUnion (incTriangles T_surv))).card ≤ 4 := by
  let Inter := ((otherEdges e T₁).biUnion (incTriangles T_surv)) ∩ ((otherEdges e T₂).biUnion (incTriangles T_surv))
  have hex : ∀ T' ∈ Inter, ∃ p ∈ otherEdges e T₁ ×ˢ otherEdges e T₂,
      p.1 ∈ triangleEdges T' ∧ p.2 ∈ triangleEdges T' := fun T' hT' ↦ by
    obtain ⟨a₁, ha₁, hTa₁⟩ := mem_biUnion.mp (mem_inter.mp hT').1
    obtain ⟨a₂, ha₂, hTa₂⟩ := mem_biUnion.mp (mem_inter.mp hT').2
    exact ⟨(a₁, a₂), mem_product.mpr ⟨ha₁, ha₂⟩, (mem_filter.mp hTa₁).2, (mem_filter.mp hTa₂).2⟩
  let φ : Finset V → Sym2 V × Sym2 V := fun T' ↦ if h : T' ∈ Inter then (hex T' h).choose else (e, e)
  have hdisj := disjoint_otherEdges hcard h₁ h₂ hne
  have hle : Inter.card ≤ (otherEdges e T₁ ×ˢ otherEdges e T₂).card := by
    refine Finset.card_le_card_of_injOn φ
      (fun T' hT' ↦ by
        simp only [mem_coe] at hT' ⊢
        simp only [φ, hT', ↓reduceDIte]
        exact (hex T' hT').choose_spec.1)
      fun T' hT' T'' hT'' hφ ↦ ?_
    simp only [mem_coe] at hT' hT''
    obtain ⟨_, _, hTa'⟩ := mem_biUnion.mp (mem_inter.mp hT').1
    obtain ⟨_, _, hTa''⟩ := mem_biUnion.mp (mem_inter.mp hT'').1
    simp only [φ, hT', hT'', ↓reduceDIte] at hφ
    have hs1 := (hex T' hT').choose_spec; have hs2 := (hex T'' hT'').choose_spec; rw [← hφ] at hs2
    obtain ⟨hp1, hp2⟩ := mem_product.mp hs1.1
    refine eq_of_two_mem_triangleEdges (hcard T' (mem_filter.mp hTa').1) (hcard T'' (mem_filter.mp hTa'').1) ?_
      hs1.2.1 hs1.2.2 hs2.2.1 hs2.2.2
    intro hEq_e; rw [hEq_e] at hp1
    exact Finset.disjoint_right.mp hdisj hp2 hp1
  rwa [Finset.card_product, card_otherEdges hcard h₁, card_otherEdges hcard h₂] at hle

end LinearTriangleHypergraph

section NibbleConcentration
variable {V : Type*} [DecidableEq V]

def activeTriangles [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (E_surv : Finset (Sym2 V)) : Finset (Finset V) :=
  (H.cliqueFinset 3).filter (fun T ↦ triangleEdges T ⊆ E_surv)
def survivingWeight [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w₀ : Finset V → ℝ≥0) (E_surv : Finset (Sym2 V)) : ℝ := ∑ T ∈ activeTriangles H E_surv, (w₀ T : ℝ)
noncomputable def nibbleTriProb (T_surv : Finset (Finset V)) (w₀ : Finset V → ℝ≥0)
    (η D : ℝ) (T : Finset V) : ℝ := if T ∈ T_surv then (η / D) * (w₀ T : ℝ) else 0
noncomputable def nibbleRawSurv (T_surv : Finset (Finset V)) (w₀ : Finset V → ℝ≥0)
    (η D : ℝ) (e : Sym2 V) : ℝ := ∏ T ∈ incTriangles T_surv e, (1 - nibbleTriProb T_surv w₀ η D T)
noncomputable def nibbleCoinProb (E_surv : Finset (Sym2 V)) (T_surv : Finset (Finset V))
    (w₀ : Finset V → ℝ≥0) (η D : ℝ) : Sym2 V ⊕ Finset V → ℝ
  | Sum.inl e => if e ∈ E_surv then (1 - η) / nibbleRawSurv T_surv w₀ η D e else 0
  | Sum.inr T => nibbleTriProb T_surv w₀ η D T
noncomputable def nibbleNeighborDeg (T_surv : Finset (Finset V)) (w₀ : Finset V → ℝ≥0)
    (e : Sym2 V) (ω : (Sym2 V ⊕ Finset V) → Bool) : ℝ :=
  ∑ T ∈ incTriangles T_surv e, (w₀ T : ℝ) *
    indEvent ((otherEdges e T).image Sum.inl) (((otherEdges e T).biUnion (incTriangles T_surv)).image Sum.inr) ω

lemma nibbleTriProb_bounds {T_surv : Finset (Finset V)} {w₀ : Finset V → ℝ≥0} {μ η D : ℝ}
    (hμ : 0 < μ) (hw₀_max : ∀ T, (w₀ T : ℝ) ≤ μ) (hη0 : 0 < η) (hD : 0 < D) (T : Finset V) :
    0 ≤ nibbleTriProb T_surv w₀ η D T ∧ nibbleTriProb T_surv w₀ η D T ≤ η * μ / D := by
  unfold nibbleTriProb; split_ifs
  · refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw₀_max T) hη0.le) hD.le
  · exact ⟨le_rfl, by positivity⟩
lemma sum_nibbleTriProb_inc_le {E_surv : Finset (Sym2 V)} {T_surv : Finset (Finset V)}
    {w₀ : Finset V → ℝ≥0} {η D : ℝ} (hη0 : 0 < η) (hD : 0 < D)
    (hdeg : ∀ e ∈ E_surv, ∑ T ∈ incTriangles T_surv e, (w₀ T : ℝ) ≤ D) {e : Sym2 V} (he : e ∈ E_surv) :
    ∑ T ∈ incTriangles T_surv e, nibbleTriProb T_surv w₀ η D T ≤ η := by
  rw [show ∑ T ∈ incTriangles T_surv e, nibbleTriProb T_surv w₀ η D T =
    (η / D) * ∑ T ∈ incTriangles T_surv e, (w₀ T : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T hT ↦ by simp [nibbleTriProb, (mem_filter.mp hT).1]]
  exact (mul_le_mul_of_nonneg_left (hdeg e he) (by positivity)).trans_eq (div_mul_cancel₀ η hD.ne')
lemma nibbleRawSurv_bounds {E_surv : Finset (Sym2 V)} {T_surv : Finset (Finset V)}
    {w₀ : Finset V → ℝ≥0} {μ η D : ℝ} (hμ : 0 < μ) (hw₀_max : ∀ T, (w₀ T : ℝ) ≤ μ)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hD : 0 < D) (hsmall : η * μ / D ≤ η ^ 2 / 4)
    (hdeg : ∀ e ∈ E_surv, ∑ T ∈ incTriangles T_surv e, (w₀ T : ℝ) ≤ D) {e : Sym2 V} (he : e ∈ E_surv) :
    1 - η ≤ nibbleRawSurv T_surv w₀ η D e ∧ nibbleRawSurv T_surv w₀ η D e ≤ 1 := by
  have hpt : ∀ T, 0 ≤ nibbleTriProb T_surv w₀ η D T ∧ nibbleTriProb T_surv w₀ η D T ≤ 1 / 256 :=
    fun T ↦ ⟨(nibbleTriProb_bounds hμ hw₀_max hη0 hD T).1,
      (nibbleTriProb_bounds hμ hw₀_max hη0 hD T).2.trans (hsmall.trans (by nlinarith))⟩
  refine ⟨?_, Finset.prod_le_one₀ (fun T _ ↦ by linarith [(hpt T).2]) (fun T _ ↦ by linarith [(hpt T).1])⟩
  have h1 := one_sub_sum_le_prod_one_sub (incTriangles T_surv e) (nibbleTriProb T_surv w₀ η D)
    fun T _ ↦ ⟨(hpt T).1, (hpt T).2.trans (by norm_num)⟩
  unfold nibbleRawSurv; linarith [sum_nibbleTriProb_inc_le hη0 hD hdeg he]
lemma nibbleCoinProb_valid {E_surv : Finset (Sym2 V)} {T_surv : Finset (Finset V)}
    {w₀ : Finset V → ℝ≥0} {μ η D : ℝ} (hμ : 0 < μ) (hw₀_max : ∀ T, (w₀ T : ℝ) ≤ μ)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hD : 0 < D) (hsmall : η * μ / D ≤ η ^ 2 / 4)
    (hdeg : ∀ e ∈ E_surv, ∑ T ∈ incTriangles T_surv e, (w₀ T : ℝ) ≤ D) (x : Sym2 V ⊕ Finset V) :
    0 ≤ nibbleCoinProb E_surv T_surv w₀ η D x ∧ nibbleCoinProb E_surv T_surv w₀ η D x ≤ 1 := by
  rcases x with e | T
  · dsimp only [nibbleCoinProb]; split_ifs with he
    · obtain ⟨hq1, _⟩ := nibbleRawSurv_bounds hμ hw₀_max hη0 hη8 hD hsmall hdeg he
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr hq1⟩
    · norm_num
  · have hb := nibbleTriProb_bounds (T_surv := T_surv) hμ hw₀_max hη0 hD T
    exact ⟨hb.1, hb.2.trans (hsmall.trans (by nlinarith))⟩
lemma prod_inl_mul_rawSurv {E_surv : Finset (Sym2 V)} {T_surv : Finset (Finset V)}
    {w₀ : Finset V → ℝ≥0} {μ η D : ℝ} (hμ : 0 < μ) (hw₀_max : ∀ T, (w₀ T : ℝ) ≤ μ)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hD : 0 < D) (hsmall : η * μ / D ≤ η ^ 2 / 4)
    (hdeg : ∀ e ∈ E_surv, ∑ T ∈ incTriangles T_surv e, (w₀ T : ℝ) ≤ D)
    {S_e : Finset (Sym2 V)} (hS_sub : S_e ⊆ E_surv) :
    (∏ a ∈ S_e, nibbleCoinProb E_surv T_surv w₀ η D (Sum.inl a)) *
      (∏ a ∈ S_e, nibbleRawSurv T_surv w₀ η D a) = (1 - η) ^ S_e.card := by
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun a ha ↦ by
    have haS := hS_sub ha
    have hqpos : 0 < nibbleRawSurv T_surv w₀ η D a := lt_of_lt_of_le (by linarith)
      (nibbleRawSurv_bounds hμ hw₀_max hη0 hη8 hD hsmall hdeg haS).1
    simp only [nibbleCoinProb, haS, ↓reduceIte]; exact div_mul_cancel₀ (1 - η) hqpos.ne', Finset.prod_const]
theorem nibble_z_concentration [Fintype V] {E_surv : Finset (Sym2 V)} {T_surv : Finset (Finset V)}
    (hT_card : ∀ T ∈ T_surv, T.card = 3) (hT_sub : ∀ T ∈ T_surv, triangleEdges T ⊆ E_surv)
    {w₀ : Finset V → ℝ≥0} {μ η D : ℝ} (hμ : 0 < μ) (hw₀_max : ∀ T, (w₀ T : ℝ) ≤ μ)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hD : 0 < D) (hsmall : η * μ / D ≤ η ^ 2 / 4)
    (hdeg : ∀ e ∈ E_surv, ∑ T ∈ incTriangles T_surv e, (w₀ T : ℝ) ≤ D) {e : Sym2 V} (he : e ∈ E_surv) :
    let p := nibbleCoinProb E_surv T_surv w₀ η D
    let Z_e := nibbleNeighborDeg T_surv w₀ e; let t_gap := (1 / 4) * η ^ 2 * D
    bernoulliExpect p Z_e + t_gap ≤ (1 - η) ^ 2 * (1 + η ^ 2) * D ∧
    bernoulliExpect p (fun ω ↦ if bernoulliExpect p Z_e + t_gap < Z_e ω then (1 : ℝ) else 0) ≤
      32 * μ / (η ^ 4 * D) := by
  intro p Z_e t_gap; let η' := η * μ / D
  have hη'_nn : 0 ≤ η' := by positivity
  have hη'_256 : η' ≤ 1 / 256 := hsmall.trans (by nlinarith)
  have hpt := nibbleTriProb_bounds (T_surv := T_surv) hμ hw₀_max hη0 hD
  have hp_val := nibbleCoinProb_valid hμ hw₀_max hη0 hη8 hD hsmall hdeg
  let S := incTriangles T_surv e; let A_z : Finset V → Finset (Sym2 V ⊕ Finset V) := fun T ↦ (otherEdges e T).image Sum.inl
  let B_z : Finset V → Finset (Sym2 V ⊕ Finset V) := fun T ↦ ((otherEdges e T).biUnion (incTriangles T_surv)).image Sum.inr
  let I_of : Finset V → ((Sym2 V ⊕ Finset V) → Bool) → ℝ := fun T ↦ indEvent (A_z T) (B_z T)
  let m_of : Finset V → ℝ := fun T ↦ bernoulliExpect p (I_of T)
  have hm_val : ∀ T ∈ S,
      m_of T = (1 - η) ^ 2 / (1 - nibbleTriProb T_surv w₀ η D T) ∧ 0 ≤ m_of T ∧ m_of T ≤ 1 := by
    intro T hT
    have hm_eq : m_of T = (∏ a ∈ otherEdges e T, p (Sum.inl a)) *
        ∏ T' ∈ (otherEdges e T).biUnion (incTriangles T_surv), (1 - nibbleTriProb T_surv w₀ η D T') := by
      dsimp only [m_of, I_of]; rw [bernoulliExpect_indEvent p (disjoint_image_inl_inr _ _),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]; rfl
    have hpid := prod_otherEdges_incTriangles hT_card hT (fun T' ↦ 1 - nibbleTriProb T_surv w₀ η D T')
    have hα2 := prod_inl_mul_rawSurv hμ hw₀_max hη0 hη8 hD hsmall hdeg
      (show otherEdges e T ⊆ E_surv from (erase_subset e _).trans (hT_sub T (mem_filter.mp hT).1))
    rw [card_otherEdges hT_card hT] at hα2
    have h1mp_pos : 0 < 1 - nibbleTriProb T_surv w₀ η D T := by linarith [(hpt T).2]
    have hm_exact : m_of T = (1 - η) ^ 2 / (1 - nibbleTriProb T_surv w₀ η D T) := by
      rw [eq_div_iff h1mp_pos.ne', hm_eq, mul_assoc, hpid]; exact hα2
    refine ⟨hm_exact, by rw [hm_exact]; positivity, ?_⟩; rw [hm_exact, div_le_one h1mp_pos]
    have : nibbleTriProb T_surv w₀ η D T ≤ η := (hpt T).2.trans (hsmall.trans (by nlinarith))
    nlinarith
  have hEZ_eq : bernoulliExpect p Z_e = ∑ T ∈ S, (w₀ T : ℝ) * m_of T := by
    dsimp only [Z_e]; unfold nibbleNeighborDeg; rw [bernoulliExpect_sum]
    exact Finset.sum_congr rfl fun T _ ↦ bernoulliExpect_mul_const p _ _
  have hmean_gap : bernoulliExpect p Z_e + t_gap ≤ (1 - η) ^ 2 * (1 + η ^ 2) * D := by
    have hEZ : bernoulliExpect p Z_e ≤ (1 - η) ^ 2 * (1 + η ^ 2 / 2) * D := by
      rw [hEZ_eq]
      refine (Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left
        (show m_of T ≤ (1 - η) ^ 2 * (1 + η ^ 2 / 2) by
          rw [(hm_val T hT).1, div_le_iff₀ (by linarith [(hpt T).2])]
          have h1 : 1 ≤ (1 + η ^ 2 / 2) * (1 - nibbleTriProb T_surv w₀ η D T) := by
            have hp_le : nibbleTriProb T_surv w₀ η D T ≤ η ^ 2 / 4 := (hpt T).2.trans hsmall
            have hp_nn : 0 ≤ nibbleTriProb T_surv w₀ η D T := (hpt T).1
            have hη2_le : η ^ 2 ≤ 1 / 64 := by nlinarith
            nlinarith
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - η))
          linarith) (NNReal.coe_nonneg _)).trans ?_
      rw [← Finset.sum_mul, mul_comm]
      linarith [mul_le_mul_of_nonneg_left (hdeg e he) (by positivity : 0 ≤ (1 - η) ^ 2 * (1 + η ^ 2 / 2))]
    dsimp only [t_gap]
    have hgap1 : (1 - η) ^ 2 * (1 + η ^ 2 / 2) + (1 / 4) * η ^ 2 ≤ (1 - η) ^ 2 * (1 + η ^ 2) := by
      have hhalf : (1 / 2 : ℝ) ≤ (1 - η) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hhalf (sq_nonneg η)
      linarith
    have hgapD := mul_le_mul_of_nonneg_right hgap1 hD.le
    linarith
  have hVar_le : bernoulliExpect p (fun ω ↦ (Z_e ω - bernoulliExpect p Z_e) ^ 2) ≤ 2 * μ * D := by
    simp_rw [show ∀ ω, (Z_e ω - bernoulliExpect p Z_e) ^ 2 = ∑ T₁ ∈ S, ∑ T₂ ∈ S, (w₀ T₁ : ℝ) * (w₀ T₂ : ℝ) *
        ((I_of T₁ ω - m_of T₁) * (I_of T₂ ω - m_of T₂)) from fun ω ↦ by
      rw [hEZ_eq]; dsimp only [Z_e, nibbleNeighborDeg]; rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, bernoulliExpect_sum]
    have hcov : ∀ T₁ ∈ S, ∀ T₂ ∈ S, bernoulliExpect p (fun ω ↦ (w₀ T₁ : ℝ) * (w₀ T₂ : ℝ) *
          ((I_of T₁ ω - m_of T₁) * (I_of T₂ ω - m_of T₂))) ≤
        (if T₁ = T₂ then (w₀ T₁ : ℝ) * (w₀ T₂ : ℝ) else 0) + (w₀ T₁ : ℝ) * (w₀ T₂ : ℝ) * (8 * η') := by
      intro T₁ h₁ T₂ h₂; rw [bernoulliExpect_mul_const]
      have hexp_cov : bernoulliExpect p (fun ω ↦ (I_of T₁ ω - m_of T₁) * (I_of T₂ ω - m_of T₂)) =
          bernoulliExpect p (fun ω ↦ I_of T₁ ω * I_of T₂ ω) - m_of T₁ * m_of T₂ := by
        rw [show (fun ω ↦ (I_of T₁ ω - m_of T₁) * (I_of T₂ ω - m_of T₂)) =
          fun ω ↦ (I_of T₁ ω * I_of T₂ ω - m_of T₂ * I_of T₁ ω) -
            (m_of T₁ * I_of T₂ ω - m_of T₁ * m_of T₂) from funext fun _ ↦ by ring,
          bernoulliExpect_sub, bernoulliExpect_sub, bernoulliExpect_sub,
          bernoulliExpect_mul_const, bernoulliExpect_mul_const, bernoulliExpect_const]; dsimp only [m_of]; ring
      rw [hexp_cov]; split_ifs with heq
      · subst heq
        have hself : bernoulliExpect p (fun ω ↦ I_of T₁ ω * I_of T₁ ω) = m_of T₁ := by
          dsimp only [I_of]; simp_rw [indEvent_mul_self]; rfl
        rw [hself]; have hm1 := hm_val T₁ h₁
        linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (w₀ T₁ : ℝ) * (w₀ T₁ : ℝ))
          (by nlinarith [hm1.2.1, hm1.2.2] : m_of T₁ - m_of T₁ * m_of T₁ ≤ 1),
          show 0 ≤ (w₀ T₁ : ℝ) * (w₀ T₁ : ℝ) * (8 * η') by positivity]
      · rw [zero_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [I_of]; simp_rw [indEvent_mul]
        let C₁ := (otherEdges e T₁).biUnion (incTriangles T_surv)
        let C₂ := (otherEdges e T₂).biUnion (incTriangles T_surv)
        have hdisj12 : Disjoint (A_z T₁ ∪ A_z T₂) (B_z T₁ ∪ B_z T₂) := by
          rw [show A_z T₁ ∪ A_z T₂ = (otherEdges e T₁ ∪ otherEdges e T₂).image Sum.inl from
            (Finset.image_union _ _).symm,
            show B_z T₁ ∪ B_z T₂ = (C₁ ∪ C₂).image Sum.inr from (Finset.image_union _ _).symm]
          exact disjoint_image_inl_inr _ _
        have hA_disj : Disjoint (A_z T₁) (A_z T₂) := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
          obtain ⟨a₁, ha₁, rfl⟩ := mem_image.mp hx₁; obtain ⟨a₂, ha₂, hEq⟩ := mem_image.mp hx₂
          exact Finset.disjoint_left.mp (disjoint_otherEdges hT_card h₁ h₂ heq) ha₁ (Sum.inl.inj hEq ▸ ha₂)
        rw [bernoulliExpect_indEvent p hdisj12, Finset.prod_union hA_disj,
          show B_z T₁ ∪ B_z T₂ = (C₁ ∪ C₂).image Sum.inr from (Finset.image_union _ _).symm,
          Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        have hpui := Finset.prod_union_inter (s₁ := C₁) (s₂ := C₂)
          (f := fun T' ↦ 1 - nibbleTriProb T_surv w₀ η D T')
        have hm12_eq : m_of T₁ * m_of T₂ = ((∏ i ∈ A_z T₁, p i) * ∏ i ∈ A_z T₂, p i) *
            ((∏ T' ∈ C₁, (1 - nibbleTriProb T_surv w₀ η D T')) *
              ∏ T' ∈ C₂, (1 - nibbleTriProb T_surv w₀ η D T')) := by
          dsimp only [m_of, I_of]
          rw [bernoulliExpect_indEvent p (disjoint_image_inl_inr _ _),
            bernoulliExpect_indEvent p (disjoint_image_inl_inr _ _),
            Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h),
            Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
          dsimp only [A_z, C₁, C₂, p, nibbleCoinProb]; ring
        let c_int := ∏ T' ∈ C₁ ∩ C₂, (1 - nibbleTriProb T_surv w₀ η D T')
        have hc_ge : 1 - 4 * η' ≤ c_int := by
          have h1 := one_sub_sum_le_prod_one_sub (C₁ ∩ C₂) (nibbleTriProb T_surv w₀ η D)
            fun T' _ ↦ ⟨(hpt T').1, (hpt T').2.trans (by linarith)⟩
          have hsum4 : ∑ T' ∈ C₁ ∩ C₂, nibbleTriProb T_surv w₀ η D T' ≤ 4 * η' :=
            (Finset.sum_le_sum fun T' _ ↦ (hpt T').2).trans (by
              rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (card_inter_otherEdges_cones_le_four hT_card h₁ h₂ heq)) hη'_nn)
          dsimp only [c_int]; linarith
        have hc_le1 : c_int ≤ 1 := Finset.prod_le_one₀
          (fun T' _ ↦ by linarith [(hpt T').2]) (fun T' _ ↦ by linarith [(hpt T').1])
        have hrel : (((∏ i ∈ A_z T₁, p i) * ∏ i ∈ A_z T₂, p i) *
            ∏ x ∈ C₁ ∪ C₂, (1 - p (Sum.inr x))) * c_int = m_of T₁ * m_of T₂ := by
          rw [hm12_eq, mul_assoc ((∏ i ∈ A_z T₁, p i) * _)]
          exact congrArg (((∏ i ∈ A_z T₁, p i) * ∏ i ∈ A_z T₂, p i) * ·) hpui
        have hm12_le1 : m_of T₁ * m_of T₂ ≤ 1 :=
          (mul_le_of_le_one_left (hm_val T₂ h₂).2.1 (hm_val T₁ h₁).2.2).trans (hm_val T₂ h₂).2.2
        nlinarith [hm12_le1, mul_nonneg (hm_val T₁ h₁).2.1 (hm_val T₂ h₂).2.1]
    refine (Finset.sum_le_sum fun T₁ h₁ ↦ Finset.sum_le_sum fun T₂ h₂ ↦ hcov T₁ h₁ T₂ h₂).trans ?_
    have hsplit : (∑ T₁ ∈ S, ∑ T₂ ∈ S, ((if T₁ = T₂ then (w₀ T₁ : ℝ) * (w₀ T₂ : ℝ) else 0) +
        (w₀ T₁ : ℝ) * (w₀ T₂ : ℝ) * (8 * η'))) =
        (∑ T₁ ∈ S, (w₀ T₁ : ℝ) ^ 2) + (8 * η') * (∑ T₁ ∈ S, (w₀ T₁ : ℝ)) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]; congr 1
      · exact Finset.sum_congr rfl fun T₁ h₁ ↦ by simp [Finset.sum_ite_eq, h₁, sq]
      · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun T₁ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T₂ _ ↦ by ring
    rw [hsplit]
    have hsq1 : ∑ T₁ ∈ S, (w₀ T₁ : ℝ) ^ 2 ≤ μ * D := by
      calc ∑ T₁ ∈ S, (w₀ T₁ : ℝ) ^ 2
        _ ≤ ∑ T₁ ∈ S, μ * (w₀ T₁ : ℝ) := Finset.sum_le_sum fun T₁ _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hw₀_max T₁) (NNReal.coe_nonneg _)
        _ = μ * ∑ T₁ ∈ S, (w₀ T₁ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ μ * D := mul_le_mul_of_nonneg_left (hdeg e he) hμ.le
    have hsq2 : (8 * η') * (∑ T₁ ∈ S, (w₀ T₁ : ℝ)) ^ 2 ≤ (8 * η') * D ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (hdeg e he) 2)
        (by positivity : 0 ≤ 8 * η')
    have hlin : (8 * η') * D ^ 2 = 8 * η * (μ * D) := by
      dsimp only [η']; field_simp
    have h8η : 8 * η * (μ * D) ≤ μ * D := by
      have hMD : 0 < μ * D := mul_pos hμ hD
      nlinarith
    linarith
  refine ⟨hmean_gap, ?_⟩
  have hch := (bernoulliExpect_chebyshev_upper hp_val Z_e (by positivity : 0 < t_gap)).trans hVar_le
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < D / 16)
  dsimp only [t_gap] at hch ⊢; linarith [show ((1 / 4) * η ^ 2 * D) ^ 2 * bernoulliExpect p
      (fun ω ↦ if bernoulliExpect p Z_e + (1 / 4) * η ^ 2 * D < Z_e ω then (1 : ℝ) else 0) =
    (bernoulliExpect p (fun ω ↦ if bernoulliExpect p Z_e + (1 / 4) * η ^ 2 * D < Z_e ω then (1 : ℝ) else 0) *
      (η ^ 4 * D)) * (D / 16) by ring, show 2 * μ * D = (32 * μ) * (D / 16) by ring]

end NibbleConcentration

end Erdos76
