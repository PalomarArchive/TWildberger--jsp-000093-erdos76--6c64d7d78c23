module

public import Erdos76
public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Axiom & Completeness Audit (`Audit.lean`)

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem)
Acknowledgements: This research was supported by the Israel Science Foundation within the MAPATZ
program (Grant No. 399/23).

Verifies at elaboration time that **every foundational, intermediate, certificate-soundness, and
top-level Erdős Problem #76 theorem** (`erdos_76_lower_bound`, `erdos_76_sharp`, `erdos_76_tendsto`,
`erdos_76_sharp_two_coloring`) depends **strictly** on standard classical Lean foundations
`[propext, Classical.choice, Quot.sound]`, with **zero `sorryAx`**, **zero custom axioms**, and
**zero `Lean.ofReduceBool` / `native_decide` compiler-trust axioms**.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let stdAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let verifiedComplete : List Name := [
    -- Phase 1 Foundations & Face 1 Tight Upper Bound (24 theorems):
    ``Erdos76.graphOfColoring_coloringOfGraph,
    ``Erdos76.card_inter_le_one_iff_disjoint_triangleEdges,
    ``Erdos76.maxPackingNumber_eq_add,
    ``Erdos76.goodman_exact_identity,
    ``Erdos76.goodman_lower_bound_nat,
    ``Erdos76.goodman_lower_bound_real,
    ``Erdos76.goodman_even_lower_bound,
    ``Erdos76.goodman_fpack_lower_bound,
    ``Erdos76.fractionalEdgeSize_eq_three_mul_weight,
    ``Erdos76.weak_lp_duality,
    ``Erdos76.nuStar_averaging,
    ``Erdos76.fpack_averaging,
    ``Erdos76.exists_deleteVertex_fpack_density_le,
    ``Erdos76.compl_balancedBipartiteGraph_card_edgeFinset,
    ``Erdos76.choose_half_add_choose_compl_eq,
    ``Erdos76.erdos_76_upper_bound_exact,
    ``Erdos76.erdos_76_upper_bound_asymptotic,
    ``Erdos76.minMonoPackingNumber_le_sq_div_twelve,
    ``Erdos76.fpack_balancedBipartiteGraph_eq,
    ``Erdos76.pentagonBlowup_fpack_le,
    ``Erdos76.pentagonBlowup17_fpack_lt_64,
    ``Erdos76.obs_quintuple_fin5,
    ``Erdos76.prop_no_bad_configs,
    ``Erdos76.exists_low_fpack_chain,
    -- Phase 2A Pillar B — Pentagon Blow-Ups & Extensions (`Erdos76/Pentagon.lean`, 18 theorems):
    ``Erdos76.oneFlipPentagonBlowup_fpack_le,
    ``Erdos76.isOneFlipPentagonBlowup_dichotomy,
    ``Erdos76.prop_AB_complete,
    ``Erdos76.prop_AB_matching,
    ``Erdos76.prop_AB_two_edges,
    ``Erdos76.prop_AB_three_five,
    ``Erdos76.prop_ABC,
    ``Erdos76.fpack_pentagon_gluing_lower,
    ``Erdos76.prop_pentagon_packing_a,
    ``Erdos76.prop_pentagon_packing_b,
    ``Erdos76.prop_exactly_one_bad_config,
    ``Erdos76.lem_pentagon_balanced,
    ``Erdos76.lem_pentagon_two_to_five,
    ``Erdos76.lem_pentagon_three_four_four_four_five,
    ``Erdos76.lem_pentagon_balanced_mistake,
    ``Erdos76.familyC_step,
    ``Erdos76.thm_pentagon,
    ``Erdos76.lem_pentagon,
    -- Phase 2A Pillar B — Almost-Bipartite Colorings & Inductive Step (`Erdos76/AlmostBipartite.lean`, 6 theorems):
    ``Erdos76.cyclic_interval_slicing,
    ``Erdos76.exists_rational_blob_completion,
    ``Erdos76.prop_min_four_applicable,
    ``Erdos76.prop_cover_k_triangles,
    ``Erdos76.prop_almost_bip_extremal_bound_of_n_four,
    ``Erdos76.lem_almost_bip_step_of_n_four,
    -- Phase 2B Pillar A — Haxell-Rodl Fractional-to-Integral Triangle Packing (`HR1..HR4` + `NibblePacking`, 5 theorems):
    ``Erdos76.exists_small_weight_fractionalPacking,
    ``Erdos76.small_weight_nibble_packing,
    ``Erdos76.thm_haxell_rodl,
    ``Erdos76.nuStar_sub_maxTrianglePacking_abs_le,
    ``Erdos76.cor_haxell_rodl,
    -- Phase 2B Pillar C — Companion Paper `arXiv:2008.05313` + 72,704 LP / 1,066,419 DAG Kernel Certificates (`NFour1..3c` + `Lemma1Soundness`, 8 theorems):
    ``Erdos76.lem_n_four_compressed_base,
    ``Erdos76.thm_n_four_a_proved,
    ``Erdos76.thm_n_four_proved,
    ``Erdos76.cor_n_four_frac_proved,
    ``Erdos76.thm_n_four,
    ``Erdos76.lem_almost_bip_step,
    ``Erdos76.lem_almost_bip_step_red,
    ``Erdos76.prop_almost_bip_extremal_bound,
    -- Phase 2C Pillar D & Top-Level Erdős Problem #76 Resolution (0 sorrys, 0 native_decide):
    ``Erdos76.lem_computer_proved,
    ``Erdos76.lem_computer,
    ``Erdos76.thm_frac_main_almost_extremal,
    ``Erdos76.thm_frac_main_extremal_lower,
    ``Erdos76.erdos_76_lower_bound,
    ``Erdos76.erdos_76_sharp,
    ``Erdos76.erdos_76_tendsto,
    ``Erdos76.erdos_76_sharp_two_coloring,
    ``Erdos76Challenge.erdos_76_lower_bound,
    ``Erdos76Challenge.erdos_76_sharp,
    ``Erdos76Challenge.erdos_76_tendsto,
    ``Erdos76Challenge.erdos_76_sharp_two_coloring
  ]
  for thm in verifiedComplete do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ stdAllowed then
        throwError m!"Disallowed axiom in sorry-free theorem {thm}: {ax}"

#print axioms Erdos76.maxPackingNumber_eq_add
#print axioms Erdos76.goodman_exact_identity
#print axioms Erdos76.goodman_lower_bound_nat
#print axioms Erdos76.weak_lp_duality
#print axioms Erdos76.fpack_averaging
#print axioms Erdos76.erdos_76_upper_bound_exact
#print axioms Erdos76.erdos_76_upper_bound_asymptotic
#print axioms Erdos76.fpack_balancedBipartiteGraph_eq
#print axioms Erdos76.pentagonBlowup17_fpack_lt_64
#print axioms Erdos76.prop_pentagon_packing_a
#print axioms Erdos76.prop_pentagon_packing_b
#print axioms Erdos76.lem_pentagon_balanced_mistake
#print axioms Erdos76.thm_pentagon
#print axioms Erdos76.lem_pentagon
#print axioms Erdos76.prop_cover_k_triangles
#print axioms Erdos76.prop_almost_bip_extremal_bound_of_n_four
#print axioms Erdos76.lem_almost_bip_step_of_n_four
#print axioms Erdos76.exists_low_fpack_chain
#print axioms Erdos76.thm_haxell_rodl
#print axioms Erdos76.cor_haxell_rodl
#print axioms Erdos76.lem_n_four_compressed_base
#print axioms Erdos76.thm_n_four
#print axioms Erdos76.cor_n_four_frac_proved
#print axioms Erdos76.lem_almost_bip_step
#print axioms Erdos76.prop_almost_bip_extremal_bound
#print axioms Erdos76.lem_computer
#print axioms Erdos76.thm_frac_main_almost_extremal
#print axioms Erdos76.thm_frac_main_extremal_lower
#print axioms Erdos76.erdos_76_lower_bound
#print axioms Erdos76.erdos_76_sharp
#print axioms Erdos76.erdos_76_tendsto
#print axioms Erdos76.erdos_76_sharp_two_coloring
#check Erdos76.erdos_76_lower_bound
#check Erdos76.erdos_76_sharp
#check Erdos76.erdos_76_tendsto
#check Erdos76.erdos_76_sharp_two_coloring
#print axioms Erdos76Challenge.erdos_76_lower_bound
#print axioms Erdos76Challenge.erdos_76_sharp
#print axioms Erdos76Challenge.erdos_76_tendsto
#print axioms Erdos76Challenge.erdos_76_sharp_two_coloring
#check Erdos76Challenge.erdos_76_lower_bound
#check Erdos76Challenge.erdos_76_sharp
#check Erdos76Challenge.erdos_76_tendsto
#check Erdos76Challenge.erdos_76_sharp_two_coloring
