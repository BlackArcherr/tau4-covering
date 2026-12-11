#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake build
proofs=.lake/build/tau4-proofs.ndjson
temporary=$(mktemp "${proofs}.XXXXXX")
trap 'rm -f -- "$temporary"' EXIT
lake env leanexport Tau4Covering -- \
  Tau4Covering.extremal \
  Tau4Covering.attained_unique_maximum \
  Tau4Covering.lemmaU \
  Tau4Covering.threeBlockBound \
  Tau4Covering.stability \
  Tau4Covering.stability_example \
  Tau4Covering.window_extremal \
  Tau4Covering.window_stability \
  Tau4Covering.window_many_maximizers \
  Tau4Covering.window_seven_example \
  Tau4Covering.window_failure \
  Tau4Covering.six_edge_distance \
  Tau4Covering.six_misses_exact \
  Tau4Covering.sharp_six_construction \
  Tau4Covering.exponential_core_lower \
  Tau4Covering.projective_core \
  Tau4Covering.projective_family \
  Tau4Covering.tau_five_lower \
  Tau4Covering.tau_five_upper \
  Tau4Covering.tau_five_maximizer_core \
  Tau4Covering.near_small_core \
  Tau4Covering.quadratic_diversity_fraction \
  Tau4Covering.quadratic_diversity_gap \
  Tau4Covering.small_ground_empty \
  Tau4Covering.small_ground_full \
  Tau4Covering.half_ground_maximum \
  Tau4Covering.diversity_aprime \
  Tau4Covering.diversity_sharp \
  Tau4Covering.structural_partition \
  Tau4Covering.short_rows_loss \
  Tau4Covering.missed_edge_rows \
  Tau4Covering.three_missed_blocks \
  Tau4Covering.three_block_exact \
  Tau4Covering.Config.reference_loss_error \
  Tau4Covering.cluster_cross_error \
  Tau4Covering.linear_all_critical_gap \
  Tau4Covering.mem_class_iff_contains \
  Tau4Covering.covers_iff_missed_petals \
  Tau4Covering.OrderedParts.actual_tail_count \
  Tau4Covering.OrderedParts.classify \
  Tau4Covering.OrderedParts.exceptional_cases \
  Tau4Covering.six_seven \
  Tau4Covering.geometricBox_eq_count \
  Tau4Covering.geometric_box_lower \
  Tau4Covering.geometric_box_upper \
  Tau4Covering.core_budget_general \
  Tau4Covering.budget_eight_two \
  Tau4Covering.iota_linear \
  Tau4Covering.critical_cluster_shapes \
  Tau4Covering.off_list_loss_attained \
  Tau4Covering.small_rank_linear_extremal \
  Tau4Covering.small_rank_far_extremal \
  Tau4Covering.Newton.binomialCheck_sound \
  Tau4Covering.WindowPoly.extremal_at \
  Tau4Covering.WindowPoly.rank_extremal_from_cells \
  Tau4Covering.extremal_between \
  Tau4Covering.from_certified_range \
  Tau4Covering.fourteen_shadow_margin \
  Tau4Covering.large_critical_loss_tight \
  Tau4Covering.critical_gap_740 \
  Tau4Covering.linear_stability_700 > "$temporary"
mv -- "$temporary" "$proofs"
