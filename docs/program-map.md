# Program map

Every file below is copied unchanged to `src/reference_snapshot/`.
Execution from the new folder is not yet advertised as portable.
Existing numerical names are retained to avoid changing imports and provenance.

## Maintained entry points

- `scripts/prepare_gp_run.py`: generate an isolated GP working copy and exact
  configuration, without changing numerical functions or running GP.
- `scripts/reproduce_case.py`: documented individual interval replays.
- `scripts/audit_case.py`: case-specific coverage and inclusion checks.
- `scripts/check_archive.py`: file integrity and saved-table arithmetic.

The numbered programs below are preserved references, not a promise that
all their old batch paths are portable. See `repository-roadmap.md` for the
remaining migration work.

## Shared Module

- [`quadratic_characters.py`](../src/reference_snapshot/quadratic_characters.py)
- [`screening_core.py`](../src/reference_snapshot/screening_core.py)

## Search

- [`01_select_all_X.py`](../src/reference_snapshot/01_select_all_X.py)
- [`02_screen_parameters_all.py`](../src/reference_snapshot/02_screen_parameters_all.py)
- [`02b_summarize_by_conductor.py`](../src/reference_snapshot/02b_summarize_by_conductor.py)
- [`15_refine_best_pairs_by_D.py`](../src/reference_snapshot/15_refine_best_pairs_by_D.py)
- [`17_select_robust_X.py`](../src/reference_snapshot/17_select_robust_X.py)
- [`31_search_one_checkpointed.py`](../src/reference_snapshot/31_search_one_checkpointed.py)

## Gp Mesh

- [`03_export_gp_config.py`](../src/reference_snapshot/03_export_gp_config.py)
- [`03_region_a.gp`](../src/reference_snapshot/03_region_a.gp)

## Interval Verifier

- [`04_certify_region_a.py`](../src/reference_snapshot/04_certify_region_a.py)
- [`05_certify_regions_bc.py`](../src/reference_snapshot/05_certify_regions_bc.py)

## Batch Or Reporting

- [`10_recheck_full_left_edges.py`](../src/reference_snapshot/10_recheck_full_left_edges.py)
- [`11_certify_retuned_D_cases.py`](../src/reference_snapshot/11_certify_retuned_D_cases.py)
- [`12_certify_explicit_D_caps.py`](../src/reference_snapshot/12_certify_explicit_D_caps.py)
- [`13_recompute_D_left_edges.py`](../src/reference_snapshot/13_recompute_D_left_edges.py)
- [`16_compile_best_pairs_by_m_D.py`](../src/reference_snapshot/16_compile_best_pairs_by_m_D.py)
- [`18_certify_m3_97_batch.py`](../src/reference_snapshot/18_certify_m3_97_batch.py)
- [`22_certify_m3_m4_screen_pairs.py`](../src/reference_snapshot/22_certify_m3_m4_screen_pairs.py)
- [`23_finalize_m3_97_certificates.py`](../src/reference_snapshot/23_finalize_m3_97_certificates.py)
- [`24_certify_m98_199.py`](../src/reference_snapshot/24_certify_m98_199.py)
- [`25_finalize_m98_199_certificates.py`](../src/reference_snapshot/25_finalize_m98_199_certificates.py)
- [`26_export_D34_complete_table_m3_199.py`](../src/reference_snapshot/26_export_D34_complete_table_m3_199.py)
- [`27_certify_current_best_pairs_v5.py`](../src/reference_snapshot/27_certify_current_best_pairs_v5.py)
- [`30_extend_checkpointed_batch.py`](../src/reference_snapshot/30_extend_checkpointed_batch.py)

## Figure Generator

- [`05_plot_diagnostics.py`](../src/reference_snapshot/05_plot_diagnostics.py)
- [`06_plot_region_a_outputs.py`](../src/reference_snapshot/06_plot_region_a_outputs.py)
- [`07_plot_riemann_siegel_comparisons.py`](../src/reference_snapshot/07_plot_riemann_siegel_comparisons.py)
- [`08_export_selected_figures.py`](../src/reference_snapshot/08_export_selected_figures.py)
- [`09_plot_region_a_minimum.py`](../src/reference_snapshot/09_plot_region_a_minimum.py)
- [`10_plot_retuned_region_a.py`](../src/reference_snapshot/10_plot_retuned_region_a.py)
- [`14_plot_D_region_a_comparison.py`](../src/reference_snapshot/14_plot_D_region_a_comparison.py)
- [`28_make_m4_manuscript_figures.py`](../src/reference_snapshot/28_make_m4_manuscript_figures.py)
- [`29_plot_m11_D_region_a_comparison.py`](../src/reference_snapshot/29_plot_m11_D_region_a_comparison.py)

