/-
  Check.lean — Exhaustive Axiom Audit

  Run with:
      lake build && lake env lean Check.lean

  Every theorem below must depend ONLY on standard Lean 4 core axioms
  (`propext`, `Classical.choice`, `Quot.sound` — or none at all).
  Zero `sorryAx`, zero custom `axiom`, zero `Lean.ofReduceBool`.
-/

import ATG

open ATG ATG.Hypercube ATG.Elliptope ATG.Johnson ATG.Universal ATG.Goldbach ATG.Sunflower

-- 000. Original Research VI: Erdős Problem #20 (Sunflower Conjecture) — Sharp Euclidean
--      Placement Geometry, Alternating Hexagon Optimum, Planar O(r^3 log r), Simplex-Prism,
--      Signed-Code Sharpening, Ball-Separation Barrier & Anchor-Ladder Conservation Law
#print axioms interval_three_group_exact_identity
#print axioms interval_three_group_pair_sum_bound
#print axioms universal_three_group_tradeoff_and_ceiling
#print axioms universal_three_group_efficiency_ceiling
#print axioms one_dim_sunflower_impossibility
#print axioms three_translates_quarter_ceiling
#print axioms centered_rectangle_exact_feasibility_and_ceiling
#print axioms alternating_hexagon_exact_geometry
#print axioms alternating_hexagon_surplus_and_gaps
#print axioms alternating_hexagon_approaches_one_third
#print axioms alternating_hexagon_global_efficiency_optimum
#print axioms middle_half_optimal_margin
#print axioms planar_r_petal_full_anchor_gaps
#print axioms planar_r_petal_harmonic_cost_and_r3_log_bound
#print axioms simplex_prism_minkowski_pair_gap
#print axioms signed_code_wire_gap_and_optimal_T
#print axioms ball_separation_quadratic_barrier
#print axioms part2_anchor_ladder_conservation_law
#print axioms sunflower_exponential_bound_from_hexagon

-- 00. Original Research V: Binary Goldbach × ATG (Spectral Thresholds, Covering
--     Equivalence & Three Formalized Structural Barriers)
#print axioms goldbach_antipodal_energy_identity
#print axioms goldbach_iff_even_energy_dominates
#print axioms goldbach_pairing_matrix_frobenius_eq
#print axioms goldbach_iff_not_covered_by_small_primes
#print axioms goldbach_verified_up_to_1000
#print axioms goldbach_spectral_representation
#print axioms binary_circle_method_exact_barrier
#print axioms ternary_spectral_gap_sufficiency
#print axioms goldbach_sumset_coverage_cauchy_schwarz
#print axioms goldbach_exceptional_set_variance_bound
#print axioms selberg_parity_mirror_zero_binary_goldbach
#print axioms selberg_parity_mirror_congruence_indistinguishable
#print axioms selberg_parity_mirror_ternary_positive
#print axioms atg_elliptope_indicator_ceiling
#print axioms atg_subadditive_covering_barrier
#print axioms goldbach_semiprime_zero_abc_defect

-- 0. Original Research IV: Universal Dimension Collapse, 2-Bank Classification,
--    Delorme–Poljak SDP Duality, Symmetric BIBDs, Fano Plane & Bent Functions
#print axioms gram_schmidt_triangular
#print axioms triangular_forward_solve
#print axioms sphere_ray_lift
#print axioms universal_dimension_collapse_to_m
#print axioms universal_dimension_collapse_to_L
#print axioms universal_dimension_collapse_min_m_L
#print axioms two_bank_hilbert_necessity
#print axioms two_bank_planar_sufficiency
#print axioms delorme_poljak_sdp_duality
#print axioms symmetric_bibd_exact_hilbert_identity
#print axioms fano_plane_unique_subcritical_projective_plane
#print axioms fano_plane_1d_ceiling_vs_simplex
#print axioms sylvester_design_exact_hilbert_identity
#print axioms maiorana_mcfarland_bent_eigenvector
#print axioms sylvester_design_bent_exact_threshold
#print axioms sylvester_design_simplex_exact_norm

-- 0A. Original Research III: Johnson-Scheme Exact Three-Regime Phase Transition
#print axioms johnson_double_absorption
#print axioms subsetsOfSize_length
#print axioms count_pair_coords
#print axioms johnson_off_diag_sum
#print axioms johnson_exact_hilbert_identity
#print axioms johnson_subcritical_optimality
#print axioms regular_simplex_exact_bank_norm
#print axioms johnson_critical_invariance
#print axioms johnson_supercritical_1d_collapse
#print axioms collinear_1d_exact_bank_norm
#print axioms balanced_halfcut_1d_universal_ceiling
#print axioms balanced_halfcut_simplex_exceeds_sqrtL
#print axioms johnson_simplex_elliptope_impossibility

-- 0B. Original Research II: Antipodal Elliptope, Walsh–Hadamard & Dimension Jump
#print axioms universal_steiner_poly_bound
#print axioms elliptope_bank_steiner_saving
#print axioms elliptope_exact_impossibility
#print axioms elliptope_modular_error_floor
#print axioms bessel_inequality_orthogonal_cuts
#print axioms orthogonal_cuts_hilbert_optimality
#print axioms orthogonal_cuts_hypersphere_sufficiency
#print axioms walsh_isCutSign
#print axioms walsh_sq_one
#print axioms walsh_orthogonal
#print axioms walsh_exponential_banks_characterization
#print axioms odd_cycle_1d_ceiling
#print axioms odd_cycle_2d_equilateral_witness
#print axioms odd_cycle_global_hilbert_optimality

-- 0B. Original Research I: k-Dimensional Hypercube Antipodal Crossing (Internal ATG Geometry)
#print axioms exists_strict_ball_placement
#print axioms unit_sphere_placement
#print axioms steiner_wire_saving
#print axioms optimal_steiner_unit_sphere
#print axioms hypercube_price_gap
#print axioms hypercube_exact_impossibility
#print axioms hypercube_modular_error_floor
#print axioms hypercube_end_to_end_modular_floor
#print axioms hypercube_tensor_power_amplification
#print axioms witness_beyond_simplex_k2
#print axioms witness_beyond_simplex_k3
#print axioms witness_beyond_simplex_k4
#print axioms witness_beyond_simplex_k5
#print axioms exists_beyond_simplex_for_all_k

-- Core Arithmetic Foundation
#print axioms IsPrime.dvd_mul
#print axioms rad_mul_le
#print axioms rad_pow
#print axioms rad_sq_dvd_of_powerful
#print axioms exists_squarefree_powerful_decomp
#print axioms fermat_little
#print axioms nonWieferich_of_exact_dvd

-- 1. Effective Fermat–Catalan Conjecture
#print axioms hurwitz_gap
#print axioms effective_fermat_catalan
#print axioms effective_fermat_catalan_all_coords

-- 2. Effective Generalized & Classical Pillai's Conjecture
#print axioms pillai_xy_sixth_le
#print axioms effective_generalized_pillai
#print axioms effective_generalized_pillai_all_coords
#print axioms effective_classical_pillai

-- 3. Effective Weak Hall's Conjecture
#print axioms effective_weak_hall

-- 4. Effective Infinitude of Non-Wieferich Primes
#print axioms effective_nonWieferich_gt
#print axioms infinitely_many_nonWieferich_primes
