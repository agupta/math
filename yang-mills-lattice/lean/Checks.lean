import YangMillsLattice

/-!
# Axiom audit

Each main theorem must depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Run with
`lake env lean -DwarningAsError=true Checks.lean`.
-/

-- scaffold
#print axioms YangMillsLattice.scaffold_ok

-- Kernels.lean (Schur product theorem and Loewner monotonicity)
#print axioms YangMillsLattice.posSemidef_hadamard
#print axioms YangMillsLattice.hprod_posSemidef
#print axioms YangMillsLattice.hprod_sub_posSemidef

-- GaussianSuperposition.lean (NeutralMode.tex §2, §3, §7)
#print axioms YangMillsLattice.GaussianSuperposition.tilt_kernel_bound
#print axioms YangMillsLattice.GaussianSuperposition.abstract_tilt
#print axioms YangMillsLattice.GaussianSuperposition.prod_inv_one_sub_le
#print axioms YangMillsLattice.GaussianSuperposition.diagonal_inverse_domination
#print axioms YangMillsLattice.GaussianSuperposition.exists_tilt_parameter
#print axioms YangMillsLattice.GaussianSuperposition.expansion_factor_le
#print axioms YangMillsLattice.GaussianSuperposition.tensor_exponential_separation
#print axioms YangMillsLattice.GaussianSuperposition.tensor_exponential_separation_abs
#print axioms YangMillsLattice.GaussianSuperposition.indicator_covariance
#print axioms YangMillsLattice.GaussianSuperposition.gap_le_of_covariance
#print axioms YangMillsLattice.GaussianSuperposition.transfer_gap_upper_bound
#print axioms YangMillsLattice.GaussianSuperposition.cos_le_exp_neg_sq_div_two
#print axioms YangMillsLattice.GaussianSuperposition.odd_pow_cos_le_exp
#print axioms YangMillsLattice.GaussianSuperposition.one_sub_pow_le
#print axioms YangMillsLattice.GaussianSuperposition.one_sub_le_pow

-- SliceEntropy.lean (PlaneEntropy.tex finite cores, Lemma 2.1, Lemma 5.1)
#print axioms YangMillsLattice.SliceEntropy.kl_nonneg
#print axioms YangMillsLattice.SliceEntropy.kl_eq_zero_iff
#print axioms YangMillsLattice.SliceEntropy.kl_le_chiSq
#print axioms YangMillsLattice.SliceEntropy.condMI_nonneg
#print axioms YangMillsLattice.SliceEntropy.condMI_eq_zero_iff
#print axioms YangMillsLattice.SliceEntropy.condEnt_nonneg
#print axioms YangMillsLattice.SliceEntropy.condEnt_eq_zero_iff
#print axioms YangMillsLattice.SliceEntropy.condEnt_eq_zero_iff_exists_fun
#print axioms YangMillsLattice.SliceEntropy.antitone_cesaro_const
#print axioms YangMillsLattice.SliceEntropy.telescoping_rate_bound

-- CoulombEstimates.lean (CoulombCubes.tex gauge/potential comparison; GaussianBridge algebra)
#print axioms YangMillsLattice.CoulombEstimates.edge_excess
#print axioms YangMillsLattice.CoulombEstimates.re_star_mul_skew
#print axioms YangMillsLattice.CoulombEstimates.transition_identity
#print axioms YangMillsLattice.CoulombEstimates.unit_cutoff_identity
#print axioms YangMillsLattice.CoulombEstimates.excess_sum_identity
#print axioms YangMillsLattice.CoulombEstimates.stability
#print axioms YangMillsLattice.CoulombEstimates.face_recursion
#print axioms YangMillsLattice.CoulombEstimates.one_sub_re_eq_normSq
#print axioms YangMillsLattice.CoulombEstimates.one_sub_normSq_le
#print axioms YangMillsLattice.CoulombEstimates.two_one_sub_re_avg
#print axioms YangMillsLattice.CoulombEstimates.one_sub_sum_le_prod
#print axioms YangMillsLattice.CoulombEstimates.smallball_sum
#print axioms YangMillsLattice.CoulombEstimates.concave_ratio_antitone
#print axioms YangMillsLattice.CoulombEstimates.concave_secant
#print axioms YangMillsLattice.CoulombEstimates.slope_le_secant
#print axioms YangMillsLattice.CoulombEstimates.slope_exists
#print axioms YangMillsLattice.CoulombEstimates.three_copy_bound
#print axioms YangMillsLattice.CoulombEstimates.re_mul_self
#print axioms YangMillsLattice.CoulombEstimates.re_diff_mul_star_avg
