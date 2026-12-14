import PolySzemeredi

/-! Axiom audit: every main theorem must depend only on the standard Lean
axioms `propext`, `Classical.choice`, `Quot.sound` (or a subset). -/


-- Phase 2A: `gaps.tex` Lemma 2.1 (h = 2) and the sharp step-two bound
#print axioms PolySzemeredi.Gaps.leading_form_mem_ideal
#print axioms PolySzemeredi.Gaps.two_sample_degree_le

-- Phase 2A: `polarized.tex` §8 explicit signed table
#print axioms PolySzemeredi.Polarized.coeff_seven_q0_sq
#print axioms PolySzemeredi.Polarized.coeff_seven_q0_cube
#print axioms PolySzemeredi.Polarized.coeff_seven_q0_pow_four
#print axioms PolySzemeredi.Polarized.coeff_seven_scaled_pow
#print axioms PolySzemeredi.Polarized.eq_low
#print axioms PolySzemeredi.Polarized.eq_lower
#print axioms PolySzemeredi.Polarized.eq_contrast_B
#print axioms PolySzemeredi.Polarized.eq_contrast_four
#print axioms PolySzemeredi.Polarized.eq_contrast_four_ne_zero
#print axioms PolySzemeredi.Polarized.partition_weights
#print axioms PolySzemeredi.Polarized.bRow_one_two
#print axioms PolySzemeredi.Polarized.coeff_eq_sum_eval

-- Phase 2B: `templates.tex` §8 iteration and Lemma 7.1 parameter check
#print axioms PolySzemeredi.Iteration.energy_invariants
#print axioms PolySzemeredi.Iteration.eligible_mass
#print axioms PolySzemeredi.Iteration.clip_sq_le
#print axioms PolySzemeredi.Iteration.energy_drop
#print axioms PolySzemeredi.Iteration.global_drop
#print axioms PolySzemeredi.Iteration.rounds_lt
#print axioms PolySzemeredi.Iteration.initial_error
#print axioms PolySzemeredi.Iteration.scale_recursion
#print axioms PolySzemeredi.Iteration.kkl_upper_length
#print axioms PolySzemeredi.Iteration.kkl_box_bound_uniform_in_P

-- Phase 2B: `templates.tex` §3 elementary components
#print axioms PolySzemeredi.LinearRecurrence.signed_digits_eq_zero
#print axioms PolySzemeredi.LinearRecurrence.encode_face_iff
#print axioms PolySzemeredi.LinearRecurrence.encode_injOn
#print axioms PolySzemeredi.LinearRecurrence.modp_face_lift
#print axioms PolySzemeredi.LinearRecurrence.density_increment_pigeonhole
#print axioms PolySzemeredi.LinearRecurrence.increments_bound
#print axioms PolySzemeredi.LinearRecurrence.regrid_mem_iff
#print axioms PolySzemeredi.LinearRecurrence.regrid_nonvanishing
#print axioms PolySzemeredi.LinearRecurrence.totalDegree_bind₁_le_of_le_one
#print axioms PolySzemeredi.LinearRecurrence.power_step
#print axioms PolySzemeredi.LinearRecurrence.A_rec_le

-- Phase 2B: `templates.tex` §4, hypotheses of Theorem 4.2 for (ourV)
#print axioms PolySzemeredi.UniversalLaw.diag_mem_ourV
#print axioms PolySzemeredi.UniversalLaw.pair_surj_ourV
#print axioms PolySzemeredi.UniversalLaw.markov_fraction
#print axioms PolySzemeredi.UniversalLaw.lambda_accounting

-- Phase 2B: `templates.tex` §5–6 restriction algebra and right-invariant cancellation
#print axioms PolySzemeredi.TwoBaseFactor.grade_mul
#print axioms PolySzemeredi.TwoBaseFactor.kerRestrict
#print axioms PolySzemeredi.TwoBaseFactor.finrank_kerRestrict_lt
#print axioms PolySzemeredi.TwoBaseFactor.kerRestrict_graded
#print axioms PolySzemeredi.TwoBaseFactor.restrictions_le_dim
#print axioms PolySzemeredi.TwoBaseFactor.ell_log_h'_eq_zero
#print axioms PolySzemeredi.TwoBaseFactor.scale_after_restriction
#print axioms PolySzemeredi.TwoBaseFactor.coeff_bound_after_restriction
#print axioms PolySzemeredi.TwoBaseFactor.weight_mul
#print axioms PolySzemeredi.TwoBaseFactor.right_invariant_cancel
#print axioms PolySzemeredi.Iteration.threshold_le_E4
#print axioms PolySzemeredi.Iteration.all_rounds_performable
