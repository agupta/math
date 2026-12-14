import GalSinger

/-! Axiom audit: every main theorem must depend only on
`propext`, `Classical.choice`, `Quot.sound`. -/

-- §2: Tate cohomology (Lemma 2.1, Theorem 2.2)
#print axioms GalSinger.TateComplex.fil_exact
#print axioms GalSinger.TateComplex.exact_of_free
#print axioms GalSinger.TateHom.cone_acyclic
#print axioms GalSinger.TateHom.injective_of_quasiIso
#print axioms GalSinger.TateHom.surjective_fil_of_quasiIso
#print axioms GalSinger.GradedComplex.sq_injective
#print axioms GalSinger.DiagonalModel.square_detects
#print axioms GalSinger.DiagonalModel.degree_bound

#print axioms GalSinger.Interfaces.SteenrodDiagonal.degree_bound

-- §2.3: Proposition 2.4, Tate module (2.3)
#print axioms GalSinger.prop_2_4
#print axioms GalSinger.homology_vanishes_of_odd
#print axioms GalSinger.instModuleTateModule
#print axioms GalSinger.tateMap_smul

-- §3: poly-free groups, the involution, Theorem 3.2 skeleton
#print axioms GalSinger.PolyFreeSeries.locallyIndicable
#print axioms GalSinger.antiHom_involutive
#print axioms GalSinger.exists_involution
#print axioms GalSinger.thm_3_2

-- §4–5: γ-algebra, Theorem 1.1, Corollary (Charney–Davis)
#print axioms GalSinger.gamma_eq_of_expansion
#print axioms GalSinger.FinComplex.hPoly_eq_of_numerator
#print axioms GalSinger.FinComplex.gamma_formula
#print axioms GalSinger.FinComplex.gal_conjecture_flag_spheres
#print axioms GalSinger.FinComplex.charney_davis_conjecture

-- Consistency witness
#print axioms GalSinger.pentagon_gamma_one
#print axioms GalSinger.pentagonInputs

-- Phase 3: weighted-counterexample.tex, the K_{4,4} closed form
#print axioms GalSinger.Weighted.fa_eq_piece
#print axioms GalSinger.Weighted.fa_eq_pieceA
#print axioms GalSinger.Weighted.pieceA_injective
#print axioms GalSinger.Weighted.F_not_finitely_rational
#print axioms GalSinger.Weighted.F_eq_integer_form
#print axioms GalSinger.Weighted.F_not_bounded_integer_form
#print axioms GalSinger.Weighted.fa_bounds

-- Phase 3: gamma-positivity.tex, the link comparison Γ_X ≥ Γ_L (algebraic core)
#print axioms GalSinger.FinComplex.gamma_sub_eq_o
#print axioms GalSinger.FinComplex.link_gamma_le
#print axioms GalSinger.pentagonLinkInputs
#print axioms GalSinger.pentagon_link_gamma_le
#print axioms GalSinger.Weighted.F_right_rational
#print axioms GalSinger.Weighted.chain_sum_eq_fa
#print axioms GalSinger.FinComplex.hPoly_coneOff
#print axioms GalSinger.FinComplex.theta_nonneg
#print axioms GalSinger.FinComplex.hPoly_union
#print axioms GalSinger.FinComplex.equator_gamma_le
