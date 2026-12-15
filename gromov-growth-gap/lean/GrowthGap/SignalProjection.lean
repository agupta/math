module
public import GrowthGap.SignalHit

/-! A projection for the mixed walk, with a sharper commutator bound
on active letters and energy measured on those same letters. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R : Law G} {N l d : ℕ} {A δ ε η : ℝ}

theorem projection_mass {M : Matrix ι ι ℝ} (h : M.IsHermitian) {t : ℝ}
    (hd : 0 < d) (lo : (d:ℝ)⁻¹ ≤ t) (b : mass M ≤ 1) :
    mass (projection h t) ≤ (d:ℝ)^2 := by
  rw [← mass_change h.eigenvectorUnitary,projection,change_back]
  simp only [mass,cut,Matrix.diagonal_apply,ite_pow,zero_pow (by decide : 2 ≠ 0),
    one_pow,sum_ite_eq,mem_univ,ite_true]
  apply le_trans _ (mul_le_of_le_one_right (sq_nonneg (d:ℝ)) ((spectral_mass h).le.trans b))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases e : t < |h.eigenvalues i|
  · have a := (inv_le_iff_one_le_mul₀ (by positivity : 0 < (d:ℝ))).mp (lo.trans e.le)
    have p := pow_le_pow_left₀ zero_le_one a 2
    rw [mul_pow,sq_abs,one_pow,mul_comm] at p
    simpa [e] using p
  simp [e,sq_nonneg,mul_nonneg]

/-- The extra energy is a lower bound for a different law from the
one defining the almost-harmonic walk. -/
structure Fine (O : Orbit P ι N A δ) (R : Law G) (d : ℕ) (ε η : ℝ)
    extends Slice O d ε where
  size : mass Q ≤ (d:ℝ)^2
  total_comm : ∀ s ∈ P.dom, mass (O.U s*Q-Q*O.U s) ≤ ε^2
  active_comm : ∀ s ∈ R.dom, mass (O.U s*Q-Q*O.U s) ≤ η^2
  active_energy : 1 ≤ (d:ℝ)^2 * R.avg (fun s => len (Q *ᵥ O.b s)^2)

namespace Orbit
variable (O : Orbit P ι N A δ)

theorem cut_active (dom : R.Dominated P) {M : Matrix ι ι ℝ} (h : M.IsHermitian) {t : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) (hi : t ≤ 2*(d:ℝ)⁻¹) (mass_bd : mass M ≤ 1)
    (signal_bd : 8 ≤ (d:ℝ)*O.hit R M) :
    1 ≤ (d:ℝ)^2 * R.avg (fun s => len (projection h t *ᵥ O.b s)^2) := by
  have b : R.avg (fun s => (d:ℝ)*(O.b s ⬝ᵥ M *ᵥ O.b s)) ≤
      R.avg (fun s => (d:ℝ)^2*len (projection h t *ᵥ O.b s)^2 + 3*len (O.b s)^2) :=
    R.mono fun s _ => cut_charge h (Nat.cast_pos.mpr hd) ht hi mass_bd (O.b s)
  rw [R.mul,R.add,R.mul,R.mul] at b
  unfold hit at signal_bd
  have e := O.other_energy dom
  unfold q at e
  linarith only [b,signal_bd,e]

theorem fine (dom : R.Dominated P) (hl : l ≤ N) (hd : 0 < d)
    (hit_bd : 8 ≤ (d:ℝ)*O.hit R (O.M l)) (ep : 0 ≤ ε)
    (tol : ∀ s ∈ P.dom, O.err l s ≤ ((2*(d:ℝ)^3)⁻¹)^2 * ε^2)
    (acc : ∀ s ∈ R.dom, O.err l s ≤ ((2*(d:ℝ)^3)⁻¹)^2 * η^2) :
    Nonempty (Fine O R d ε η) := by
  let h := O.M_sym l
  have b : ∑ i, h.eigenvalues i ^ 2 ≤ ((1:ℕ):ℝ) := by
    rw [spectral_mass,Nat.cast_one]
    exact O.M_mass _
  obtain ⟨t,lo,hi,sep⟩ := gap _ 1 d (by decide) hd b
  rw [Nat.cast_one,mul_one] at hi
  simp only [Nat.cast_one,mul_one] at sep
  have hp : 0 < (d:ℝ)⁻¹ := by positivity
  have dp : 0 < (2*(d:ℝ)^3)⁻¹ := by positivity
  have ht := le_trans (le_add_of_nonneg_right dp.le) hi
  have sig : 4 ≤ (d:ℝ)*O.signal (O.M l) := by
    have e : O.hit R (O.M l) ≤ 2*O.signal (O.M l) := by
      apply dom.bound
      intro s
      rw [M,Law.cov_form]
      exact Law.ge _ fun _ _ => sq_nonneg _
    linarith only [hit_bd,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d)]
  obtain ⟨B,fac,_⟩ := projection_factor h hp lo
  refine ⟨⟨⟨projection h t,(projection_laws h t).1,(projection_laws h t).2,
    cut_rank h hd lo (O.M_mass _),?_,ep,?_,
    O.cut_energy h hd (hp.le.trans lo) ht (O.M_mass _) sig⟩,
    projection_mass h hd lo (O.M_mass _),?_,?_,
    O.cut_active dom h hd (hp.le.trans lo) ht (O.M_mass _) hit_bd⟩⟩
  · intro v
    rw [fac,← mulVec_mulVec]
    exact O.valid_M hl _
  · intro s hs
    apply op_of_mass
    exact le_of_mul_le_mul_left ((cut_comm h dp.le sep (O.U s)).trans (tol s hs)) (by positivity)
  · intro s hs
    exact le_of_mul_le_mul_left ((cut_comm h dp.le sep (O.U s)).trans (tol s hs)) (by positivity)
  intro s hs
  exact le_of_mul_le_mul_left ((cut_comm h dp.le sep (O.U s)).trans (acc s hs)) (by positivity)

end Orbit
end BGT.Walks
