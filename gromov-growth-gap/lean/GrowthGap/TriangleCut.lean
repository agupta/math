module
public import GrowthGap.WalkTrace
public import GrowthGap.SignalProjection

/-! A rank bound linear in the reciprocal of the scalar variance.
The trace test transfers the energy to the active increments even
when they have a different distribution from the steps of the walk. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R : Law G} {N k l d r : ℕ} {A δ ε η t : ℝ}

theorem Law.projected_lower (V : Law (ι → ℝ)) (lo : (r:ℝ)⁻¹ ≤ t)
    (exists_large : ∃ i, t < |V.cov_hermitian.eigenvalues i|) :
    (r:ℝ)⁻¹ ≤ V.avg (fun v => len (projection V.cov_hermitian t *ᵥ v)^2) := by
  let h := V.cov_hermitian
  let Q := projection h t
  obtain ⟨id,st⟩ : Q*Q = Q ∧ star Q = Q := projection_laws _ _
  have nn (i : ι) : 0 ≤ h.eigenvalues i := V.cov_positive.eigenvalues_nonneg i
  have high : (r:ℝ)⁻¹ ≤ trace (Q * V.cov) := by
    unfold Q
    rw [← trace_change h.eigenvectorUnitary,projection,change_mul,change_back,diag_change h]
    simp only [trace,diag_apply,mul_diagonal,cut,diagonal_apply_eq]
    obtain ⟨i,hi⟩ := exists_large
    refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (by split <;> norm_num) (nn j))
      (mem_univ i))
    rw [ite_eq_left hi,one_mul]
    exact (lo.trans hi.le).trans_eq (abs_of_nonneg (nn i))
  rw [V.trace_cov] at high
  simp_rw [proj_form id st] at high
  exact high

namespace Orbit
variable (O : Orbit P ι N A δ)

theorem triangle_active (dom : R.Dominated P) (kp : 0 < k) (hl : 2*k ≤ N)
    (hr : 0 < r) (lo : (r:ℝ)⁻¹ ≤ t) (hi : t ≤ 2*(r:ℝ)⁻¹)
    (signal : ¬ (O.marks R k).Flat (1000/(r:ℝ))) :
    let V := O.triangle R (2*k)
    (r:ℝ)⁻¹ ≤ R.avg (fun s => len (projection V.cov_hermitian t *ᵥ O.b s)^2) := by
  let V := O.triangle R (2*k)
  let h := V.cov_hermitian
  let Q := projection h t
  have rp : 0 < (r:ℝ) := by positivity
  have lp : 0 < 2*k := by omega
  have large : ∃ i, t < |h.eigenvalues i| := by
    by_contra fail
    have e : Q = 0 := by
      have c : cut h.eigenvalues t = 0 := by
        ext i j
        simp [cut,Matrix.diagonal_apply,show ¬ t < |h.eigenvalues i| from fun ht => fail ⟨i,ht⟩]
      unfold Q projection
      rw [c]
      simp [back]
    apply signal
    intro v
    have b := cut_charge h rp ((by positivity : 0 ≤ (r:ℝ)⁻¹).trans lo) hi
      (O.triangle_mass dom lp) v
    change (r:ℝ)*(v ⬝ᵥ V.cov *ᵥ v) ≤ (r:ℝ)^2*len (Q *ᵥ v)^2 + _ at b
    rw [e,zero_mulVec,len_zero,V.cov_form] at b
    have a := O.triangle_lower R kp (f := fun w => (v ⬝ᵥ w)^2) (by simp) (fun _ => sq_nonneg _)
    change _ ≤ 8*V.avg _ at a
    simp_rw [dotProduct_comm _ v]
    rw [div_mul_eq_mul_div,le_div_iff₀ rp]
    linarith only [b,mul_le_mul_of_nonneg_left a rp.le,sq_nonneg (len v)]
  apply (V.projected_lower lo large).trans
  exact O.triangle_le dom lp (by omega) (f := fun v => len (Q *ᵥ v)^2)
    (by simp) (fun _ => sq_nonneg _) (P.le fun s _ => V.projected_maximal t (O.act s))

def triangleErr (R : Law G) (l : ℕ) (s : G) : ℝ :=
  mass (O.U s*(O.triangle R l).cov - (O.triangle R l).cov*O.U s)

/-- The parameter d controls the coarser estimates used by the
walk decoder. The actual rank is at most r. -/
theorem triangle_fine (dom : R.Dominated P) (kp : 0 < k) (hl : 2*k ≤ N)
    (hr : 0 < r) (rd : 2*r ≤ d)
    (signal : ¬ (O.marks R k).Flat (1000/(r:ℝ))) (ep : 0 ≤ ε)
    (tol : ∀ s ∈ P.dom, O.triangleErr R (2*k) s ≤ ((2*(r:ℝ)^3)⁻¹)^2 * ε^2)
    (acc : ∀ s ∈ R.dom, O.triangleErr R (2*k) s ≤ ((2*(r:ℝ)^3)⁻¹)^2 * η^2) :
    ∃ Z : Fine O R d ε η, Z.Q.rank ≤ r := by
  let V := O.triangle R (2*k)
  let h := V.cov_hermitian
  have lp : 0 < 2*k := by omega
  have en := O.triangle_energy dom lp
  have m : mass V.cov ≤ 1 := O.triangle_mass dom lp
  have b : ∑ i, h.eigenvalues i ^ 2 ≤ ((1:ℕ):ℝ) := by rw [spectral_mass,Nat.cast_one]; exact m
  obtain ⟨t,lo,hi,sep⟩ := gap _ 1 r (by decide) hr b
  rw [Nat.cast_one,mul_one] at hi
  simp only [Nat.cast_one,mul_one] at sep
  have hp : 0 < (r:ℝ)⁻¹ := by positivity
  have dp : 0 < (2*(r:ℝ)^3)⁻¹ := by positivity
  have ht := le_trans (le_add_of_nonneg_right dp.le) hi
  have hd : 0 < d := by omega
  have db : (d:ℝ)⁻¹ ≤ t :=
    (inv_anti₀ (by positivity : 0 < (r:ℝ))
      (by exact_mod_cast show r ≤ d by omega)).trans lo
  let f := fun s => len (projection h t *ᵥ O.b s)^2
  have act : (r:ℝ)⁻¹ ≤ R.avg f := O.triangle_active dom kp hl hr lo ht signal
  have mix := dom.bound f (fun _ => sq_nonneg _)
  have size : 2*(r:ℝ) ≤ (d:ℝ)^2 :=
    (show 2*(r:ℝ) ≤ (d:ℝ) by exact_mod_cast rd).trans
      (le_self_pow₀ (by exact_mod_cast hd) (by decide))
  have p := (inv_le_iff_one_le_mul₀ (by positivity : 0 < (r:ℝ))).mp act
  have e1 : 1 ≤ (d:ℝ)^2*P.avg f := by
    linarith only [p,mul_le_mul_of_nonneg_left mix (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_right size (P.ge fun _ _ => sq_nonneg _ : 0 ≤ P.avg f)]
  have e2 : 1 ≤ (d:ℝ)^2*R.avg f := by
    linarith only [p,mul_le_mul_of_nonneg_right size (hp.le.trans act)]
  have total (s) (hs : s ∈ P.dom) : mass (O.U s*projection h t - projection h t*O.U s) ≤ ε^2 :=
    le_of_mul_le_mul_left ((cut_comm h dp.le sep (O.U s)).trans (tol s hs)) (by positivity)
  obtain ⟨B,fac,_⟩ := projection_factor h hp lo
  refine ⟨⟨⟨projection h t,(projection_laws h t).1,(projection_laws h t).2,
    cut_rank h hd db m,?_,ep,fun s hs => op_of_mass (total s hs),e1⟩,
    projection_mass h hd db m,total,?_,e2⟩,V.cov_rank en hr lo⟩
  · intro v
    rw [fac,← mulVec_mulVec]
    exact O.valid_triangle dom hl _
  intro s hs
  exact le_of_mul_le_mul_left ((cut_comm h dp.le sep (O.U s)).trans (acc s hs)) (by positivity)

end Orbit
end BGT.Walks
