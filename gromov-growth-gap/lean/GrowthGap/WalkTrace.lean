module
public import GrowthGap.WalkTriangle
public import Mathlib.Analysis.Matrix.PosDef

/-! Spectral cuts of a second moment. Trace controls rank linearly.
A cut above a threshold maximizes the projected energy among orthogonal
projections of the same trace. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M Q W : Matrix ι ι ℝ}

namespace Law
variable (V : Law (ι → ℝ))

omit [DecidableEq ι] in
theorem cov_trace : trace V.cov = V.avg (fun v => len v ^ 2) := by
  simp only [trace,diag_apply,cov_apply,← dot_self,dotProduct,V.sum]

omit [DecidableEq ι] in
theorem cov_positive : V.cov.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg V.cov_hermitian fun x => ?_
  rw [star_trivial,V.cov_form]
  exact V.ge fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem trace_cov (M : Matrix ι ι ℝ) :
    trace (M * V.cov) = V.avg (fun v => v ⬝ᵥ M *ᵥ v) := by
  rw [← V.pairing_cov]
  have e (i j) : V.cov j i = V.cov i j := V.congr fun _ _ => mul_comm _ _
  simp only [trace,diag_apply,Matrix.mul_apply,pairing]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (M i j * ·) (e i j)

theorem cov_rank (en : V.avg (fun v => len v ^ 2) ≤ 1) {r : ℕ} (hr : 0 < r)
    {t : ℝ} (lo : (r:ℝ)⁻¹ ≤ t) :
    (projection V.cov_hermitian t).rank ≤ r := by
  let h := V.cov_hermitian
  let S := univ.filter (fun i => t < |h.eigenvalues i|)
  have nn (i : ι) : 0 ≤ h.eigenvalues i := V.cov_positive.eigenvalues_nonneg i
  have sm : (S.card:ℝ)*(r:ℝ)⁻¹ ≤ 1 := by
    calc
      _ = ∑ _ ∈ S, (r:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, h.eigenvalues i := sum_le_sum fun i hi =>
        (lo.trans (mem_filter.mp hi).2.le).trans_eq (abs_of_nonneg (nn i))
      _ ≤ ∑ i, h.eigenvalues i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
      _ = trace V.cov := by simpa using h.trace_eq_sum_eigenvalues.symm
      _ ≤ 1 := V.cov_trace.le.trans en
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < (r:ℝ)),one_mul] at sm
  have card : S.card ≤ r := by exact_mod_cast sm
  refine le_trans ?_ card
  apply (rank_mul_le_left _ _).trans
  apply (rank_mul_le_right _ _).trans
  rw [cut,rank_diagonal]
  simp [S,Fintype.card_subtype]

end Law

omit [DecidableEq ι] in
theorem proj_diag (id : W*W = W) (st : star W = W) (i : ι) :
    0 ≤ W i i ∧ W i i ≤ 1 := by
  have a : ∑ j, W i j ^ 2 = W i i := by
    have e := congrArg (fun M => M i i) (show W*star W = W by rw [st,id])
    simpa [sq,Matrix.mul_apply,Matrix.star_eq_conjTranspose] using e
  have b : W i i^2 ≤ W i i := (single_le_sum (f := fun j => W i j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq a
  exact ⟨(sq_nonneg _).trans b,by nlinarith only [b,sq_nonneg (W i i-1)]⟩

theorem trace_change (U : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    trace (change U M) = trace M := by
  unfold change
  rw [trace_mul_cycle,U.property.2,one_mul]

theorem cut_maximal (h : M.IsHermitian) (nn : ∀ i, 0 ≤ h.eigenvalues i) (t : ℝ)
    (id : W*W = W) (st : star W = W) (eq : trace W = trace (projection h t)) :
    trace (W * M) ≤ trace (projection h t * M) := by
  let U := h.eigenvectorUnitary
  let V := change U W
  let Z := cut h.eigenvalues t
  have a : V*V = V := by unfold V; rw [← change_mul,id]
  have b : star V = V := by simp only [V,change,star_mul,star_star,st,Matrix.mul_assoc]
  have same : trace V = trace Z := by
    rw [show trace V = trace W from trace_change _ _,eq,
      ← trace_change U (projection h t),projection,change_back]
  have each (i) : V i i * h.eigenvalues i - t*V i i ≤ Z i i*h.eigenvalues i - t*Z i i := by
    obtain ⟨lo,hi⟩ := proj_diag a b i
    simp only [Z,cut,diagonal_apply_eq,abs_of_nonneg (nn i)]
    split
    · rename_i ht
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr ht.le)]
    rename_i ht
    linarith only [mul_nonneg lo (sub_nonneg.mpr (le_of_not_gt ht))]
  have e := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at e
  change _ - t*trace V ≤ _ - t*trace Z at e
  rw [same,sub_le_sub_iff_right] at e
  rw [← trace_change U (W*M),← trace_change U (projection h t*M)]
  simp only [U,projection,change_mul,change_back,diag_change h,trace,diag_apply,mul_diagonal]
  exact e

theorem shift_right_inverse (σ : Equiv.Perm ι) :
    shift σ * star (shift σ) = 1 := by
  ext i j
  obtain ⟨i,rfl⟩ := σ.surjective i
  rw [Matrix.mul_apply,sum_eq_single i]
  · simp [shift,Matrix.one_apply,eq_comm]
  · intro j _ hj
    simp [shift,hj.symm]
  simp

omit [DecidableEq ι] in
theorem proj_form (id : Q*Q = Q) (st : star Q = Q) (v : ι → ℝ) :
    v ⬝ᵥ Q *ᵥ v = len (Q *ᵥ v)^2 := by
  have tr : Qᵀ = Q := by simpa [Matrix.star_eq_conjTranspose] using st
  rw [← dot_self,dotProduct_mulVec (Q *ᵥ v),← mulVec_transpose,tr,mulVec_mulVec,id,dotProduct_comm]

theorem Law.projected_maximal (V : Law (ι → ℝ)) (t : ℝ) (σ : Equiv.Perm ι) :
    let Q := projection V.cov_hermitian t
    V.avg (fun v => len (Q *ᵥ (shift σ *ᵥ v))^2) ≤ V.avg (fun v => len (Q *ᵥ v)^2) := by
  let Q := projection V.cov_hermitian t
  let U := shift σ
  have inv : U * star U = 1 := shift_right_inverse _
  obtain ⟨id,st⟩ : Q*Q = Q ∧ star Q = Q := projection_laws _ _
  have eq : trace (star U * Q * U) = trace Q := by rw [trace_mul_cycle,inv,one_mul]
  have a : (star U * Q * U) * (star U * Q * U) = star U * Q * U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U),inv,one_mul,← Matrix.mul_assoc Q Q,id]
  have b : star (star U * Q * U) = star U * Q * U := by
    simp only [star_mul,star_star,st,Matrix.mul_assoc]
  have e := cut_maximal V.cov_hermitian V.cov_positive.eigenvalues_nonneg t a b eq
  rw [V.trace_cov,V.trace_cov] at e
  have r (v : ι → ℝ) : v ⬝ᵥ (star U * Q * U) *ᵥ v = len (Q *ᵥ U *ᵥ v)^2 := by
    rw [← mulVec_mulVec,← mulVec_mulVec,← proj_form id st,dotProduct_mulVec v,
      ← mulVec_transpose]
    simp [Matrix.star_eq_conjTranspose]
  change _ ≤ V.avg (fun v => v ⬝ᵥ Q *ᵥ v) at e
  simp_rw [r,proj_form id st] at e
  exact e

end BGT.Walks
