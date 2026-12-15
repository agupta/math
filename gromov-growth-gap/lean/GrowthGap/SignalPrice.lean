module
public import GrowthGap.SignalScale

/-! Numerical comparison of the information cost with the correlation
at the chosen scale. All estimates in this file are scalar. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Real Walks

variable {u D j k i : ℕ}

theorem mixed_gain {x j k A δ e : ℝ} (hi : 4294967296 ≤ x)
    (jp : 1 ≤ j) (kp : 1 ≤ k) (p : 0 ≤ δ)
    (share : (x^10)⁻¹ ≤ 32*e) (drift : j*sqrt k*δ ≤ (x^12)⁻¹)
    (width : A ≤ sqrt k*(x^12)⁻¹) :
    k/(x^12) ≤ k*(e - 2*δ - 2*sqrt k*δ) - 2*sqrt k*(j*k*δ + A) := by
  have xp : 0 < x := by linarith
  have kp' : 0 < k := by linarith
  have r : 1 ≤ sqrt k := by simpa using sqrt_le_sqrt kp
  have a : sqrt k*δ ≤ (x^12)⁻¹ := by
    rw [mul_assoc] at drift
    exact (le_mul_of_one_le_left (by positivity) jp).trans drift
  have b : δ ≤ (x^12)⁻¹ := (le_mul_of_one_le_left p r).trans a
  have c : sqrt k*A ≤ k*(x^12)⁻¹ := by
    have d := mul_le_mul_of_nonneg_left width (sqrt_nonneg k)
    rwa [← mul_assoc,← sq,sq_sqrt kp'.le] at d
  have lo : 9*(x^12)⁻¹ ≤ e := by
    have l : 32*(9*(x^12)⁻¹) ≤ (x^10)⁻¹ := by field_simp; nlinarith
    linarith only [share,l]
  rw [div_eq_mul_inv]
  linarith only [c,mul_le_mul_of_nonneg_left lo kp'.le,
    mul_le_mul_of_nonneg_left a kp'.le,mul_le_mul_of_nonneg_left b kp'.le,
    mul_le_mul_of_nonneg_left drift kp'.le]

theorem mixed_price {x j k E : ℝ} (hi : 4294967296 ≤ x) (jp : 1 ≤ j)
    (big : x^121 ≤ j) (kp : 0 < k) (low : j*E ≤ 2*x^12) :
    let θ := x^30/(j*k)
    E + θ^2*(2*k*(x^100)⁻¹)*(50*(k+j*k)) +
      θ^2*(904*k^2) + 12000000*θ^4*k^2*(j*k)^2 < θ*(k/x^12) := by
  intro θ
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have j1 : 0 < j := by linarith
  have gain : j*(θ*(k/x^12)) = x^18 := by unfold θ; field_simp
  have a : j*(θ^2*(2*k*(x^100)⁻¹)*(50*(k+j*k))) ≤ 1 := by
    have t : 200 ≤ x^40 := (by linarith : 200 ≤ x).trans
      ((pow_one _).symm.le.trans (pow_le_pow_right₀ x1 (by decide)))
    unfold θ
    field_simp
    linarith only [mul_le_mul_of_nonneg_right t j1.le,jp]
  have b : j*(θ^2*(904*k^2)) ≤ 1 := by
    have t : 904*x^60 ≤ j := by
      calc
        _ ≤ x*x^60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by rw [← pow_succ']; exact (pow_le_pow_right₀ x1 (by decide : 61 ≤ 121)).trans big
    unfold θ
    field_simp
    linarith only [t]
  have c : j*(12000000*θ^4*k^2*(j*k)^2) ≤ 1 := by
    unfold θ
    field_simp
    linarith only [big,mul_le_mul_of_nonneg_right (by linarith : 12000000 ≤ x)
      (show 0 ≤ x^120 by positivity)]
  have strict : 2*x^12+3 < x^18 := by
    have p : 1 ≤ x^12 := one_le_pow₀ x1
    have t : 6 ≤ x^6 := (by linarith : 6 ≤ x).trans
      ((pow_one _).symm.le.trans (pow_le_pow_right₀ x1 (by decide)))
    linarith only [p,mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ x^12)]
  apply lt_of_mul_lt_mul_left _ j1.le
  linarith only [gain,a,b,c,strict,low]

set_option exponentiation.threshold 300000

namespace Frame
variable (h : Frame u D)
include h

omit h in
theorem block_root (i : ℕ) : sqrt (blockSize D i:ℝ) = speed i*(D:ℝ)^10000 := by
  have := speed_pos i
  rw [blockReal,sqrt_sq (by positivity)]

theorem drift_price (hj : j < D^501) (i : ℕ) :
    (j:ℝ)*sqrt (blockSize D i:ℝ)*precision D i ≤ ((u:ℝ)^12)⁻¹ := by
  have up := h.rup
  have dp := h.rdp
  have sp := speed_pos i
  have jr : (j:ℝ) ≤ (D:ℝ)^501 := by exact_mod_cast hj.le
  rw [block_root,precision]
  field_simp
  calc
    _ ≤ (D:ℝ)^501*D := by gcongr; exact h.rsmall (by decide)
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem width_price (i : ℕ) :
    D*speed i ≤ sqrt (blockSize D i:ℝ)*((u:ℝ)^12)⁻¹ := by
  have up := h.rup
  have sp := speed_pos i
  rw [block_root]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := by gcongr; exact h.rsmall (by decide)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem block_big (i : ℕ) : ((D:ℝ)*speed i)^2 ≤ (blockSize D i:ℝ) := by
  have := speed_pos i
  rw [blockReal,mul_comm (D:ℝ)]
  gcongr
  exact (pow_one _).symm.le.trans (pow_le_pow_right₀ h.rd1 (by decide))

end Frame
end BGT.Gap
