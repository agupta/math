module
public import GrowthGap.StageScale

/-! Quadratic contraction with a speed-dependent error floor. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

def tiny (D n : ℕ) := ((D:ℝ)^n)⁻¹
variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n m k : ℕ} {a b : ℝ}

namespace Sized
variable (h : Sized u D)
include h

theorem tiny_pos (n : ℕ) : 0 < tiny D n := by have := h.rdp; unfold tiny; positivity

theorem tiny_mono (e : m ≤ n) : tiny D n ≤ tiny D m :=
  inv_anti₀ (pow_pos h.rdp _) (pow_le_pow_right₀ h.rd1 e)

theorem tiny_pay (e : k+m ≤ n) : (D:ℝ)^k * tiny D n ≤ tiny D m := by
  have p := h.rdp
  unfold tiny
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_le_pow_right₀ h.rd1 e

theorem tiny_gap (e : m < n) (le : a ≤ D) : a*tiny D n ≤ tiny D m :=
  (mul_le_mul_of_nonneg_right le (h.tiny_pos n).le).trans (by
    simpa using h.tiny_pay (show 1+m ≤ n by omega))

end Sized

namespace MixedDetector
variable (M : MixedDetector S u D)

def eta (n : ℕ) := (M.a*(D:ℝ)^n)⁻¹

theorem eta_pos (n : ℕ) : 0 < M.eta n := by have := M.h.rdp; have := M.ap; unfold eta; positivity

theorem eta_eq (n : ℕ) : M.eta n = M.a⁻¹ * tiny D n := by
  rw [eta,mul_inv,tiny]

theorem eta_le (n : ℕ) : M.eta n ≤ tiny D n := by
  rw [M.eta_eq]
  exact mul_le_of_le_one_left (M.h.tiny_pos _).le (inv_le_one_of_one_le₀ M.a1)

theorem eta_mono (e : m ≤ n) : M.eta n ≤ M.eta m := by
  rw [M.eta_eq,M.eta_eq]
  exact mul_le_mul_of_nonneg_left (M.h.tiny_mono e) (inv_nonneg.mpr M.ap.le)

theorem eta_pay (e : k+m ≤ n) : (D:ℝ)^k * M.eta n ≤ M.eta m := by
  rw [M.eta_eq,M.eta_eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (M.h.tiny_pay e) (inv_nonneg.mpr M.ap.le)

theorem eta_gap (e : m < n) (le : a ≤ D) : a*M.eta n ≤ M.eta m :=
  (mul_le_mul_of_nonneg_right le (M.eta_pos n).le).trans (by
    simpa using M.eta_pay (show 1+m ≤ n by omega))

theorem eta_charge (e : k+m < n) (le : a ≤ D) :
    a*(M.eta n*(D:ℝ)^k) ≤ M.eta m := by
  rw [mul_comm (M.eta n),mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (M.eta_gap (m := k+m) e le) (by positivity)).trans
    (M.eta_pay le_rfl)

theorem eta_tiny (p : 0 < n) : M.eta n ≤ 1/100 := by
  apply (M.eta_le _).trans
  apply (M.h.tiny_mono p).trans
  have dp := M.h.rdp
  unfold tiny
  rw [pow_one]
  field_simp
  linarith only [M.h.rlarge]

theorem eta_sq (p : 0 < n) : M.eta n ^ 2 ≤ M.eta n / 100 := by
  linarith only [mul_le_mul_of_nonneg_right (M.eta_tiny p) (M.eta_pos n).le]

def rotationBound (i : ℕ) := ((2:ℝ)^(2^i))⁻¹/8 + M.eta 7500

theorem rotation_start : 1/100 ≤ M.rotationBound 0 := by
  simp only [rotationBound,pow_zero,pow_one]
  linarith only [M.eta_pos 7500]

theorem rotation_pos (i : ℕ) : 0 < M.rotationBound i :=
  add_pos (by positivity) (M.eta_pos _)

theorem rotation_step (i : ℕ) :
    2*M.rotationBound i^2 + M.eta 7900 ≤ M.rotationBound (i+1) := by
  have a := M.eta_sq (by decide : 0 < 7500)
  have b := M.eta_gap (by decide : 7500 < 7900)
    (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))
  rw [rotationBound,rotationBound,pow_succ (2:ℕ) i,pow_mul]
  conv_rhs => rw [← inv_pow]
  linarith only [a,b,sq_nonneg (((2:ℝ)^(2^i))⁻¹/8-M.eta 7500),
    sq_nonneg (((2:ℝ)^(2^i))⁻¹),M.eta_pos 7500]

theorem rotation_end (budget : u.peak D * D^7500 ≤ 2^(2^u.size)) :
    M.rotationBound u.size ≤ M.eta 7000 := by
  have e : M.a*(D:ℝ)^7500 ≤ (2:ℝ)^(2^u.size) :=
    (mul_le_mul_of_nonneg_right M.upper (by positivity)).trans
      (by exact_mod_cast budget)
  have t : ((2:ℝ)^(2^u.size))⁻¹ ≤ M.eta 7500 :=
    inv_anti₀ (mul_pos M.ap (pow_pos M.h.rdp _)) e
  have r := M.eta_gap (by decide : 7000 < 7500)
    (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))
  unfold rotationBound
  linarith only [t,r,M.eta_pos 7500]

end MixedDetector
end BGT.Gap
