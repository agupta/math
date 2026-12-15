module
public import GrowthGap.SquareRounds
public import GrowthGap.SignalDetector

/-! A constant number of bands for the mixed walk. Keeping the
active fraction bounded below allows the same linear rank estimate
as in the first, uniform walk. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 1000000000

def endIndex (n : ℕ) := bits n * 1000000
def ceiling (D : ℕ) := D^1000000
def trials (D : ℕ) := (ceiling D)^5
def window (D : ℕ) := (ceiling D)^8
def shareRate : ℝ := 1/10^10

variable {n D i k V : ℕ}

namespace Scale
variable (h : Scale n D)
include h

theorem reg_one : 1 ≤ regularizer D := one_le_pow₀ h.rd1
theorem tol_pos : 0 < tolerance D := by have := h.rdp; unfold tolerance; positivity
theorem tol_one : tolerance D ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.rd1)
theorem prec_pos (i : ℕ) : 0 < precision D i := by
  have := speed_pos i
  have := h.rdp
  unfold precision
  positivity

theorem max_eq : ceiling D = 2^(endIndex n) := by
  rw [ceiling,h.exp,base,← pow_mul]; rfl

theorem max_real : (ceiling D:ℝ) = speed (endIndex n) := by
  rw [h.max_eq,Nat.cast_pow,Nat.cast_ofNat,speed]

theorem max_pow (le : k ≤ 1000000) : D^k ≤ ceiling D := Nat.pow_le_pow_right h.dp le
theorem max_le : D ≤ ceiling D := h.pow (by decide)
theorem max_pos : 0 < ceiling D := h.dp.trans_le h.max_le
theorem window_pos : 0 < window D := pow_pos h.max_pos _
theorem max_window : ceiling D ≤ window D :=
  (pow_one _).symm.le.trans (Nat.pow_le_pow_right h.max_pos (by decide))
theorem speed_bound (hi : i ≤ endIndex n) : 2^i ≤ ceiling D := by
  rw [h.max_eq]
  exact Nat.pow_le_pow_right (by decide) hi

theorem speed_real (hi : i ≤ endIndex n) : speed i ≤ (ceiling D:ℝ) :=
  (speed_mono hi).trans_eq h.max_real.symm

theorem slow_rate : (1+shareRate)^endIndex n * (3*tolerance D) < 1/16 := by
  have dp := h.rdp
  have t : ((1000000:ℕ):ℝ)*shareRate ≤ 1/2 := by norm_num [shareRate]
  have b : (1+shareRate)^endIndex n ≤ (D:ℝ) := by
    rw [endIndex,mul_comm, pow_mul,h.exp,base,Nat.cast_pow,Nat.cast_ofNat]
    have p : 0 ≤ shareRate := by norm_num [shareRate]
    exact pow_le_pow_left₀ (by positivity) (slow_power p t) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (mul_nonneg (by norm_num) h.tol_pos.le))
  rw [tolerance]
  field_simp
  have a := pow_le_pow_right₀ h.rd1 (by decide : 1 ≤ 9)
  rw [pow_one] at a
  linarith only [a,h.rlarge]

theorem tol_rate : 2*tolerance D ≤ shareRate := by
  have dp := h.rdp
  unfold tolerance shareRate
  field_simp
  have b := pow_le_pow_right₀ h.rd1 (by decide : 1 ≤ 10)
  rw [pow_one] at b
  linarith only [b,h.rbig]

theorem precise (i : ℕ) : 32 ≤ shareRate*regularizer D*(speed i*precision D i)^2 := by
  have dp := h.rdp
  have sp := speed_pos i
  unfold shareRate regularizer precision
  field_simp
  exact le_trans (b := (D:ℝ)) (by linarith only [h.rbig])
    ((pow_one _).symm.le.trans (pow_le_pow_right₀ h.rd1 (by decide)))

theorem enough_steps :
    2*(regularizer D*(speed (endIndex n)^2+1)) ≤ (trials D:ℝ)*tolerance D := by
  let a := (ceiling D:ℝ)
  have dp := h.rdp
  have le : (D:ℝ) ≤ a := Nat.cast_le.mpr h.max_le
  have al : 4294967296 ≤ a := h.rlarge.trans le
  have p : 0 < a := by linarith only [al]
  have r : regularizer D ≤ a := by
    unfold regularizer a
    exact_mod_cast h.max_pow (by decide : 200000 ≤ 1000000)
  rw [← h.max_real,trials,Nat.cast_pow,tolerance,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have l : (D:ℝ)^10 ≤ a := by unfold a; exact_mod_cast h.max_pow (by decide : 10 ≤ 1000000)
  change 2*(regularizer D*(a^2+1))*(D:ℝ)^10 ≤ a^5
  calc
    _ ≤ 2*(a*(a^2*2))*a := by gcongr; nlinarith only [al]
    _ = 4*a^4 := by ring
    _ ≤ _ := by rw [pow_succ' a 4]; gcongr; linarith only [al]

theorem initial_cost (lo : low D ≤ V) :
    4*regularizer D*D*((D^2:ℕ):ℝ)^2 ≤ tolerance D*(V:ℝ)^2 := by
  have dp := h.rdp
  rw [regularizer,Nat.cast_pow,tolerance,le_inv_mul_iff₀ (pow_pos dp _)]
  have v : (D:ℝ)^200000 ≤ V := by exact_mod_cast lo
  calc
    _ ≤ (D:ℝ)^10 * (D * D^200000 * D * ((D:ℝ)^2)^2) := by gcongr; linarith only [h.rlarge]
    _ = (D:ℝ)^200016 := by ring
    _ ≤ ((D:ℝ)^200000)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ h.rd1 (by decide)
    _ ≤ _ := by gcongr

theorem cutoff_room (hi : V ≤ high D) : 2*V+trials D ≤ window D := by
  have a := h.dlarge
  have d := h.max_le
  have p := h.max_pos
  have v : V ≤ ceiling D := hi.trans (h.max_pow (by decide))
  have z : ceiling D ≤ trials D := Nat.le_self_pow (by decide : 5 ≠ 0) _
  calc
    _ ≤ 3*trials D := by omega
    _ ≤ ceiling D * trials D := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [trials,← pow_succ',window]; exact Nat.pow_le_pow_right p (by decide)

theorem block_pos (i : ℕ) : 0 < blockSize D i := by
  have := h.dp
  unfold blockSize
  positivity

theorem block_room (hi : i ≤ endIndex n) :
    blockSize D i*D^1000 ≤ window D := by
  calc
    _ ≤ (ceiling D * ceiling D)^2*ceiling D :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (h.speed_bound hi)
        (h.max_pow (by decide))) _) (h.max_pow (by decide))
    _ ≤ _ := by
      rw [← sq,← pow_mul,← pow_succ,window]
      exact Nat.pow_le_pow_right h.max_pos (by decide)

theorem block_twice (hi : i ≤ endIndex n) : 2*blockSize D i ≤ window D := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (h.dt.trans (h.pow (by decide)))).trans (h.block_room hi)

theorem far_speed : 100*hide D ≤ ceiling D := by
  apply (Nat.mul_le_mul_right _ (by have := h.dlarge; omega : 100 ≤ D)).trans
  rw [hide,← pow_succ']
  exact h.max_pow (by decide)

end Scale
end BGT.Gap.Squared
