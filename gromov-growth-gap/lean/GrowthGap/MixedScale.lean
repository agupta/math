module
public import GrowthGap.MixedBalance

/-! Scale bookkeeping for the regularized walk and its entropy test. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise

set_option exponentiation.threshold 300000

def lastIndex (u : ℕ) := bits u * u^8
def maxSpeed (u D : ℕ) := D^(u^8)
def steps (u D : ℕ) := (maxSpeed u D)^5
def walkRadius (u D : ℕ) := (maxSpeed u D)^8
def rate (u : ℕ) := ((u:ℝ)^10)⁻¹
def regularizer (D : ℕ) := (D:ℝ)^200000
def tolerance (D : ℕ) := ((D:ℝ)^10)⁻¹
def precision (D i : ℕ) := (speed i * (D:ℝ)^90000)⁻¹
def blockSize (D i : ℕ) := (2^i*D^10000)^2

variable {u D n i k : ℕ}

theorem blockReal (D i : ℕ) : (blockSize D i:ℝ) = (speed i * (D:ℝ)^10000)^2 := by
  simp only [blockSize,speed,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]

theorem slow_power {x : ℝ} (p : 0 ≤ x) (h : (n:ℝ)*x ≤ 1/2) : (1+x)^n ≤ 2 := by
  by_cases np : n = 0
  · subst n; norm_num
  have t := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by
    have b : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero np
    nlinarith) n
  have a : (1:ℝ)/2 ≤ (1+-x)^n := by linarith
  have m : (1+x)*(1+-x) ≤ 1 := by nlinarith [sq_nonneg x]
  have z : 0 ≤ (1+x)*(1+-x) := by
    have b : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    exact mul_nonneg (by positivity) (by nlinarith)
  have v := pow_le_pow_left₀ z m n
  rw [mul_pow,one_pow] at v
  linarith only [v,mul_le_mul_of_nonneg_left a (show 0 ≤ (1+x)^n by positivity)]

namespace Frame
variable (h : Frame u D)
include h

theorem rbig : 4294967296 ≤ (u:ℝ) := by exact_mod_cast h.big
theorem rlarge : 4294967296 ≤ (D:ℝ) := by exact_mod_cast h.large
theorem rup : 0 < (u:ℝ) := Nat.cast_pos.mpr h.up
theorem rdp : 0 < (D:ℝ) := Nat.cast_pos.mpr h.dp
theorem ru1 : 1 ≤ (u:ℝ) := by linarith only [h.rbig]
theorem rd1 : 1 ≤ (D:ℝ) := by linarith only [h.rlarge]
theorem rud : (u:ℝ) ≤ D := by exact_mod_cast h.ud
theorem rsmall {a : ℕ} (le : a ≤ 100000) : (u:ℝ)^a ≤ D := by exact_mod_cast h.small le
theorem rate_pos : 0 < rate u := by have := h.rup; unfold rate; positivity
theorem reg_one : 1 ≤ regularizer D := one_le_pow₀ h.rd1
theorem tol_pos : 0 < tolerance D := by have := h.rdp; unfold tolerance; positivity
theorem tol_one : tolerance D ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.rd1)
theorem prec_pos (i : ℕ) : 0 < precision D i := by
  have := speed_pos i
  have := h.rdp
  unfold precision
  positivity

theorem max_eq : maxSpeed u D = 2^(lastIndex u) := by rw [maxSpeed,h.exp,← pow_mul]; rfl

theorem max_real : (maxSpeed u D:ℝ) = speed (lastIndex u) := by
  rw [h.max_eq,Nat.cast_pow,Nat.cast_ofNat,speed]

theorem max_pow (le : k ≤ 1000000) : D^k ≤ maxSpeed u D :=
  Nat.pow_le_pow_right h.dp ((le.trans (by have := h.big; omega : 1000000 ≤ u)).trans
    (h.u_pow (by decide)))

theorem max_le : D ≤ maxSpeed u D := by simpa using h.max_pow (by decide : 1 ≤ 1000000)
theorem max_pos : 0 < maxSpeed u D := h.dp.trans_le h.max_le
theorem walkRadius_pos : 0 < walkRadius u D := pow_pos h.max_pos _
theorem speed_bound (hi : i ≤ lastIndex u) : 2^i ≤ maxSpeed u D := by
  rw [h.max_eq]
  exact Nat.pow_le_pow_right (by decide) hi

theorem speed_real (hi : i ≤ lastIndex u) : speed i ≤ (maxSpeed u D:ℝ) :=
  (speed_mono hi).trans_eq h.max_real.symm

theorem slow_rate : (1+rate u)^lastIndex u * (3*tolerance D) < 1/16 := by
  have up := h.rup
  have dp := h.rdp
  have t : ((u^8:ℕ):ℝ)*rate u ≤ 1/2 := by
    rw [Nat.cast_pow,rate]
    field_simp
    nlinarith only [h.rbig]
  have b : (1+rate u)^lastIndex u ≤ (D:ℝ) := by
    rw [lastIndex,mul_comm, pow_mul,h.exp,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by have := h.rate_pos; positivity) (slow_power h.rate_pos.le t) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (mul_nonneg (by norm_num) h.tol_pos.le))
  rw [tolerance]
  field_simp
  have a := pow_le_pow_right₀ h.rd1 (by decide : 1 ≤ 9)
  rw [pow_one] at a
  linarith only [a,h.rlarge]

theorem tol_rate : 2*tolerance D ≤ rate u := by
  have up := h.rup
  have dp := h.rdp
  unfold tolerance rate
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) (h.rsmall (by decide))
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem precise (i : ℕ) : 32 ≤ rate u*regularizer D*(speed i*precision D i)^2 := by
  have up := h.rup
  have dp := h.rdp
  have sp := speed_pos i
  unfold rate regularizer precision
  field_simp
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) (h.rsmall (by decide))
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem enough_steps :
    2*(regularizer D*(speed (lastIndex u)^2+1)) ≤ (steps u D:ℝ)*tolerance D := by
  let a := (maxSpeed u D:ℝ)
  have dp := h.rdp
  have le : (D:ℝ) ≤ a := Nat.cast_le.mpr h.max_le
  have al : 4294967296 ≤ a := h.rlarge.trans le
  have p : 0 < a := by linarith only [al]
  have r : regularizer D ≤ a := by
    unfold regularizer a
    exact_mod_cast h.max_pow (by decide : 200000 ≤ 1000000)
  rw [← h.max_real,steps,Nat.cast_pow,tolerance,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have l : (D:ℝ)^10 ≤ a := by unfold a; exact_mod_cast h.max_pow (by decide : 10 ≤ 1000000)
  change 2*(regularizer D*(a^2+1))*(D:ℝ)^10 ≤ a^5
  calc
    _ ≤ 2*(a*(a^2*2))*a := by gcongr; nlinarith only [al]
    _ = 4*a^4 := by ring
    _ ≤ _ := by rw [pow_succ' a 4]; gcongr; linarith only [al]

theorem initial_cost {V : ℕ} (lo : D^u ≤ V) :
    4*regularizer D*growth u*((D^2:ℕ):ℝ)^2 ≤ tolerance D*(V:ℝ)^2 := by
  have dp := h.rdp
  rw [regularizer,Nat.cast_pow,tolerance,le_inv_mul_iff₀ (pow_pos dp _)]
  have e := h.growth_le
  have a := h.large
  have b := h.big
  have v : (D:ℝ)^u ≤ V := by exact_mod_cast lo
  calc
    _ ≤ (D:ℝ)^10 * (D * D^200000 * D * ((D:ℝ)^2)^2) := by gcongr; exact_mod_cast (show 4 ≤ D by omega)
    _ = (D:ℝ)^200016 := by ring
    _ ≤ ((D:ℝ)^u)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ h.rd1 (by omega)
    _ ≤ _ := by gcongr

end Frame
end BGT.Gap
