module
public import GrowthGap.ShortStep
public import GrowthGap.RelativeFrame

/-! Scale separation for the quadratic logarithmic budget.
The smaller induction parameter has a full working radius which
fits inside a small power of the current alphabet scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

def bits (n : ℕ) := 10^100*n
def base (n : ℕ) := 2^bits n
def seed (n : ℕ) := 2^(10^97*n)
def rank (n : ℕ) := n/10^30
def child (n : ℕ) := 100*rank n
def radius (D : ℕ) := D^1000000000
def width (D : ℕ) := D^300000000
def restart (D : ℕ) := D^16000
def rounds (n : ℕ) := 1000000*(n+1)
def band (n : ℕ) := (seed n)^10
def low (D : ℕ) := D^200000
def high (D : ℕ) := D^200001
def hide (D : ℕ) := D^420000
def code (D : ℕ) := D^400000

def Safe (n : ℕ) : Prop :=
  ShortDiameter (radius (base n)) (width (base n)) (2^n) (n^2)

structure Scale (n D : ℕ) : Prop where
  big : 10^40 ≤ n
  exp : D = base n

variable {n D a i j : ℕ}
set_option exponentiation.threshold 1000000000

theorem base_pos (n : ℕ) : 0 < base n := by unfold base; positivity
theorem width_le (n : ℕ) : width (base n) ≤ radius (base n) :=
  Nat.pow_le_pow_right (base_pos n) (by decide)

namespace Scale
variable (h : Scale n D)
include h

theorem large : 4294967296 ≤ n := by have := h.big; omega
theorem np : 0 < n := by have := h.large; omega
theorem nt : 2 ≤ n := by have := h.large; omega
theorem npow (p : 0 < a) : n ≤ n^a :=
  (pow_one _).symm.le.trans (Nat.pow_le_pow_right h.np p)
theorem dp : 0 < D := h.exp.symm ▸ base_pos n
theorem bp : 0 < bits n := Nat.mul_pos (by decide) h.np
theorem dominates : n^100000 ≤ 2^n := (Gap.Frame.mk h.large rfl).dominates
theorem exp_seed : D = seed n ^ 1000 := by
  rw [h.exp,base,seed,← pow_mul,bits]
  congr 1
  ring

theorem small_seed (p : a ≤ 100000) : n^a ≤ seed n := by
  apply ((Nat.pow_le_pow_right h.np p).trans h.dominates).trans
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide))

theorem ns : n ≤ seed n := (h.npow (by decide : 0 < 1)).trans (h.small_seed (by decide))
theorem seed_big : 10^40 ≤ seed n := h.big.trans h.ns
theorem sp : 0 < seed n := h.np.trans_le h.ns
theorem sd (p : a ≤ 1000) : seed n^a ≤ D :=
  (Nat.pow_le_pow_right h.sp p).trans_eq h.exp_seed.symm
theorem nd : n ≤ D := h.ns.trans ((Nat.le_self_pow (by decide : 1 ≠ 0) _).trans (h.sd (by decide)))
theorem small (p : a ≤ 100000) : n^a ≤ D :=
  (Nat.pow_le_pow_right h.np p).trans (h.dominates.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_mul_of_pos_left n (by decide : 0 < 10^100))).trans_eq h.exp.symm))
theorem dlarge : 10^40 ≤ D := h.big.trans h.nd
theorem dt : 2 ≤ D := h.nt.trans h.nd
theorem pow (p : 0 < a) : D ≤ D^a :=
  (pow_one _).symm.le.trans (Nat.pow_le_pow_right h.dp p)
theorem two_pow : 2^n ≤ D := by
  rw [h.exp,base,bits]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide))
theorem sq_le : n^2 ≤ D := h.small (by decide)
theorem sq_seed : n^2 ≤ seed n := h.small_seed (by decide)

theorem rp : 0 < rank n := by have := h.big; unfold rank; omega
omit h in
theorem rn : rank n ≤ n := Nat.div_le_self _ _
theorem scale_bits : 10^41*n^2 ≤ bits n * rank n := by
  have b := h.big
  have lo : n ≤ 2*10^30*rank n := by unfold rank; omega
  unfold bits
  nlinarith only [Nat.mul_le_mul_right n lo, Nat.zero_le (n*rank n)]

theorem child_lt : child n < n := by
  unfold child rank
  have := h.big
  omega

theorem matrix_budget : 16*rank n^2 < child n^2 := by
  unfold child
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos h.rp _)

omit h in
theorem cyclic_budget : 2^(16*rank n) ≤ 2^child n := by
  unfold child
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))

theorem pair_budget : 2*radius (base (child n)) ≤ seed n := by
  rw [radius,base,← pow_mul,← pow_succ',seed,bits,child,rank]
  exact Nat.pow_le_pow_right (by decide) (by have := h.np; omega)

theorem power_budget : radius (base (child n))*2^child n ≤ seed n := by
  rw [radius,base,← pow_mul,← pow_add,seed,bits,child,rank]
  exact Nat.pow_le_pow_right (by decide) (by have := h.np; omega)

theorem tier_budget : 8^(n+1) ≤ seed n := by
  rw [show (8:ℕ) = 2^3 by decide,← pow_mul,seed]
  exact Nat.pow_le_pow_right (by decide) (by have := h.np; omega)

theorem multiplicity : (2^32)^rounds n ≤ seed n := by
  rw [← pow_mul,seed,rounds]
  exact Nat.pow_le_pow_right (by decide) (by have := h.np; omega)

theorem many : rounds n ≤ seed n := by
  apply le_trans _ h.sq_seed
  rw [rounds,sq]
  have := h.large
  nlinarith

theorem angle_budget : D^3000000 ≤ 2^(2^n) := by
  rw [h.exp,base,← pow_mul,bits]
  apply Nat.pow_le_pow_right (by decide)
  have z : 10^100*3000000 ≤ n^3 :=
    le_trans (by decide : 10^100*3000000 ≤ (10^40)^3) (Nat.pow_le_pow_left h.big _)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ z).trans (by
    rw [← pow_succ]; exact (Nat.pow_le_pow_right h.np (by decide)).trans h.dominates)

theorem radius_room (p : a ≤ 1000000000) : D^a ≤ radius D :=
  Nat.pow_le_pow_right h.dp p
theorem width_room (p : a ≤ 300000000) : D^a ≤ width D :=
  Nat.pow_le_pow_right h.dp p
theorem budget : width D*2^n*(n^2+1) ≤ radius D := by
  have b : n^2+1 ≤ D^2 := by have := h.sq_le; have := h.dt; nlinarith
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.two_pow) b).trans
  rw [width,← pow_succ,← pow_add]
  exact h.radius_room (by decide)
theorem box_budget : width D^2*(n+1) ≤ radius D := by
  have b : n+1 ≤ D^2 := by have := h.nd; have := h.dt; nlinarith
  apply (Nat.mul_le_mul_left _ b).trans
  rw [width,← pow_mul,← pow_add]
  exact h.radius_room (by decide)

theorem rdp : 0 < (D:ℝ) := Nat.cast_pos.mpr h.dp
theorem rd1 : 1 ≤ (D:ℝ) := by exact_mod_cast h.dp
theorem rnp : 0 < (n:ℝ) := Nat.cast_pos.mpr h.np
theorem rn1 : 1 ≤ (n:ℝ) := by exact_mod_cast h.np
theorem rbig : (10:ℝ)^40 ≤ D := by exact_mod_cast h.dlarge
theorem rlarge : 4294967296 ≤ (D:ℝ) := by exact_mod_cast h.large.trans h.nd
theorem rsmall (p : a ≤ 100000) : (n:ℝ)^a ≤ D := by exact_mod_cast h.small p

end Scale
end BGT.Gap.Squared
