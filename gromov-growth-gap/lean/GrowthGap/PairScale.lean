module
public import GrowthGap.PairVariance

/-! Scale for a paired move and room in all the local actions.
The walk cap is approximately the square of the selected speed divided
by the fourth power of the digit size, with a minimum of one step. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n j : ℕ}

def pairRadius (u : Plan) (D : ℕ) := (u.peak D)^3
def pathRadius (u : Plan) (D n : ℕ) := 2*pairRadius u D*n

namespace Sized
variable (h : Sized u D)
include h

theorem pair_inside : pairRadius u D ≤ digitRadius u D :=
  Nat.pow_le_pow_right h.max_pos (by decide)

theorem path_inside (le : n ≤ D^270) : pathRadius u D n ≤ digitRadius u D := by
  have t := (Nat.mul_le_mul h.dt le).trans
    ((pow_succ' _ 270).symm.le.trans (h.max_pow (by decide)))
  rw [pathRadius,mul_comm 2,mul_assoc]
  exact (Nat.mul_le_mul_left _ t).trans_eq (pow_succ _ 3).symm

theorem stretch : u.peak D*digitRadius u D ≤ u.window D := by
  rw [digitRadius,← pow_succ']
  exact Nat.pow_le_pow_right h.max_pos (by decide : 5 ≤ 8)

theorem digits_pos : 0 < digitRadius u D := pow_pos h.max_pos _

end Sized

namespace MixedDetector
variable (M : MixedDetector S u D)

def cap := max 1 (((2^M.i:ℕ)^2)/D^4)
def pairs := M.R.law.couple (ambient M.s) M.i M.cap

theorem cap_pos : 0 < M.cap := Nat.le_max_left _ _

theorem speed_eq : M.a = ((2^M.i:ℕ):ℝ) := by simp [a,speed]

theorem cap_max : M.cap ≤ (u.peak D)^2 := by
  apply max_le (Nat.one_le_pow _ _ M.h.max_pos)
  exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left (M.h.speed_bound M.index.le) _)

theorem cap_large : M.a^2 ≤ 2*M.cap*(D:ℝ)^4 := by
  have e := Nat.lt_mul_div_succ ((2^M.i)^2) (pow_pos M.h.dp 4)
  have f : (2^M.i)^2 / D^4 ≤ M.cap := Nat.le_max_right _ _
  have g : (2^M.i)^2 ≤ 2*M.cap*D^4 := e.le.trans (by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by have := M.cap_pos; omega))
  rw [M.speed_eq]
  exact_mod_cast g

theorem cap_small (ne : M.cap ≠ 1) : M.cap*(D:ℝ)^4 ≤ M.a^2 := by
  have a : M.cap = ((2^M.i)^2)/D^4 := by unfold cap at *; omega
  rw [M.speed_eq,a]
  exact_mod_cast Nat.div_mul_le_self ((2^M.i)^2) (D^4)

theorem cap_half : 2*(M.cap:ℝ) ≤ M.a^2+1 := by
  by_cases e : M.cap = 1
  · rw [e,Nat.cast_one]
    linarith only [one_le_pow₀ M.a1 (n := 2)]
  have l := (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ)).trans
    (le_self_pow₀ M.h.rd1 (by decide : 4 ≠ 0))
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg M.cap),M.cap_small e]

theorem cap_le : (M.cap:ℝ) ≤ M.a^2 := by
  linarith only [M.cap_half,one_le_pow₀ M.a1 (n := 2)]

theorem cap_room (le : j ≤ M.cap) : 2*j ≤ digitRadius u D := by
  have e := Nat.mul_le_mul (M.h.dt.trans M.h.max_le) (le.trans M.cap_max)
  exact e.trans ((pow_succ' _ 2).symm.le.trans M.h.pair_inside)

theorem cap_window (le : j ≤ M.cap) : 2*j ≤ u.window D :=
  (M.cap_room le).trans M.h.digits_inside

theorem cap_in (le : j ≤ M.cap) : j ≤ u.window D := by
  have := M.cap_window le; omega

theorem power_room (le : j ≤ M.cap) : u.peak D*j ≤ pairRadius u D :=
  (Nat.mul_le_mul_left _ (le.trans M.cap_max)).trans_eq (pow_succ' _ 2).symm

theorem active_dom : M.R.law.dom ⊆ M.P.dom := by rw [M.R.dom]; exact M.active

theorem ambient_dom : (ambient M.s).dom ⊆ M.P.dom := by
  rw [M.dom,Gap.ambient_dom]
  exact subset_union_right

theorem letter_q {x : G} (hx : x ∈ S^2) : M.O.q x ≤ (D:ℝ)*M.a :=
  M.O.short x (M.ambient_dom hx)

theorem pairs_in (small : M.B ⊆ S^(u.peak D)) {p : G × G} (hp : p ∈ M.pairs.dom) :
    p.1 ∈ S^(pairRadius u D) ∧ p.2 ∈ S^(pairRadius u D) := by
  have a := M.R.law.halt_mem (ambient M.s) M.i M.O.unit M.active_dom M.ambient_dom (n := M.cap)
  have b : M.P.dom ⊆ S^(u.peak D) := M.h.blend_short M.s small _ _
  have c := a.trans (flatten_le M.s.unit b (M.power_room le_rfl))
  exact ⟨c (Law.couple_mem hp).1,c (Law.couple_mem hp).2⟩

theorem active_mean : len (M.R.law.meanVec M.O.b) ≤ 4/M.a := by
  apply M.O.active_drift
  change M.a * (M.a*(D:ℝ)^90000)⁻¹ ≤ 1
  rw [← div_eq_mul_inv,div_le_one (by have := M.ap; have := M.h.rdp; positivity)]
  exact le_mul_of_one_le_right M.ap.le (one_le_pow₀ M.h.rd1)

end MixedDetector
end BGT.Gap
