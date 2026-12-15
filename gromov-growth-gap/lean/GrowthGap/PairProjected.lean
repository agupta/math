module
public import GrowthGap.PairProgress

/-! Quadratic bounds for a transported, centered increment after a
projection chosen at an earlier stage. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι X : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S : Finset G} {R : Law G} {N n : ℕ} {a b L B η : ℝ}

theorem Law.product_estimate (P : Law X) {f g : X → ℝ} (ap : 0 < a) (bp : 0 < b)
    (u : P.avg (fun x => f x ^ 2) ≤ a^2) (v : P.avg (fun x => g x ^ 2) ≤ b^2) :
    P.avg (fun x => f x * g x) ≤ a*b := by
  have t : P.avg (fun x => 2*a*b*(f x*g x)) ≤
      P.avg (fun x => b^2*f x^2 + a^2*g x^2) :=
    P.mono fun x _ => by linarith only [sq_nonneg (b*f x-a*g x)]
  rw [P.mul,P.add,P.mul,P.mul] at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a*b)
  linarith only [t,mul_le_mul_of_nonneg_left u (sq_nonneg b),
    mul_le_mul_of_nonneg_left v (sq_nonneg a)]

namespace Motion
variable (F : Motion S ι N) (Q : Matrix ι ι ℝ) (e : G → ℝ)
  (move : ∀ x v, len (Q *ᵥ F.U x *ᵥ v) ≤ len (Q *ᵥ v)+e x*len v)
  (first : R.avg (fun s => len (Q *ᵥ F.b s)^2) ≤ η^2)
  (size : R.avg (fun s => F.q s^2) ≤ B^2)
  (err : ∀ i ≤ n, (R.walk i).avg (fun x => e x^2) ≤ 4*L^2*η^2)
include move first size

theorem transported (x : G) :
    R.avg (fun s => len (Q *ᵥ F.U x *ᵥ F.centered R s)^2) ≤
      2*η^2 + 2*e x^2*B^2 := by
  have bound : R.avg (fun s => len (Q *ᵥ F.U x *ᵥ F.centered R s)^2) ≤
      R.avg (fun s => 2*len (Q *ᵥ F.centered R s)^2 + (2*e x^2)*len (F.centered R s)^2) := by
    apply R.mono
    intro s _
    apply (pow_le_pow_left₀ (len_nn _) (move x _) 2).trans
    linarith only [sq_nonneg (len (Q *ᵥ F.centered R s)-e x*len (F.centered R s))]
  rw [R.add,R.mul,R.mul] at bound
  linarith only [bound,(F.center_project R Q).trans first,mul_le_mul_of_nonneg_left
    ((F.center_second R).trans size) (sq_nonneg (e x))]

include err

theorem projected_sum (l : 1 ≤ L) (big : 1 ≤ B) (hn : (n:ℝ) ≤ L^2) :
    (R.words n).avg (fun w => len (Q *ᵥ F.sum (F.centered R) w)^2) ≤ (4*L^2*η*B)^2 := by
  rw [F.sum_project (F.center_zero R)]
  have t (i : ℕ) (hi : i ∈ range n) :
      (R.walk i).avg (fun x => R.avg fun s => len (Q *ᵥ F.U x *ᵥ F.centered R s)^2) ≤
        2*η^2 + 2*(4*L^2*η^2)*B^2 := by
    have a := (R.walk i).mono fun x _ => F.transported Q e move first size x
    rw [Law.add,Law.const,Law.rmul,Law.mul] at a
    linarith only [a,mul_le_mul_of_nonneg_right (err i (mem_range.mp hi).le) (sq_nonneg B)]
  apply (sum_le_sum t).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have z : η^2 ≤ L^2*η^2*B^2 :=
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ l)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ big))
  have b := mul_le_mul hn (show 2*η^2 + 2*(4*L^2*η^2)*B^2 ≤ 16*(L^2*η^2*B^2) by
    linarith only [z,sq_nonneg η]) (by positivity) (sq_nonneg _)
  exact b.trans_eq (by ring)

end Motion

namespace Slice
variable {P : Law G} {d : ℕ} {A δ ε : ℝ} {O : Orbit P ι N A δ}
  (Z : Slice O d ε)

theorem rotated_project (x : G) (v : ι → ℝ) :
    len (Z.Q *ᵥ O.U x *ᵥ v) ≤ len (Z.Q *ᵥ v)+Z.flux x*len v := by
  have t := (len_diff _ _).trans (Z.commute x v)
  rw [O.isometry] at t
  exact sub_le_iff_le_add'.mp t

end Slice
end BGT.Walks
