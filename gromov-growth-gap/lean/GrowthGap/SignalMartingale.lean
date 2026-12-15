module
public import GrowthGap.SignalWords

/-! Second and fourth moment estimates for transformed increments with
zero conditional mean. They apply also to arbitrary matrix projections. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι J : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι] [Fintype J]
  {N n : ℕ} {S : Finset G} {P : Law G}

omit [DecidableEq ι] in
theorem fourth_add (v w : ι → ℝ) :
    len (v+w)^4 ≤ len v^4 + 4*len v^2*(v ⬝ᵥ w) + 10*len v^2*len w^2 + 2*len w^4 := by
  have b := pow_le_pow_left₀ (abs_nonneg _) (dot_le v w) 2
  rw [sq_abs,mul_pow] at b
  rw [show len (v+w)^4 = (len (v+w)^2)^2 by ring,len_add_sq]
  linarith only [b,sq_nonneg (len w^2 - 2*(v ⬝ᵥ w))]

omit [DecidableEq ι] in
theorem len_fourth_add (v w : ι → ℝ) :
    len (v+w)^4 ≤ 8*(len v^4+len w^4) := by
  have a : len (v+w)^2 ≤ 2*(len v^2+len w^2) :=
    (pow_le_pow_left₀ (len_nn _) (len_add _ _) 2).trans
      (by linarith only [sq_nonneg (len v-len w)])
  rw [show len (v+w)^4 = (len (v+w)^2)^2 by ring]
  exact (pow_le_pow_left₀ (sq_nonneg _) a 2).trans
    (by linarith only [sq_nonneg (len v^2-len w^2)])

omit [DecidableEq ι] in
theorem len_second_add (v w : ι → ℝ) :
    len (v+w)^2 ≤ 2*(len v^2+len w^2) :=
  (pow_le_pow_left₀ (len_nn _) (len_add _ _) 2).trans
    (by linarith only [sq_nonneg (len v-len w)])

namespace Motion
variable (F : Motion S ι N) {B : G → ι → ℝ} (z : P.meanVec B = 0)
include z

theorem mean_shift_zero (x : G) : P.meanVec (fun s => F.U x *ᵥ B s) = 0 := by
  rw [Law.mean_mulVec,z,mulVec_zero]

theorem sum_mean (n : ℕ) : (P.words n).meanVec (F.sum B) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    simp only [Law.meanVec,P.words_last,F.sum_last,Pi.add_apply,Law.add,Law.const]
    have eq (w : List G) : P.avg (fun s => (F.U w.prod *ᵥ B s) j) = 0 :=
      congrFun (F.mean_shift_zero z w.prod) j
    simp only [eq,Law.const,add_zero]
    exact congrFun ih j

theorem sum_project (Q : Matrix J ι ℝ) (n : ℕ) :
    (P.words n).avg (fun w => len (Q *ᵥ F.sum B w)^2) =
      ∑ i ∈ range n, (P.walk i).avg fun x => P.avg fun s => len (Q *ᵥ F.U x *ᵥ B s)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [P.words_last,sum_range_succ,← ih,← P.words_prod,← Law.add]
    apply Law.congr
    intro w _
    have e (v : J → ℝ) : P.avg (fun s => v ⬝ᵥ Q *ᵥ F.U w.prod *ᵥ B s) = 0 := by
      rw [← Law.dot_mean,Law.mean_mulVec,F.mean_shift_zero z,mulVec_zero,dotProduct_zero]
    simp only [F.sum_last,mulVec_add,len_add_sq,Law.add,Law.mul,Law.const,e,mul_zero,add_zero]

theorem sum_scalar (v : ι → ℝ) (n : ℕ) :
    (P.words n).avg (fun w => (F.sum B w ⬝ᵥ v)^2) =
      ∑ i ∈ range n, (P.walk i).avg fun x => P.avg fun s => (F.U x *ᵥ B s ⬝ᵥ v)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [P.words_last,sum_range_succ,← ih,← P.words_prod,← Law.add]
    apply Law.congr
    intro w _
    have e : P.avg (fun s => F.U w.prod *ᵥ B s ⬝ᵥ v) = 0 := by
      rw [← Law.mean_dot,F.mean_shift_zero z,zero_dotProduct]
    simp only [F.sum_last,add_dotProduct,add_sq,Law.add,Law.mul,Law.const,e,mul_zero,add_zero]

theorem sum_second (n : ℕ) :
    (P.words n).avg (fun w => len (F.sum B w)^2) =
      (n:ℝ)*P.avg (fun s => len (B s)^2) := by
  simpa only [one_mulVec,F.isometry,Law.const,sum_const,card_range,nsmul_eq_mul] using
    F.sum_project z (1 : Matrix ι ι ℝ) n

theorem sum_fourth_step (v : ι → ℝ) (x : G) :
    P.avg (fun s => len (v + F.U x *ᵥ B s)^4) ≤
      len v^4 + 10*len v^2*P.avg (fun s => len (B s)^2) +
      2*P.avg (fun s => len (B s)^4) := by
  have e : P.avg (fun s => v ⬝ᵥ F.U x *ᵥ B s) = 0 := by
    rw [← Law.dot_mean,F.mean_shift_zero z,dotProduct_zero]
  have b := P.mono fun s _ => fourth_add v (F.U x *ᵥ B s)
  simpa only [F.isometry,Law.add,Law.const,Law.mul,e,mul_zero,add_zero] using b

theorem sum_fourth (n : ℕ) :
    (P.words n).avg (fun w => len (F.sum B w)^4) ≤
      5*(n:ℝ)^2*P.avg (fun s => len (B s)^2)^2 +
      2*n*P.avg (fun s => len (B s)^4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [P.words_last]
    simp only [F.sum_last]
    apply ((P.words n).mono fun w _ => F.sum_fourth_step z (F.sum B w) w.prod).trans
    rw [Law.add,Law.add,Law.const,Law.rmul,Law.mul,F.sum_second z,Nat.cast_succ]
    linarith only [ih,sq_nonneg (P.avg (fun s => len (B s)^2))]

end Motion
end BGT.Walks
