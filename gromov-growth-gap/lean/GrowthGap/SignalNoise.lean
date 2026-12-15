module
public import GrowthGap.SignalTransform

/-! A uniform suffix absorbs the alphabet term in the entropy bound.
It changes the mean displacement by at most one ambient step. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R Q : Law G} {N n k : ℕ} {A δ : ℝ}

namespace Law

def noise (P Q : Law G) (n : ℕ) := (P.walk n).times Q

theorem noise_dom (sub : Q.dom ⊆ P.dom) (n : ℕ) :
    (P.noise Q n).dom ⊆ P.dom^(n+1) := by
  change (P.walk n).dom * Q.dom ⊆ _
  rw [P.walk_dom,pow_succ]
  exact mul_subset_mul (Subset.refl _) sub

theorem noise_avg (P Q : Law G) (n : ℕ) (f : G → ℝ) :
    (P.noise Q n).avg f = (P.walk n).avg (fun x => Q.avg fun s => f (x*s)) := rfl

theorem noise_add (P Q : Law G) (k n : ℕ) (f : G → ℝ) :
    (P.noise Q (k+n)).avg f =
      (P.words k).avg (fun w => (P.noise Q n).avg fun y => f (w.prod*y)) := by
  rw [P.noise_avg,P.walk_add,← P.words_prod]
  simp only [noise_avg,mul_assoc]

omit [Group G] in
theorem uniform_test {S : Finset G} (ne : S.Nonempty) (x : G) :
    (uniform S ne).prob x ≤ (S.card:ℝ)⁻¹ := by
  simp only [prob,uniform]
  apply mul_le_of_le_one_right (by positivity)
  simp; split <;> norm_num

theorem noise_entropy (P : Law G) {S : Finset G} (ne : S.Nonempty) (n : ℕ) :
    Real.log (S.card:ℝ) ≤ (P.noise (uniform S ne) n).entropy := by
  let Q := uniform S ne
  let Y := P.noise Q n
  have b (z) : Y.prob z ≤ (S.card:ℝ)⁻¹ := by
    apply (P.walk n).le
    intro x _
    have e : (Q.avg fun s => if x*s=z then 1 else 0) = Q.prob (x⁻¹*z) := by
      unfold prob
      apply Q.congr
      intro s _
      simp only [eq_inv_mul_iff_mul_eq]
    exact e.le.trans (uniform_test ne _)
  apply Y.ge
  intro z hz
  have t := Real.log_le_log (Y.prob_pos hz) (b z)
  rw [Real.log_inv] at t
  change _ ≤ -Real.log (Y.prob z)
  linarith

end Law

namespace Orbit
variable (O : Orbit P ι N A δ)

theorem step_fourth : P.avg (fun x => O.q x^4) ≤ A^2 := by
  have t : P.avg (fun x => O.q x^4) ≤ A^2*P.avg (fun x => O.q x^2) := by
    rw [← P.mul]
    apply P.mono
    intro x hx
    rw [show O.q x^4 = O.q x^2*O.q x^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (len_nn _) (O.short x hx) 2)
      (sq_nonneg _)
  unfold q at t ⊢
  rwa [O.energy,mul_one] at t

theorem walk_second (sym : P.Symm) (hn : 2*n ≤ N) :
    (P.walk n).avg (fun x => O.q x^2) ≤ 4*n := by
  have t := O.motion.walk_second sym (Subset.refl _) hn
  change _ ≤ 4*(n:ℝ)*P.avg (fun x => len (O.b x)^2) at t
  rw [O.energy,mul_one] at t
  exact t

theorem walk_fourth (sym : P.Symm) (hn : 2*n ≤ N) (big : A^2 ≤ n) :
    (P.walk n).avg (fun x => O.q x^4) ≤ 304*(n:ℝ)^2 := by
  have t := O.motion.walk_fourth sym (Subset.refl _) hn
  change (P.walk n).avg (fun x => O.q x^4) ≤ 40*(n:ℝ)^2*P.avg (fun x => len (O.b x)^2)^2 +
    264*n*P.avg (fun x => O.q x^4) at t
  rw [O.energy] at t
  linarith only [t,mul_le_mul_of_nonneg_left (O.step_fourth.trans big) (Nat.cast_nonneg n)]

theorem mean_walk (hn : n ≤ 4*N) :
    len ((P.walk n).meanVec O.b) ≤ (n:ℝ)*δ := by
  induction n with
  | zero =>
    rw [show (P.walk 0).meanVec O.b = O.b 1 from rfl,O.zero,len_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    let f := fun x => P.meanVec (fun s => O.b (x*s) - O.b x)
    have e : (P.walk (n+1)).meanVec O.b = (P.walk n).meanVec O.b + (P.walk n).meanVec f := by
      funext j
      simp only [meanVec,f,Pi.sub_apply,Pi.add_apply,Law.sub,Law.const,P.walk_last]
      ring
    rw [e,Nat.cast_succ,add_mul,one_mul]
    apply (len_add _ _).trans
    apply add_le_add (ih (by omega))
    exact Law.len_mean_le _ fun x hx => O.mean_shift
      (O.pad (by rwa [P.walk_dom] at hx : x ∈ P.dom^n) (by omega))

theorem mean_noise (sub : Q.dom ⊆ P.dom) (hn : n ≤ 4*N) :
    len ((P.noise Q n).meanVec O.b) ≤ (n:ℝ)*δ + A := by
  have e : (P.noise Q n).meanVec O.b = (P.walk n).meanVec O.b +
      (P.walk n).meanVec (fun x => Q.meanVec (fun s => O.U x *ᵥ O.b s)) := by
    rw [← Law.mean_add]
    apply Law.mean_congr (P.walk n)
    intro x hx
    rw [← Q.mean_const (O.b x),← Q.mean_add]
    apply Q.mean_congr
    intro s hs
    exact O.add (O.pad (by rwa [P.walk_dom] at hx : x ∈ P.dom^n) hn) (O.base (sub hs))
  rw [e]
  apply (len_add _ _).trans
  apply add_le_add (O.mean_walk hn)
  exact Law.len_mean_le _ fun _ _ => Q.len_mean_le fun s hs =>
    (O.isometry _ _).le.trans (O.short _ (sub hs))

theorem noise_fourth (sym : P.Symm) (sub : Q.dom ⊆ P.dom) (hn : 2*n ≤ N) (big : A^2 ≤ n) :
    (P.noise Q n).avg (fun x => O.q x^4) ≤ 2500*(n:ℝ)^2 := by
  rw [noise_avg]
  have b (x) (hx : x ∈ (P.walk n).dom) :
      Q.avg (fun y => O.q (x*y)^4) ≤ 8*(O.q x^4 + (n:ℝ)^2) := by
    rw [P.walk_dom] at hx
    apply Q.le
    intro s hs
    have e := pow_le_pow_left₀ (len_nn _) (O.short s (sub hs)) 2
    have t := pow_le_pow_left₀ (sq_nonneg _) (e.trans big) 2
    unfold q
    rw [O.add (O.pad hx (by omega)) (O.base (sub hs))]
    apply (len_fourth_add _ _).trans
    rw [O.isometry]
    linarith only [t]
  have e := (P.walk n).mono b
  rw [Law.mul,Law.add,Law.const] at e
  linarith only [e,O.walk_fourth sym hn big,sq_nonneg (n:ℝ)]

theorem noise_second (sym : P.Symm) (sub : Q.dom ⊆ P.dom) (hn : 2*n ≤ N) (big : A^2 ≤ n) :
    (P.noise Q n).avg (fun x => O.q x^2) ≤ 50*n := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (Law.sq_le _ _).trans
  simp only [← pow_mul]
  exact (O.noise_fourth sym sub hn big).trans_eq (by ring)

end Orbit
end BGT.Walks
