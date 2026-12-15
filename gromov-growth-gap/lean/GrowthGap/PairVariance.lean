module
public import GrowthGap.PairScore

/-! Projected variance along the active walk. At each step we pay for
the mean of one active increment and the commutator of the prefix. -/

@[expose] public noncomputable section
namespace BGT.Walks.Slice
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {R P : Law G} {N n i d : ℕ} {A δ ε t : ℝ} {O : Orbit P ι N A δ}
  (Z : Slice O d ε) {x s : G}

theorem shift_square (hx : x ∈ P.dom^N) (hs : s ∈ P.dom) :
    Z.d s ^ 2 / 2 ≤ len (Z.c (x*s)-Z.c x)^2 + Z.flux x^2 * O.q s^2 := by
  have b := Z.affine hx (in_power O.unit hs O.pos)
  rw [← sub_sub,len_comm] at b
  have a := len_second_add (O.U x *ᵥ Z.c s - (Z.c (x*s)-Z.c x)) (Z.c (x*s)-Z.c x)
  rw [sub_add_cancel,O.isometry] at a
  have e := pow_le_pow_left₀ (len_nn _) b 2
  rw [mul_pow] at e
  unfold Slice.d
  linarith only [e,a]

theorem active_average (sub : R.dom ⊆ P.dom) (hx : x ∈ P.dom^N) :
    Z.d x^2 + R.avg (fun s => Z.d s^2)/2 ≤ R.avg (fun s => Z.d (x*s)^2) +
      Z.flux x^2 * R.avg (fun s => O.q s^2) + 2*O.q x * len (R.meanVec O.b) := by
  let v (s : G) := Z.c (x*s)-Z.c x
  have step : R.avg (fun s => Z.d s^2/2) ≤
      R.avg (fun s => len (v s)^2 + Z.flux x^2 * O.q s^2) :=
    R.mono fun _ hs => Z.shift_square hx (sub hs)
  rw [R.div,R.add,R.mul] at step
  have shift : R.meanVec v = Z.Q *ᵥ O.U x *ᵥ R.meanVec O.b := by
    rw [← R.mean_mulVec,← R.mean_mulVec]
    exact R.mean_congr fun _ hs => Z.c_diff (O.pad hx (by omega)) (O.base (sub hs))
  have small : len (R.meanVec v) ≤ len (R.meanVec O.b) := by
    rw [shift]
    exact (Z.shrink _).trans_eq (O.isometry x _)
  have e : R.avg (fun s => Z.d (x*s)^2) =
      Z.d x ^ 2 + R.avg (fun s => len (v s)^2) + 2 * (Z.c x ⬝ᵥ R.meanVec v) := by
    rw [R.dot_mean,← R.mul,← R.const (Z.d x ^ 2),← R.add,← R.add]
    apply R.congr
    intro s _
    unfold Slice.d
    rw [← len_add_sq]
    simp [v]
  have low := (abs_le.mp ((dot_le (Z.c x) (R.meanVec v)).trans
    (mul_le_mul (Z.projected _) small (len_nn _) (O.motion.nn x)))).1
  linarith only [e,step,low]

theorem active_walk (sub : R.dom ⊆ P.dom) (hn : n ≤ N)
    (bound : ∀ j < n,
      (R.walk j).avg (fun x => Z.flux x^2)*R.avg (fun s => O.q s^2) +
      2*(R.walk j).avg O.q*len (R.meanVec O.b) + t ≤ R.avg (fun s => Z.d s^2)/2) :
    n*t ≤ (R.walk n).avg (fun x => Z.d x^2) := by
  induction n with
  | zero => simp [Z.d_one]
  | succ n ih =>
    have e : (R.walk n).avg (fun x => Z.d x^2 + R.avg (fun s => Z.d s^2)/2) ≤
        (R.walk n).avg (fun x => R.avg (fun s => Z.d (x*s)^2) +
          Z.flux x^2 * R.avg (fun s => O.q s^2) + 2*O.q x * len (R.meanVec O.b)) := by
      apply (R.walk n).mono
      intro x hx
      rw [R.walk_dom] at hx
      exact Z.active_average sub (O.pad (pow_subset_pow_left sub hx) (by omega))
    rw [Law.add,Law.const,Law.add,Law.add,Law.rmul,Law.rmul,Law.mul] at e
    rw [R.walk_last,Nat.cast_succ]
    linarith only [e,ih (by omega) (fun j hj => bound j (by omega)),bound n (by omega)]

theorem active_var (sub : R.dom ⊆ P.dom) (hn : n ≤ N)
    (bound : ∀ j < n,
      (R.walk j).avg (fun x => Z.flux x^2)*R.avg (fun s => O.q s^2) +
      2*(R.walk j).avg O.q*len (R.meanVec O.b) + t ≤ R.avg (fun s => Z.d s^2)/2) :
    n*t - ((n:ℝ)*len (R.meanVec O.b))^2 ≤ Z.var (R.walk n) := by
  exact sub_le_sub (Z.active_walk sub hn bound)
    (pow_le_pow_left₀ (len_nn _) ((Z.mean_c _).trans (O.motion.mean_walk sub hn)) _)

end BGT.Walks.Slice
