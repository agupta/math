module
public import GrowthGap.SignalReversible

/-! The centered active part of the mixed increment, computed from the
letter itself. It is not necessary to observe which law supplied it. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R Q : Law G} {N i : ℕ} {A δ : ℝ}

namespace Law

theorem prob_zero (P : Law G) {s : G} (h : s ∉ P.dom) : P.prob s = 0 := by
  apply Eq.trans _ (P.const 0)
  exact P.congr fun t ht => ite_eq_right (show t ≠ s from fun e => h (e ▸ ht))

def density (R P : Law G) (s : G) := R.prob s / P.prob s

theorem density_nn (R P : Law G) (s : G) : 0 ≤ R.density P s :=
  div_nonneg (R.prob_nonneg s) (P.prob_nonneg s)

theorem density_avg (sub : R.dom ⊆ P.dom) (f : G → ℝ) :
    P.avg (fun s => R.density P s * f s) = R.avg f := by
  rw [P.expand,R.expand,sum_subset sub (by intro s _ h; rw [R.prob_zero h,zero_mul])]
  apply sum_congr rfl
  intro s hs
  rw [density,← mul_assoc,mul_div_cancel₀ _ (P.prob_pos hs).ne']

structure Dominated (R P : Law G) : Prop where
  sub : R.dom ⊆ P.dom
  bound : ∀ f : G → ℝ, (∀ s, 0 ≤ f s) → R.avg f ≤ 2*P.avg f

theorem blend_dominated (R Q : Law G) (i : ℕ) : R.Dominated (R.blend Q i) :=
  ⟨subset_union_left,fun _ h => R.blend_left Q i h⟩

theorem Dominated.density_le (h : R.Dominated P) {s : G} (hs : s ∈ P.dom) :
    R.density P s ≤ 2 := by
  rw [density,div_le_iff₀ (P.prob_pos hs)]
  exact h.bound (fun t => if t = s then 1 else 0) (by intro t; split <;> norm_num)

theorem Dominated.square (h : R.Dominated P) (f : G → ℝ) :
    P.avg (fun s => (R.density P s*f s)^2) ≤ 2*R.avg (fun s => f s ^ 2) := by
  rw [← density_avg h.sub,← P.mul]
  apply P.mono
  intro s hs
  rw [mul_pow,sq (R.density _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.density_le hs) (R.density_nn P s)) (sq_nonneg _)

omit [DecidableEq G] in
theorem var (P : Law G) (f : G → ℝ) :
    P.avg (fun s => (f s - P.avg f)^2) ≤ P.avg (fun s => f s ^ 2) := by
  simp only [sub_sq,Law.add,Law.sub,Law.const,Law.rmul,Law.mul]
  linarith only [sq_nonneg (P.avg f)]

omit [DecidableEq G] [DecidableEq ι] in
theorem centered_fourth (P : Law G) (f : G → ι → ℝ) :
    P.avg (fun s => len (f s - P.meanVec f)^4) ≤ 16*P.avg (fun s => len (f s)^4) := by
  have a := P.mono fun s _ => len_fourth_add (f s) (-P.meanVec f)
  rw [P.mul,P.add,P.const,len_neg] at a
  simp only [sub_eq_add_neg]
  linarith only [a,P.mean_fourth f]

end Law

variable [Group G]

namespace Orbit
variable (O : Orbit P ι N A δ) (R : Law G)

def weighted (s : G) := R.density P s • O.b s
def part (s : G) := O.weighted R s - P.meanVec (O.weighted R)
def Z := O.motion.sum (O.part R)

theorem weighted_len (s : G) : len (O.weighted R s) = R.density P s * O.q s :=
  len_scale _ (R.density_nn P s) _

theorem part_zero : P.meanVec (O.part R) = 0 := by
  unfold part
  rw [Law.mean_sub,Law.mean_const,sub_self]

theorem Z_zero (k : ℕ) : (P.words k).meanVec (O.Z R) = 0 :=
  O.motion.sum_mean (O.part_zero R) k

variable {R} (h : R.Dominated P)
include h

theorem weighted_mean : P.meanVec (O.weighted R) = R.meanVec O.b := by
  funext j
  exact density_avg h.sub (fun s => O.b s j)

theorem other_energy : R.avg (fun s => O.q s^2) ≤ 2 := by
  have t := h.bound (fun s => O.q s^2) (fun _ => sq_nonneg _)
  unfold q at t ⊢
  rwa [O.energy,mul_one] at t

theorem other_mean : len (R.meanVec O.b) ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  exact (R.mean_len_sq _).trans ((O.other_energy h).trans (by norm_num))

theorem part_second : P.avg (fun s => len (O.part R s)^2) ≤ 4 := by
  apply (P.variance (O.weighted R)).le.trans
  apply (sub_le_self _ (sq_nonneg _)).trans
  simp only [O.weighted_len]
  exact (h.square _).trans (by linarith only [O.other_energy h])

theorem part_fourth : P.avg (fun s => len (O.part R s)^4) ≤ 256*A^2 := by
  have b : P.avg (fun s => len (O.weighted R s)^2) ≤ 4 := by
    simp only [O.weighted_len]
    exact (h.square _).trans (by linarith only [O.other_energy h])
  have d : P.avg (fun s => len (O.weighted R s)^4) ≤ (2*A)^2 *
      P.avg (fun s => len (O.weighted R s)^2) := by
    rw [← P.mul]
    apply P.mono
    intro s hs
    have le : len (O.weighted R s) ≤ 2*A := by
      rw [O.weighted_len]
      exact mul_le_mul (h.density_le hs) (O.short s hs) (len_nn _) (by norm_num)
    rw [show len (O.weighted R s)^4 = len (O.weighted R s)^2 * len (O.weighted R s)^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (len_nn _) le 2) (sq_nonneg _)
  exact (P.centered_fourth _).trans
    (by linarith only [d,mul_le_mul_of_nonneg_left b (sq_nonneg (2*A))])

theorem part_scalar (x : G) (v : ι → ℝ) :
    P.avg (fun s => (O.U x *ᵥ O.part R s ⬝ᵥ v)^2) ≤
      2*R.avg (fun s => (O.U x *ᵥ O.b s ⬝ᵥ v)^2) := by
  simp only [part,mulVec_sub,sub_dotProduct,← Law.mean_mulVec,Law.mean_dot]
  apply (P.var _).trans
  simp only [weighted,mulVec_smul,smul_dotProduct,smul_eq_mul]
  exact h.square _

theorem part_cross :
    R.avg (fun s => O.q s^2) - 2*δ ≤ P.avg (fun s => O.part R s ⬝ᵥ O.b s) := by
  have e := (dot_le (R.meanVec O.b) (P.meanVec O.b)).trans
    (mul_le_mul (O.other_mean h) O.drift (len_nn _) (by norm_num))
  simp only [part,O.weighted_mean h,sub_dotProduct,Law.sub,← Law.dot_mean]
  unfold weighted q
  simp only [smul_dotProduct,smul_eq_mul,dot_self,density_avg h.sub]
  exact sub_le_sub_left (le_abs_self _ |>.trans e) _

end Orbit
end BGT.Walks
