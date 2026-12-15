module
public import GrowthGap.SignalDensity

/-! Transform estimates for one block. The active increments retain
correlation with displacement even after an independent walk. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R Y : Law G} {N n k : ℕ} {A δ t : ℝ}

def Law.Flat (V : Law (ι → ℝ)) (a : ℝ) : Prop :=
  ∀ v, V.avg (fun w => (w ⬝ᵥ v)^2) ≤ a*len v^2

omit [DecidableEq ι] in
theorem Law.cov_all (V : Law (ι → ℝ)) (v : ι → ℝ) (p : 0 ≤ t) (b : mass V.cov ≤ t^2) :
    V.avg (fun w => (w ⬝ᵥ v)^2) ≤ t*len v^2 := by
  have e : V.avg (fun w => (w ⬝ᵥ v)^2) = v ⬝ᵥ V.cov *ᵥ v := by
    rw [V.cov_form]
    exact V.congr fun w _ => by rw [dotProduct_comm]
  rw [e]
  exact ((le_abs_self _).trans ((dot_le _ _).trans
    (mul_le_mul_of_nonneg_left (op_len p (op_of_mass b) _) (len_nn _)))).trans_eq (by ring)

namespace Orbit
variable (O : Orbit P ι N A δ) (h : R.Dominated P)
include h

theorem Z_second (k : ℕ) :
    (P.words k).avg (fun w => len (O.Z R w)^2) ≤ 4*k := by
  rw [Z,O.motion.sum_second (O.part_zero R),mul_comm 4]
  exact mul_le_mul_of_nonneg_left (O.part_second h) (by positivity)

theorem Z_first (k : ℕ) :
    (P.words k).avg (fun w => len (O.Z R w)) ≤ 2*Real.sqrt k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (Law.sq_le _ _).trans ((O.Z_second h k).trans (by norm_num))

theorem Z_fourth (big : A^2 ≤ k) :
    (P.words k).avg (fun w => len (O.Z R w)^4) ≤ 600*(k:ℝ)^2 := by
  apply (O.motion.sum_fourth (O.part_zero R) k).trans
  have a := pow_le_pow_left₀ (P.ge fun _ _ => sq_nonneg _) (O.part_second h) 2
  have b := (O.part_fourth h).trans (mul_le_mul_of_nonneg_left big (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg k),sq_nonneg (k:ℝ)]

theorem Z_scalar_of_flat (small : (O.marks R k).Flat t) (v : ι → ℝ) :
    (P.words k).avg (fun w => (O.Z R w ⬝ᵥ v)^2) ≤ 2*k*t*len v^2 := by
  rw [Z,O.motion.sum_scalar (O.part_zero R)]
  have b := small v
  calc
    _ ≤ 2*((k:ℝ)*(O.marks R k).avg (fun w => (w ⬝ᵥ v)^2)) := by
      rw [O.marks_avg,mul_sum]
      apply sum_le_sum
      intro i _
      rw [O.marked_avg,← Law.mul]
      exact Law.mono _ fun _ _ => O.part_scalar h _ _
    _ ≤ _ := by
      rw [← mul_assoc,mul_assoc (2*(k:ℝ)) t]
      exact mul_le_mul_of_nonneg_left b (by positivity)

theorem Z_scalar (sym : P.Symm) (kp : 0 < k) (hk : k ≤ N)
    (tp : 0 ≤ t) (small : 4*O.hit R (O.M (2*k)) ≤ t^2) (v : ι → ℝ) :
    (P.words k).avg (fun w => (O.Z R w ⬝ᵥ v)^2) ≤ 2*k*t*len v^2 := by
  exact O.Z_scalar_of_flat h (fun u =>
    (O.marks R k).cov_all u tp ((O.marks_mass R sym kp hk h.bound).trans small)) v

theorem Z_step {x : G} (hx : x ∈ P.dom^(4*N)) (v : ι → ℝ) :
    v ⬝ᵥ O.b x + R.avg (fun s => O.q s^2) - 2*δ - len v * δ ≤
      P.avg (fun s => (v+O.U x *ᵥ O.part R s) ⬝ᵥ O.b (x*s)) := by
  have e := P.congr (f := fun s => (v+O.U x *ᵥ O.part R s) ⬝ᵥ O.b (x*s))
    (g := fun s => v ⬝ᵥ O.b x + v ⬝ᵥ (O.U x *ᵥ O.b s) +
      (O.U x *ᵥ O.part R s ⬝ᵥ O.b x + O.part R s ⬝ᵥ O.b s))
    (fun s hs => by rw [O.add hx (O.base hs),add_dotProduct,dotProduct_add,dotProduct_add,
      U,moved_dot])
  rw [e,P.add,P.add,P.add,P.const,← P.dot_mean,← P.mean_dot,
    P.mean_mulVec,P.mean_mulVec,O.part_zero,mulVec_zero,zero_dotProduct,zero_add]
  have b := dot_le v (O.U x *ᵥ P.meanVec O.b)
  rw [O.isometry] at b
  linarith only [O.part_cross h,(abs_le.mp (b.trans
    (mul_le_mul_of_nonneg_left O.drift (len_nn _)))).1]

theorem Z_cross (hk : k ≤ 4*N) :
    (k:ℝ)*(R.avg (fun s => O.q s^2) - 2*δ - 2*Real.sqrt k*δ) ≤
      (P.words k).avg (fun w => O.Z R w ⬝ᵥ O.b w.prod) := by
  suffices e : ∀ j ≤ k, (j:ℝ)*(R.avg (fun s => O.q s^2) - 2*δ - 2*Real.sqrt k*δ) ≤
      (P.words j).avg (fun w => O.Z R w ⬝ᵥ O.b w.prod) from e _ le_rfl
  intro j hj
  induction j with
  | zero => simp [O.zero]
  | succ j ih =>
    rw [P.words_last]
    apply le_trans _ ((P.words j).mono (f := fun w => O.Z R w ⬝ᵥ O.b w.prod +
      R.avg (fun s => O.q s^2) - 2*δ - len (O.Z R w)*δ) ?_)
    · rw [Law.sub,Law.sub,Law.add,Law.const,Law.const,Law.rmul,Nat.cast_succ]
      have t := (O.Z_first h j).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega : j ≤ k))) (by norm_num))
      linarith only [ih (by omega),mul_le_mul_of_nonneg_right t O.dp]
    intro w hw
    simp only [Z,Motion.sum_last,List.prod_append,List.prod_singleton]
    exact O.Z_step h (O.pad (P.prod_mem hw) (by omega)) _

theorem Z_observe (hk : k ≤ N) (sub : Y.dom ⊆ P.dom^(4*N)) :
    (k:ℝ)*(R.avg (fun s => O.q s^2) - 2*δ - 2*Real.sqrt k*δ) -
      2*Real.sqrt k*len (Y.meanVec O.b) ≤
      (P.words k).avg (fun w => Y.avg fun y => O.Z R w ⬝ᵥ O.b (w.prod*y)) := by
  apply le_trans _ ((P.words k).mono (f := fun w => O.Z R w ⬝ᵥ O.b w.prod -
    len (O.Z R w)*len (Y.meanVec O.b)) ?_)
  · rw [Law.sub,Law.rmul]
    exact sub_le_sub (O.Z_cross h (by omega)) (mul_le_mul_of_nonneg_right
      (O.Z_first h _) (len_nn _))
  intro w hw
  have e := Y.congr (f := fun y => O.Z R w ⬝ᵥ O.b (w.prod*y))
    (g := fun y => O.Z R w ⬝ᵥ O.b w.prod + O.Z R w ⬝ᵥ O.U w.prod *ᵥ O.b y)
    (fun y hy => by rw [O.add (O.pad (P.prod_mem hw) (by omega)) (sub hy),dotProduct_add])
  rw [e,Y.add,Y.const,← Y.dot_mean,Y.mean_mulVec]
  have t := dot_le (O.Z R w) (O.U w.prod *ᵥ Y.meanVec O.b)
  rw [O.isometry] at t
  linarith only [(abs_le.mp t).1]

end Orbit
end BGT.Walks
