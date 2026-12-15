module
public import GrowthGap.PairUpdate

/-! Invariants for the path of a digit. In the projections from
earlier stages we track rotations as well as translations. -/

@[expose] public noncomputable section
namespace BGT.Gap.MixedDetector
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} (H : MixedDetector S u D) {g : G} {p : G × G}

structure Moved (n : ℕ) (g : G) : Prop where
  size : H.O.q g ≤ n*((D:ℝ)^101*H.a)
  flux : H.Z.flux g ≤ n*tiny D 4400

structure Held (n : ℕ) (g : G) : Prop extends H.Moved n g where
  near : H.Z.Near g (n*tiny D 4400)
  dist : H.Z.d g ≤ n*(tiny D 3000*H.a)

theorem initial : H.Moved 0 1 := by
  constructor
  · rw [Nat.cast_zero,zero_mul]; exact H.O.motion.one.le
  rw [Nat.cast_zero,zero_mul]; exact H.Z.conjugation.one.le

theorem initial_held : H.Held 0 1 := by
  refine ⟨H.initial,?_,?_⟩
  · rw [Nat.cast_zero,zero_mul]; exact H.Z.near_one
  rw [Nat.cast_zero,zero_mul,H.Z.d_one]

include H in
theorem flux_bound (le : n ≤ D^270) : (n:ℝ)*tiny D 4400 ≤ tiny D 4000 :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (n:ℝ) ≤ (D:ℝ)^270)
    (H.h.tiny_pos _).le).trans (H.h.tiny_pay (by decide))

theorem moved_limited (le : n ≤ D^270) (s : H.Moved n g) : H.Limited g := by
  refine ⟨s.size.trans ?_,s.flux.trans (H.flux_bound le)⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ H.ap.le
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (n:ℝ) ≤ (D:ℝ)^270)
    (pow_pos H.h.rdp _).le).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ H.h.rd1 (by decide)

theorem held_dist (le : n ≤ D^270) (s : H.Held n g) : H.Z.d g ≤ H.a := by
  apply s.dist.trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left H.ap.le
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (n:ℝ) ≤ (D:ℝ)^270)
    (H.h.tiny_pos _).le).trans
  exact (H.h.tiny_pay (by decide : 270+0 ≤ 3000)).trans (H.h.tiny_one _)

theorem pair_size (short : H.ShortPair p) :
    H.O.q p.1 + H.O.q p.2 ≤ (D:ℝ)^101*H.a := by
  apply (add_le_add short.1.1 short.2.1).trans
  rw [← two_mul]
  exact H.h.power_charge (by decide) (by linarith only [H.h.rlarge]) H.ap.le

theorem moved_step (s : H.Moved n g) (short : H.ShortPair p)
    (loc : Inside H.P.dom (u.window D) g p) : H.Moved (n+1) (update g p) := by
  constructor
  · rw [Nat.cast_succ,add_mul,one_mul]
    apply (H.O.motion.update_le loc).trans
    rw [add_assoc]
    exact add_le_add s.size (H.pair_size short)
  rw [Nat.cast_succ,add_mul,one_mul]
  apply (H.Z.conjugation.update_le loc).trans
  change H.Z.flux g + H.Z.flux p.1 + H.Z.flux p.2 ≤ _
  linarith only [s.flux,short.1.2,short.2.2,H.h.tiny_gap (by decide : 4400 < 4500)
    (by linarith only [H.h.rlarge] : 2 ≤ (D:ℝ))]

theorem move_error (l : H.Limited (update g p)) (short : H.ShortPair p) :
    H.Z.flux p.1 * H.O.q (update g p) ≤ tiny D 4000*H.a := by
  apply (mul_le_mul short.1.2 l.size (H.O.motion.nn _) (H.h.tiny_pos _).le).trans
  rw [← mul_assoc,mul_comm (tiny D 4500)]
  exact mul_le_mul_of_nonneg_right (H.h.tiny_pay (by decide)) H.ap.le

theorem held_step (le : n < D^270) (s : H.Held n g) (good : H.Match p)
    (loc : Inside H.P.dom (u.window D) g p) : H.Held (n+1) (update g p) := by
  have t := H.moved_step s.toMoved good.1 loc
  have nn := mul_nonneg (Nat.cast_nonneg n) (H.h.tiny_pos 4400).le
  refine ⟨t,?_,?_⟩
  · apply H.Z.near_mono (H.Z.update_near loc good.2.1 s.near nn)
    rw [Nat.cast_succ]
    linarith only [good.1.2.2,H.h.tiny_gap (by decide : 4400 < 4500)
      (by linarith only [H.h.rlarge] : 3 ≤ (D:ℝ))]
  have e := H.move_error (H.moved_limited le t) good.1
  have b := add_le_add ((H.moved_limited le.le s.toMoved).flux) (H.flux_bound le.le)
  have f := mul_le_mul b good.1.2.1 (H.O.motion.nn p.2) (add_nonneg
    (H.h.tiny_pos _).le (H.h.tiny_pos _).le)
  have c := mul_le_mul_of_nonneg_right (H.h.tiny_charge (by decide : 100+3100 < 4000)
    (by linarith only [H.h.rlarge] : 2 ≤ (D:ℝ))) H.ap.le
  have d : (H.Z.flux g + n*tiny D 4400) * H.O.q p.2 ≤ tiny D 3100*H.a := by
    linarith only [f,c]
  have z := H.h.tiny_mono (by decide : 3100 ≤ 4500)
  have y := H.h.tiny_mono (by decide : 3100 ≤ 4000)
  have w := H.h.tiny_gap (by decide : 3000 < 3100) (by linarith only [H.h.rlarge] : 3 ≤ (D:ℝ))
  rw [Nat.cast_succ]
  linarith only [s.dist,H.Z.update_dist loc s.near nn,good.2.2,e,d,
    mul_le_mul_of_nonneg_right z H.ap.le,mul_le_mul_of_nonneg_right y H.ap.le,
    mul_le_mul_of_nonneg_right w H.ap.le]

end BGT.Gap.MixedDetector
