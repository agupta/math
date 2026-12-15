module
public import GrowthGap.PairReverse

/-! Movement seen by an earlier projection. Append the same ambient
letter to both endpoints. It can be very large compared with an
individual active step, but cancels to first order in the comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D j : ℕ} {M H : MixedDetector S u D}

namespace Observes
variable (v : Observes M H)
include v

omit v in
theorem prior_cost :
    10*(H.a*D)^2*H.eta 6000*(D:ℝ)^3 ≤ tiny D 5990*H.a := by
  have f : H.a * H.eta 6000 = tiny D 6000 := by
    rw [H.eta_eq,mul_inv_cancel_left₀ H.ap.ne']
  have b := H.h.tiny_charge (by decide : 5+5990 < 6000)
    (by linarith only [H.h.rlarge] : 10 ≤ (D:ℝ))
  rw [← f] at b
  linarith only [mul_le_mul_of_nonneg_right b H.ap.le]

theorem walk_previous (small : M.B ⊆ S^(u.peak D)) (le : j ≤ M.cap)
    (d : ∀ s ∈ M.B, H.Z.d s ≤ H.eta 6000) :
    (M.R.law.walk j).avg H.Z.d ≤ tiny D 5990*H.a := by
  let F := H.O.motion.restrict M.alpha M.h.digits_pos (M.subwalk small H)
  have size := M.R_bound H.O.q (fun _ _ => H.O.motion.nn _) v.size 2
  have first := M.R_bound H.Z.d (fun _ _ => H.Z.d_nonneg _) d 2
  have err (i : ℕ) (hi : i ≤ j) :
      (M.R.law.walk i).avg (fun x => H.Z.flux x^2) ≤ 4*(H.a*D)^2*H.eta 6000^2 :=
    (M.second small H H.Z.conjugation (hi.trans le) v.flux).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (v.cap_sq (hi.trans le))
        (by norm_num)) (sq_nonneg _))
  exact (F.projected_walk H.Z.Q H.Z.flux H.Z.rotated_project M.R.dom.le M.R.sym
    (M.cap_room le) (one_le_mul_of_one_le_of_one_le H.a1 H.h.rd1)
    (one_le_pow₀ H.h.rd1) (H.eta_pos _) (v.cap_sq le) first size err).trans (prior_cost)

theorem flux_first (small : M.B ⊆ S^(u.peak D)) (le : j ≤ M.cap) :
    (M.R.law.walk j).avg H.Z.flux ≤ tiny D 5990 := by
  apply le_of_sq_le_sq _ (M.h.tiny_pos _).le
  rw [tiny_pow]
  exact ((M.R.law.walk _).sq_le _).trans ((v.flux_walk small le).trans
    (M.h.tiny_mono (by decide)))

theorem turn_first (small : M.B ⊆ S^(u.peak D)) (le : j ≤ M.cap)
    (turn : ∀ s ∈ M.B, H.Z.turn s ≤ H.eta 6000) :
    (M.R.law.walk j).avg H.Z.turn ≤ tiny D 5990 := by
  apply le_of_sq_le_sq _ (M.h.tiny_pos _).le
  rw [tiny_pow]
  exact ((M.R.law.walk _).sq_le _).trans
    ((v.quiet_second small H.Z.rotation le turn).trans (M.h.tiny_mono (by decide)))

end Observes

namespace MixedDetector
variable (M : MixedDetector S u D)

theorem inside_walk (small : M.B ⊆ S^(u.peak D)) (H : MixedDetector S u D) (le : j ≤ M.cap)
    {x : G} (hx : x ∈ (M.R.law.walk j).dom) :
    x ∈ H.P.dom^(u.window D) := by
  rw [Law.walk_dom,M.R.dom] at hx
  have t := M.cap_room le
  exact M.subwalk small H (M.alpha.pad hx (by omega))

theorem inside_letter {t : G} (ht : t ∈ S^2) : t ∈ M.P.dom^(u.window D) :=
  in_power M.O.unit (M.ambient_dom ht) M.O.pos

theorem with_tail {x t : G} (hx : x ∈ M.P.dom^(u.window D)) (ht : t ∈ S^2) :
    M.Z.sep (x*t) t ≤ M.Z.d x + (M.Z.turn x + M.Z.flux x)*(D*M.a) := by
  have a := M.Z.affine_near hx (M.inside_letter ht)
    (fun _ hv => M.Z.turn_bound x hv) (M.Z.turn_nn x)
  rw [add_comm (M.Z.flux x)] at a
  have c := mul_le_mul_of_nonneg_left (M.letter_q ht)
    (add_nonneg (M.Z.turn_nn x) (M.Z.flux_nn x))
  rw [add_comm (M.Z.c x),← sub_sub] at a
  exact sub_le_iff_le_add'.mp ((len_diff _ _).trans (a.trans c))

end MixedDetector

namespace Observes
variable (v : Observes M H)
include v

theorem tail_distance (small : M.B ⊆ S^(u.peak D)) (le : j ≤ M.cap)
    (quiet : ∀ s ∈ M.B, H.Quiet s) {t : G} (ht : t ∈ S^2) :
    (M.R.law.walk j).avg (fun x => H.Z.sep (x*t) t) ≤ tiny D 5900*H.a := by
  have b := (M.R.law.walk j).mono fun _ hx => H.with_tail (M.inside_walk small H le hx) ht
  rw [Law.add,Law.rmul,Law.add] at b
  have a := v.walk_previous small le (fun _ hs => (quiet _ hs).dist)
  have e := add_le_add (v.turn_first small le (fun _ hs => (quiet _ hs).turn))
    (v.flux_first small le)
  have f := M.h.tiny_charge (by decide : 1+5900 < 5990)
    (by linarith only [M.h.rlarge] : 3 ≤ (D:ℝ))
  rw [pow_one] at f
  have g := le_mul_of_one_le_left (M.h.tiny_pos 5990).le M.h.rd1
  linarith only [b,a,mul_le_mul_of_nonneg_right e (mul_pos M.h.rdp H.ap).le,
    mul_le_mul_of_nonneg_right f H.ap.le,mul_le_mul_of_nonneg_right g H.ap.le]

theorem pair_distance (small : M.B ⊆ S^(u.peak D)) (quiet : ∀ s ∈ M.B, H.Quiet s) :
    M.pairs.avg (fun p => H.Z.sep p.1 p.2) ≤ tiny D 5800*H.a := by
  apply Law.couple_upper _ _ _ _ _ (M.s.power 2).unit
  intro j le t ht
  let P := M.R.law.walk j
  have point (x y : G) : H.Z.sep (x*t) (y*t) ≤ H.Z.sep (x*t) t + H.Z.sep (y*t) t :=
    (len_chain _ (H.Z.c t) _).trans_eq (by rw [len_comm (H.Z.c t) (H.Z.c (y*t))]; rfl)
  have a := P.mono fun x _ => P.mono fun y _ => point x y
  simp only [Law.add,Law.const] at a
  have b := v.tail_distance small le quiet ht
  have e := H.h.tiny_gap (by decide : 5800 < 5900) (by linarith only [H.h.rlarge] : 2 ≤ (D:ℝ))
  exact a.trans (by linarith only [b,mul_le_mul_of_nonneg_right e H.ap.le])

end Observes
end BGT.Gap
