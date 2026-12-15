module
public import GrowthGap.PairPrior

/-! Marginal second and fourth moment bounds for all observers,
including the current stage. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Matrix
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D j : ℕ} {M H : MixedDetector S u D}

namespace MixedDetector
variable (M : MixedDetector S u D)

def marginal := M.R.law.halt (ambient M.s) M.i M.cap

theorem marginal_bound (f : G → ℝ) {c : ℝ} (b : ∀ j ≤ M.cap, ∀ t ∈ S^2,
    (M.R.law.walk j).avg (fun x => f (x*t)) ≤ c) : M.marginal.avg f ≤ c := by
  apply Law.halt_le
  · simpa only [mul_one] using b _ le_rfl _ (M.s.power 2).unit
  intro j hj
  rw [Law.times_avg,Law.swap _ _ (fun x y => f (x*y))]
  exact Law.le _ (b _ hj.le)

theorem left (f : G → ℝ) : M.pairs.avg (fun p => f p.1) = M.marginal.avg f :=
  Law.couple_left _ _ _ _ _

theorem right (f : G → ℝ) : M.pairs.avg (fun p => f p.2) = M.marginal.avg f :=
  Law.couple_right _ _ _ _ _

end MixedDetector

namespace Observes
variable (v : Observes M H)
include v

theorem marginal_flux (small : M.B ⊆ S^(u.peak D)) :
    M.marginal.avg (fun x => H.Z.flux x^2) ≤ tiny D 11000 := by
  apply M.marginal_bound
  intro j le t ht
  have b (x) (hx : x ∈ (M.R.law.walk j).dom) :
      H.Z.flux (x*t)^2 ≤ 2*(H.Z.flux x^2+tiny D 8000^2) := by
    have e : H.Z.flux (x*t) ≤ H.Z.flux x + tiny D 8000 :=
      (H.Z.conjugation.subadd (M.inside_walk small H le hx) (H.inside_letter ht)).trans
        (add_le_add le_rfl (H.flux_single (H.ambient_dom ht)))
    apply (pow_le_pow_left₀ (H.Z.flux_nn _) e 2).trans
    linarith only [sq_nonneg (H.Z.flux x - tiny D 8000)]
  have a := (M.R.law.walk j).mono b
  rw [Law.mul,Law.add,Law.const,tiny_pow] at a
  linarith only [a,v.flux_walk small le,H.h.tiny_mono (by decide : 11990 ≤ 8000*2),
    H.h.tiny_gap (by decide : 11000 < 11990) (by linarith only [H.h.rlarge] : 4 ≤ (D:ℝ))]

theorem marginal_q (small : M.B ⊆ S^(u.peak D)) :
    M.marginal.avg (fun x => H.O.q x^4) ≤ (D:ℝ)^30*H.a^4 := by
  apply M.marginal_bound
  intro j le t ht
  have b (x) (hx : x ∈ (M.R.law.walk j).dom) :
      H.O.q (x*t)^4 ≤ 8*(H.O.q x^4+(D:ℝ)^4*H.a^4) := by
    have e : H.O.b (x*t) = H.O.b x + H.O.U x *ᵥ H.O.b t :=
      H.O.motion.add (M.inside_walk small H le hx) (H.inside_letter ht)
    rw [Walks.Orbit.q,e]
    apply (len_fourth_add _ _).trans
    rw [H.O.isometry,← mul_pow]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (pow_le_pow_left₀ (len_nn _) (H.letter_q ht) _)) (by norm_num)
  have a := (M.R.law.walk j).mono b
  rw [Law.mul,Law.add,Law.const] at a
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ H.h.rd1 (by decide : 4 ≤ 20))
    (by positivity : 0 ≤ H.a^4)
  have t := H.h.power_charge (by decide : 20 < 30)
    (by linarith only [H.h.rlarge] : 16 ≤ (D:ℝ)) (by positivity : 0 ≤ H.a^4)
  linarith only [a,e,t,v.q_fourth small le]

theorem pair_fourth (small : M.B ⊆ S^(u.peak D)) :
    M.pairs.avg (fun p => (H.O.q p.1+H.O.q p.2)^4) ≤ (D:ℝ)^32*H.a^4 := by
  have b (p : G × G) : (H.O.q p.1+H.O.q p.2)^4 ≤ 8*(H.O.q p.1^4+H.O.q p.2^4) := by
    have e : (H.O.q p.1+H.O.q p.2)^2 ≤ 2*(H.O.q p.1^2+H.O.q p.2^2) := by
      linarith only [sq_nonneg (H.O.q p.1-H.O.q p.2)]
    have t := pow_le_pow_left₀ (sq_nonneg _) e 2
    linarith only [t,sq_nonneg (H.O.q p.1^2-H.O.q p.2^2)]
  have a := M.pairs.mono (fun p _ => b p)
  rw [Law.mul,Law.add,M.left (fun x => H.O.q x^4),M.right (fun x => H.O.q x^4)] at a
  have t := H.h.power_charge (by decide : 30 < 32)
    (by linarith only [H.h.rlarge] : 16 ≤ (D:ℝ)) (by positivity : 0 ≤ H.a^4)
  linarith only [a,t,v.marginal_q small]

end Observes
end BGT.Gap
