module
public import GrowthGap.PairMarginal
public import GrowthGap.PairFailure

/-! Failure probabilities for a fixed observer. The rotations after
a common right step are compared only on the projected range. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D j : ℕ} {M H : MixedDetector S u D}

namespace MixedDetector
variable (M : MixedDetector S u D)

def Tame (x : G) : Prop := M.O.q x ≤ (D:ℝ)^100*M.a ∧ M.Z.flux x ≤ tiny D 4500
def ShortPair (p : G × G) : Prop := M.Tame p.1 ∧ M.Tame p.2
def Match (p : G × G) : Prop := M.ShortPair p ∧ M.Z.Aligned p.1 p.2 (tiny D 4500) ∧
  M.Z.sep p.1 p.2 ≤ tiny D 4500*M.a

end MixedDetector

namespace Observes
variable (v : Observes M H)
include v

theorem fail_flux (small : M.B ⊆ S^(u.peak D)) :
    M.marginal.failure (fun x => H.Z.flux x ≤ tiny D 4500) ≤ tiny D 350 := by
  apply Law.fail_markov _ (pow_pos (M.h.tiny_pos 4500) 2)
    (f := fun x => H.Z.flux x^2) (fun _ _ => sq_nonneg _)
    (fun _ _ h => le_of_sq_le_sq h (M.h.tiny_pos _).le)
  rw [tiny_pow,tiny_prod]
  exact (v.marginal_flux small).trans (M.h.tiny_mono (by decide))

theorem fail_q (small : M.B ⊆ S^(u.peak D)) :
    M.marginal.failure (fun x => H.O.q x ≤ (D:ℝ)^100*H.a) ≤ tiny D 350 := by
  have p := mul_pos (pow_pos M.h.rdp 100) H.ap
  apply Law.fail_markov _ (pow_pos p 4)
    (f := fun x => H.O.q x^4) (fun _ _ => by positivity) _ _
  · intro x _ b
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) p.le b
  apply (v.marginal_q small).trans
  rw [mul_pow,← pow_mul,tiny,← div_eq_mul_inv,le_div_iff₀ (pow_pos M.h.rdp _),
    mul_right_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ M.h.rd1 (by decide)) (by positivity)

theorem fail_tame (small : M.B ⊆ S^(u.peak D)) : M.marginal.failure H.Tame ≤ tiny D 349 := by
  apply le_trans (Law.fail_and _ _ _)
  apply (add_le_add (v.fail_q small) (v.fail_flux small)).trans
  rw [← two_mul]
  exact M.h.tiny_gap (by decide) (by linarith only [M.h.rlarge])

theorem fail_short (small : M.B ⊆ S^(u.peak D)) :
    M.pairs.failure H.ShortPair ≤ tiny D 348 := by
  apply le_trans (Law.fail_and _ _ _)
  unfold Law.failure
  rw [M.left (fun x => miss (H.Tame x)),M.right (fun x => miss (H.Tame x)),← two_mul]
  exact (mul_le_mul_of_nonneg_left (v.fail_tame small) (by norm_num : (0:ℝ) ≤ 2)).trans
    (M.h.tiny_gap (by decide) (by linarith only [M.h.rlarge]))

theorem fail_distance (small : M.B ⊆ S^(u.peak D)) (early : ∀ s ∈ M.B, H.Quiet s) :
    M.pairs.failure (fun p => H.Z.sep p.1 p.2 ≤ tiny D 4500*H.a) ≤ tiny D 350 := by
  refine M.pairs.fail_markov (mul_pos (M.h.tiny_pos 4500) H.ap) (f := fun p => H.Z.sep p.1 p.2)
    (fun _ _ => len_nn _) (fun _ _ h => h) ?_
  rw [mul_right_comm,tiny_prod]
  exact (v.pair_distance small early).trans (mul_le_mul_of_nonneg_right
    (M.h.tiny_mono (by decide)) H.ap.le)

theorem fail_alignment (small : M.B ⊆ S^(u.peak D)) (early : ∀ s ∈ M.B, H.Quiet s) :
    M.pairs.failure (fun p => H.Z.Aligned p.1 p.2 (tiny D 4500)) ≤ tiny D 350 := by
  apply Law.couple_upper _ _ _ _ _ (M.s.power 2).unit
  intro j le t ht
  let P := M.R.law.walk j
  have b (x) (hx : x ∈ P.dom) (y) (hy : y ∈ P.dom) :
      tiny D 4500 * miss (H.Z.Aligned (x*t) (y*t) (tiny D 4500)) ≤
        H.Z.turn x+H.Z.turn y+2*H.Z.flux t := by
    have d := add_nonneg (H.Z.turn_nn x) (H.Z.turn_nn y)
    apply miss_bound (add_nonneg d (mul_nonneg (by norm_num) (H.Z.flux_nn _)))
    intro h w hw
    have a := H.Z.align_right (M.inside_walk small H le hx) (M.inside_walk small H le hy)
      (H.inside_letter ht) (H.Z.align_pair x y) d
    exact (a w hw).trans (mul_le_mul_of_nonneg_right h (len_nn _))
  have a := P.mono fun x hx => P.mono fun y hy => b x hx y hy
  simp only [Law.mul,Law.add,Law.const] at a
  have d := v.turn_first small le (fun _ hs => (early _ hs).turn)
  have f := (H.flux_single (H.ambient_dom ht)).trans (M.h.tiny_mono (by decide : 5990 ≤ 8000))
  apply le_of_mul_le_mul_left _ (M.h.tiny_pos 4500)
  rw [tiny_prod]
  apply a.trans
  linarith only [d,f,M.h.tiny_gap (by decide : 4500+350 < 5990)
    (by linarith only [M.h.rlarge] : 4 ≤ (D:ℝ))]

theorem fail_match (small : M.B ⊆ S^(u.peak D)) (early : ∀ s ∈ M.B, H.Quiet s) :
    M.pairs.failure H.Match ≤ tiny D 345 := by
  apply le_trans (Law.fail_and _ _ _)
  apply (add_le_add (v.fail_short small) ((Law.fail_and _ _ _).trans
    (add_le_add (v.fail_alignment small early) (v.fail_distance small early)))).trans
  linarith only [M.h.tiny_mono (by decide : 348 ≤ 350),
    M.h.tiny_gap (by decide : 345 < 348) (by linarith only [M.h.rlarge] : 3 ≤ (D:ℝ))]

end Observes
end BGT.Gap
