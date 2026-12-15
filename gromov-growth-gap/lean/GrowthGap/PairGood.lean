module
public import GrowthGap.PairMatch

/-! Delete all failed tests simultaneously. Cauchy–Schwarz with the
fourth moment controls the loss in expected squared displacement even
when the current position is large. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G X : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D : ℕ} {M : MixedDetector S u D} {a : ℝ}

namespace Sized
variable (h : Sized u D)
include h

theorem delete_cost (P : Law X) (p : X → Prop) (s : X → ℝ)
    (ap : 0 < a) (bad : P.failure p ≤ tiny D 330)
    (moment : P.avg (fun x => s x^4) ≤ (D:ℝ)^32*a^4) :
    P.avg (fun x => miss (p x)*(s x)^2) ≤ tiny D 149*a^2 := by
  have b : P.avg (fun x => miss (p x)^2) ≤ tiny D 165^2 := by
    simp only [miss_sq,tiny_pow]; exact bad
  have e : P.avg (fun x => (s x^2)^2) ≤ ((D:ℝ)^16*a^2)^2 := by
    simp only [mul_pow,← pow_mul]
    exact moment
  apply (P.product_estimate (h.tiny_pos 165)
    (mul_pos (pow_pos h.rdp _) (pow_pos ap _)) b e).trans
  rw [← mul_assoc,mul_comm (tiny D 165)]
  exact mul_le_mul_of_nonneg_right (h.tiny_pay (by decide)) (sq_nonneg _)

theorem retain (P : Law X) (p : X → Prop) (s f : X → ℝ)
    (ap : 0 < a) (bad : P.failure p ≤ tiny D 330)
    (moment : P.avg (fun x => s x^4) ≤ (D:ℝ)^32*a^4)
    (high : a^2*tiny D 10 ≤ P.avg f)
    (upper : ∀ x, f x ≤ 2*(D:ℝ)^120*(a^2+s x^2)) :
    ∃ x ∈ P.dom, p x ∧ a^2*tiny D 12 ≤ f x := by
  by_contra! no
  have point (x) (hx : x ∈ P.dom) : f x ≤ a^2*tiny D 12 +
      2*(D:ℝ)^120*(miss (p x)*a^2 + miss (p x)*s x^2) := by
    by_cases q : p x
    · simpa only [miss,ite_eq_left q,zero_mul,add_zero,mul_zero] using (no _ hx q).le
    rw [miss,ite_eq_right q,one_mul,one_mul]
    exact (upper x).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (h.tiny_pos _).le))
  have b := P.mono point
  rw [P.add,P.const,P.mul,P.add,P.rmul] at b
  have e := (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (bad.trans (h.tiny_mono (by decide : 149 ≤ 330)))
       (sq_nonneg a)) (h.delete_cost P p s ap bad moment)) (by positivity : 0 ≤ 2*(D:ℝ)^120))
  have gap := mul_le_mul_of_nonneg_right (h.tiny_charge (by decide : 120+12 < 149)
    (by linarith only [h.rlarge] : 4 ≤ (D:ℝ))) (sq_nonneg a)
  have f := mul_le_mul_of_nonneg_right (h.tiny_gap (by decide : 10 < 12)
    (by linarith only [h.rlarge] : 3 ≤ (D:ℝ))) (sq_nonneg a)
  unfold Law.failure at e
  linarith only [b,high,e,gap,f,mul_pos (pow_pos ap 2) (h.tiny_pos 12)]

end Sized

namespace Observers
variable (L : Observers M)

def Good (p : G × G) : Prop := M.ShortPair p ∧ ∀ i ∈ L.I, (L.H i).Match p

theorem failure : M.pairs.failure L.Good ≤ tiny D 330 := by
  have single (i) (hi : i ∈ L.I) := (L.observes hi).fail_match L.small (L.quiet i hi)
  have b := (M.pairs.fail_all L.I (fun i => (L.H i).Match) single).trans
    (M.h.tiny_gap (by decide : 340 < 345) (by exact_mod_cast L.count))
  apply le_trans (Law.fail_and _ _ _)
  apply (add_le_add (M.self.fail_short L.small) b).trans
  linarith only [M.h.tiny_gap (by decide : 330 < 340) (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ)),
    M.h.tiny_mono (by decide : 340 ≤ 348)]

theorem move {g : G} (b : M.Z.d g ≤ (D:ℝ)^120*M.a) :
    ∃ p ∈ M.pairs.dom, L.Good p ∧ M.a^2*tiny D 12 ≤ M.Z.gain g p := by
  apply M.h.retain M.pairs L.Good (fun p => M.O.q p.1 + M.O.q p.2) (M.Z.gain g)
    M.ap L.failure (M.self.pair_fourth L.small) (M.progress L.small b)
  intro x
  let z := M.O.q x.1 + M.O.q x.2
  have nn : 0 ≤ z := add_nonneg (M.O.motion.nn _) (M.O.motion.nn _)
  have e := mul_le_mul_of_nonneg_right b nn
  have t := mul_le_mul_of_nonneg_left (sq_nonneg (M.a-z)) (pow_pos M.h.rdp 120).le
  apply (M.Z.gain_le g x).trans
  change 2*M.Z.d g*z+z^2 ≤ 2*(D:ℝ)^120*(M.a^2+z^2)
  linarith only [t,e,mul_le_mul_of_nonneg_right (one_le_pow₀ M.h.rd1 (n := 120))
    (sq_nonneg z),mul_nonneg (pow_pos M.h.rdp 120).le (sq_nonneg M.a)]

end Observers
end BGT.Gap
