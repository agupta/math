module
public import GrowthGap.WideTwist

/-! A constant number of derived steps suffices to reach the
speed-dependent error floor. All the intermediate conjugated words
are short in the active alphabet of this particular detector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A X U : Finset G}
  {n D i j t a : ℕ} {x y : G}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

variable (M : MixedDetector S (plan n) D)

theorem long_near (c : WideKernel S X n D) (v : Alphabet A)
    (as : A ⊆ S^D) (strong : Strong M) (eq : M.B = spin S A i)
    (li : fringe D j+strip D ≤ i) (hi : i ≤ D^110012)
    (near : ∀ x ∈ spin S (tier S X (seed n) n) D, M.Z.Near x (tiny D 6950))
    (p : t ≤ 11) (l : a+t*seed n ≤ fringe D j+12*seed n) :
    ∀ x ∈ spin S (tier S (joinStep S A (tier S X (seed n) n) n) (seed n) t) a,
      M.Z.Near x (angleAt M t) := by
  induction t generalizing a with
  | zero =>
    rw [zero_mul,add_zero] at l
    exact fun _ hx => long_first M c v as strong eq li hi near l hx
  | succ t ih =>
    rw [Nat.succ_mul] at l
    have w : a+seed n+t*seed n ≤ fringe D j+12*seed n := by omega
    have words := c.v.h.long_words c.v.s v (c.short (Nat.le_succ n)) li (by omega : t ≤ 12) w
    rw [← eq] at words
    have rot := ih (by omega) w
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := spun_tier c.v.s hx
    exact M.Z.near_mono (M.twist_angle (words hy) (words hz) (one_mem_pow M.alpha.unit)
      (rot _ hy) (rot _ hz) (angleAt_pos M _).le) (angleAt_step M _)

theorem long_quiet (c : WideKernel S X n D) (v : Alphabet A)
    (as : A ⊆ S^D) (strong : Strong M) (eq : M.B = spin S A i)
    (li : fringe D j+strip D ≤ i) (hi : i ≤ D^110012)
    (near : ∀ x ∈ spin S (tier S X (seed n) n) D, M.Z.Near x (tiny D 6950)) :
    ∀ x ∈ (spin S (lower S A (tier S X (seed n) n) n) (fringe D j))^D, M.Quiet x := by
  have h := c.v.h
  have us := c.short (Nat.le_succ n)
  have sub := h.long_words (t := 12) (a := fringe D j) (j := j) c.v.s v us li le_rfl le_rfl
  rw [← eq] at sub
  refine fun _ hx => M.power_quiet sub ?_ hx
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := spun_tier c.v.s (i := 11) hx
  have w : fringe D j+seed n+11*seed n ≤ fringe D j+12*seed n := by omega
  have words := h.long_words c.v.s v us li (by decide : 11 ≤ 12) w
  rw [← eq] at words
  have rot := long_near M c v as strong eq li hi near le_rfl w
  exact M.twist_small (words hy) (words hz) (one_mem_pow M.alpha.unit)
    (M.Z.near_mono (rot _ hy) (angleAt_end M (by decide))) (M.Z.near_mono (rot _ hz) (angleAt_end M (by decide)))

end BGT.Gap.Squared
