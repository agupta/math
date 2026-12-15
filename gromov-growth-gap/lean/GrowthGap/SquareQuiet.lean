module
public import GrowthGap.SquareTwist

/-! A constant number of derived steps suffices to reach the
speed-dependent error floor. All the intermediate conjugated words
are short in the active alphabet of this particular detector. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A X U : Finset G}
  {n D i j t a : ℕ} {x y : G}

set_option exponentiation.threshold 1000000000

variable (M : MixedDetector S (plan n) D)

def angleAt (i : ℕ) := tiny D (5000*2^i)/8 + M.eta 7500

theorem angleAt_pos (i : ℕ) : 0 < angleAt M i :=
  add_pos (div_pos (M.h.tiny_pos _) (by norm_num)) (M.eta_pos _)

theorem angleAt_start : tiny D 6000 ≤ angleAt M 0 := by
  have b := M.h.tiny_gap (by decide : 5000 < 6000)
    (by linarith only [M.h.rlarge] : 8 ≤ (D:ℝ))
  simp only [angleAt,pow_zero,mul_one]
  linarith only [b,M.eta_pos 7500]

theorem angleAt_step (i : ℕ) :
    2*(angleAt M i)^2 + M.eta 7900 ≤ angleAt M (i+1) := by
  have a := M.eta_sq (by decide : 0 < 7500)
  have b := M.eta_gap (by decide : 7500 < 7900)
    (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))
  rw [angleAt,angleAt,pow_succ (2:ℕ) i,← mul_assoc,← tiny_pow D (5000*2^i) 2]
  linarith only [a,b,sq_nonneg (tiny D (5000*2^i)/8-M.eta 7500),
    sq_nonneg (tiny D (5000*2^i)),M.eta_pos 7500]

theorem angleAt_end {i : ℕ} (limit : 1000000+7500 ≤ 5000*2^i) :
    angleAt M i ≤ M.eta 7000 := by
  have up : M.a ≤ (D:ℝ)^1000000 := by
    have e : M.a ≤ ((D^1000000:ℕ):ℝ) := M.upper
    rwa [Nat.cast_pow] at e
  have e : M.a*(D:ℝ)^7500 ≤ (D:ℝ)^(5000*2^i:ℕ) := by
    exact (mul_le_mul_of_nonneg_right up (pow_pos M.h.rdp 7500).le).trans
      ((pow_add _ _ _).symm.le.trans (pow_le_pow_right₀ M.h.rd1 limit))
  have t : tiny D (5000*2^i) ≤ M.eta 7500 :=
    inv_anti₀ (mul_pos M.ap (pow_pos M.h.rdp _)) e
  have r := M.eta_gap (by decide : 7000 < 7500)
    (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))
  unfold angleAt
  linarith only [t,r,M.eta_pos 7500]

theorem active_near (c : Kernel S X n D) (v : Alphabet A)
    (eq : M.B = pool S A n (j+1)) (short : pool S A n (j+1) ⊆ S^D)
    (hj : j+1 ≤ rounds n)
    (near : ∀ x ∈ spin S (tier S X (n^2) n) D, M.Z.Near x (tiny D 6950))
    (p : t ≤ 11) (l : a+t*n^2 ≤ j*band n+12*n^2) :
    ∀ x ∈ spin S (tier S (first S A (tier S X (n^2) n) n) (n^2) t) a,
      M.Z.Near x (angleAt M t) := by
  induction t generalizing a with
  | zero =>
    rw [zero_mul,add_zero] at l
    exact fun _ hx => M.Z.near_mono (first_near M c short hj near l hx) (angleAt_start M)
  | succ t ih =>
    rw [Nat.succ_mul] at l
    have w : a+n^2+t*n^2 ≤ j*band n+12*n^2 := by omega
    have words := c.v.h.step_words c.v.s v (c.short (Nat.le_succ n)) (by omega : t ≤ 12) w
    rw [← eq] at words
    have rot := ih (by omega) w
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := spun_tier c.v.s hx
    exact M.Z.near_mono (M.twist_angle (words hy) (words hz) (one_mem_pow M.alpha.unit)
      (rot _ hy) (rot _ hz) (angleAt_pos M _).le) (angleAt_step M _)

theorem active_quiet (c : Kernel S X n D) (v : Alphabet A)
    (eq : M.B = pool S A n (j+1)) (short : pool S A n (j+1) ⊆ S^D)
    (hj : j+1 ≤ rounds n)
    (near : ∀ x ∈ spin S (tier S X (n^2) n) D, M.Z.Near x (tiny D 6950)) :
    ∀ x ∈ (pool S (descend S A (tier S X (n^2) n) n) n j)^D, M.Quiet x := by
  have h := c.v.h
  have us := c.short (Nat.le_succ n)
  have sub := h.step_words (t := 12) (a := j*band n) (j := j) c.v.s v us le_rfl le_rfl
  rw [← eq] at sub
  refine fun _ hx => M.power_quiet sub ?_ hx
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := spun_tier c.v.s (i := 11) hx
  have w : j*band n+n^2+11*n^2 ≤ j*band n+12*n^2 := by omega
  have words := h.step_words c.v.s v us (by decide : 11 ≤ 12) w
  rw [← eq] at words
  have rot := active_near M c v eq short hj near le_rfl w
  exact M.twist_small (words hy) (words hz) (one_mem_pow M.alpha.unit)
    (M.Z.near_mono (rot _ hy) (angleAt_end M (by decide))) (M.Z.near_mono (rot _ hz) (angleAt_end M (by decide)))

end BGT.Gap.Squared
