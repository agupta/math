module
public import GrowthGap.WidePool

/-! Quadratic accumulation is applied to the mixed commutator.
All its conjugates can be expressed using two active letters,
although the entry from the rotation kernel need not be active. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A X T : Finset G}
  {D n C i j a t : ℕ} {x y : G}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

theorem Scale.spin_seed (h : Scale n D) : D+n*seed n ≤ D^2 := by
  have b := (Nat.mul_le_mul_right (seed n) h.ns).trans
    ((sq _).symm.le.trans (h.sd (by decide)))
  have := h.dt
  nlinarith

variable (M : MixedDetector S (plan n) D)

theorem wide_kernel (v : Bounded S n D) (ih : Safe (child n)) (rk : M.Z.Q.rank ≤ rank n) :
    ∃ X, WideKernel S X n D ∧
      ∀ x ∈ spin S (tier S X (seed n) n) D, M.Z.Near x (tiny D 6950) := by
  have h := v.h
  have w := h.mixed_window
  obtain ⟨X,c,near⟩ := v.kernel ih M.base M.Z.toSlice rk
    (by have := h.pow (by decide : 0 < 3); omega) h.mixed_tiny.1
  have big : 16 ≤ ((D^50:ℕ):ℝ) :=
    (by linarith only [h.rlarge] : 16 ≤ (D:ℝ)).trans (Nat.cast_le.mpr (h.pow (by decide)))
  have beat : (D^50)^140 ≤ 2^(2^n) := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right h.dp (by decide)).trans h.angle_budget
  refine ⟨X,c,?_⟩
  have rot := c.rotation M.base M.Z.toSlice near (by omega) big h.mixed_tiny.2 beat D
    (by exact h.spin_seed)
  rw [Nat.cast_pow,← pow_mul] at rot
  exact rot

theorem quadratic_cost (le : a ≤ long D) :
    tiny D 6000^2 + (a:ℝ)*(12*tiny D 65000^2) ≤ (angleAt M 0)^2 := by
  have q : (a:ℝ) ≤ (D:ℝ)^110015 := by exact_mod_cast le
  have b := M.h.tiny_charge (by decide : 110015+12000 < 65000*2)
    (by linarith only [M.h.rlarge] : 12 ≤ (D:ℝ))
  have p := mul_le_mul_of_nonneg_right q (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) (sq_nonneg (tiny D 65000)))
  have f : (a:ℝ)*(12*tiny D 65000^2) ≤ tiny D 6000^2 := by
    refine p.trans ?_
    rw [mul_left_comm,tiny_pow,tiny_pow]
    exact b
  have gap := M.h.tiny_gap (by decide : 5000 < 6000)
    (by linarith only [M.h.rlarge] : 16 ≤ (D:ℝ))
  have g : 2*tiny D 6000 ≤ angleAt M 0 := by
    simp only [angleAt,pow_zero,mul_one]
    linarith only [gap,M.eta_pos 7500]
  have z := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (M.h.tiny_pos 6000).le) g 2
  linarith only [z,f,sq_nonneg (tiny D 6000)]

theorem strong_spin (strong : Strong M) (le : a ≤ long D)
    (inc : spin S T a ⊆ M.B^2) (near : ∀ x ∈ T, M.Z.Near x (tiny D 6000))
    (hx : x ∈ spin S T a) : M.Z.Near x (angleAt M 0) := by
  obtain ⟨Z,eq⟩ := strong
  have changeQ (y : G) (c : ℝ) : Z.Near y c ↔ M.Z.Near y c := by
    unfold Slice.Near Slice.Fixed
    rw [eq]
  have room : 4 ≤ (plan n).window D :=
    (by have := M.h.large; omega : 4 ≤ D).trans
      ((Nat.le_self_pow (by decide : 1 ≠ 0) _).trans (M.h.radius_pow (by decide)))
  rw [← changeQ]
  have base : ∀ y ∈ T, Z.NearSq y (tiny D 6000^2) :=
    fun y hy => ((changeQ _ _).mpr (near y hy)).sq
  exact (Z.squared_spin M.s M.base room (inc.trans (pow_subset_pow_left M.active))
    base (sq_nonneg _) hx).near (angleAt_pos M 0).le (quadratic_cost M le)

theorem long_first (c : WideKernel S X n D) (v : Alphabet A) (as : A ⊆ S^D)
    (strong : Strong M) (eq : M.B = spin S A i)
    (li : fringe D j+strip D ≤ i) (hi : i ≤ D^110012)
    (near : ∀ x ∈ spin S (tier S X (seed n) n) D, M.Z.Near x (tiny D 6950))
    (l : a ≤ fringe D j+12*seed n)
    (hx : x ∈ spin S (joinStep S A (tier S X (seed n) n) n) a) :
    M.Z.Near x (angleAt M 0) := by
  have h := c.v.h
  let U := tier S X (seed n) n
  have ub := c.short (Nat.le_succ n)
  have off : a+seed n+seed n^3 ≤ i := by have := h.offset; omega
  have len : a+seed n ≤ long D := by have := h.fringe_big hi; omega
  refine strong_spin M (T := cross A U) strong len ?_ ?_ (spin_comp c.v.s hx)
  · rw [eq]
    exact (spin_expand c.v.s (cross_two c.v.s v ub) (a+seed n)).trans
      (pow_subset_pow_left (spin_mono c.v.s off))
  intro z hz
  obtain ⟨u,hu,w,hw,e⟩ := mem_cross.mp hz
  have up : u ∈ M.P.dom^(D^3) := pow_subset_pow_left M.base (c.v.s.pad (as hu) (h.pow (by decide)))
  have wp : w ∈ M.P.dom^(D^3) := pow_subset_pow_left M.base (c.v.s.pad (ub hw)
    ((h.sd (by decide)).trans (h.pow (by decide))))
  have m := mixed_twist M h up wp (near w (spin_base c.v.s hw))
  rcases e with rfl|rfl
  · exact m.1
  exact m.2

end BGT.Gap.Squared
