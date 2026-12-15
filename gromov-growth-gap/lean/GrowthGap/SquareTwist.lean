module
public import GrowthGap.SquareDetector
public import GrowthGap.SquareDescent

/-! Enter the range of quadratic contraction for the active law.
At the first commutator only one entry has small rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A X U : Finset G}
  {n D i j t a : ℕ} {x y : G}

set_option exponentiation.threshold 1000000000

namespace Scale
variable (h : Scale n D)
include h

theorem mixed_window : 4*D^3 ≤ (plan n).window D := by
  apply (Nat.mul_le_mul_right _ (by have := h.dlarge; omega : 4 ≤ D)).trans
  rw [← pow_succ']
  exact h.sized.radius_pow (by decide)

theorem mixed_tiny : D*ambientError D ≤ 1/1000 ∧
    4*(D:ℝ)^3*ambientError D ≤ (((D^50:ℕ):ℝ)^150)⁻¹ := by
  have b := h.sized.tiny_gap (by decide : 1 < 8000) (le_rfl : (D:ℝ) ≤ D)
  have f := h.sized.tiny_gap (by decide : 0 < 1)
    (by linarith only [h.rlarge] : 1000 ≤ (D:ℝ))
  have g : tiny D 1 ≤ 1/1000 := by
    simp only [tiny,pow_zero,inv_one] at f
    unfold tiny; linarith only [f]
  refine ⟨b.trans g,?_⟩
  rw [Nat.cast_pow,← pow_mul,mul_assoc]
  exact h.sized.tiny_charge (by decide) (by linarith only [h.rlarge])

theorem double_cost :
    tiny D 6950 + 2*((D^3:ℕ):ℝ)*ambientError D + tiny D 6950 ≤ tiny D 6000 := by
  rw [Nat.cast_pow]
  have z : 4 ≤ (D:ℝ) := by linarith only [h.rlarge]
  have e := h.sized.tiny_gap (by decide : 6000 < 6950) z
  have a := h.sized.tiny_charge (by decide : 3+6950 < 8000) (by linarith : 2 ≤ (D:ℝ))
  change tiny D 6950 + 2*D^3*tiny D 8000 + tiny D 6950 ≤ _
  linarith only [a,e,h.sized.tiny_pos 6950]

end Scale

variable (M : MixedDetector S (plan n) D)

theorem mixed_kernel (v : Small S n D) (ih : Safe (child n)) (rk : M.Z.Q.rank ≤ rank n) :
    ∃ X, Kernel S X n D ∧
      ∀ x ∈ spin S (tier S X (n^2) n) D, M.Z.Near x (tiny D 6950) := by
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
    (by have := h.spin_room; omega)
  rw [Nat.cast_pow,← pow_mul] at rot
  exact rot

theorem mixed_twist (h : Scale n D) (hx : x ∈ M.P.dom^(D^3)) (hy : y ∈ M.P.dom^(D^3))
    (near : M.Z.Near y (tiny D 6950)) :
    M.Z.Near (twist x y 1) (tiny D 6000) ∧ M.Z.Near (twist y x 1) (tiny D 6000) := by
  have room := h.mixed_window
  have yn := M.O.pad hy (by omega : D^3 ≤ (plan n).window D)
  have iy := inv_power M.O.inv hy
  have ny := M.Z.near_inv yn near
  have a := M.Z.near_conj (by omega) (M.O.pad iy (by omega)) hx
    (mem_power_le M.O.unit iy hx (by omega)) ny (M.h.tiny_pos _).le
  have b := M.Z.near_conj (by omega) yn hx
    (mem_power_le M.O.unit hy hx (by omega)) near (M.h.tiny_pos _).le
  constructor
  · rw [show twist x y 1 = x⁻¹*(y⁻¹*x)*y by unfold twist; group]
    exact M.Z.near_mono (M.Z.near_mul
      (mem_power_le M.O.unit (inv_power M.O.inv hx) (mem_power iy hx) (by omega)) yn a near)
        h.double_cost
  rw [show twist y x 1 = y⁻¹*(x⁻¹*(y*x)) by unfold twist; group]
  exact M.Z.near_mono (M.Z.near_mul (M.O.pad iy (by omega))
    (mem_power_le M.O.unit (inv_power M.O.inv hx) (mem_power hy hx) (by omega)) ny b)
      (by rw [add_comm]; exact h.double_cost)

theorem first_near (c : Kernel S X n D)
    (short : pool S A n (j+1) ⊆ S^D) (hj : j+1 ≤ rounds n)
    (near : ∀ x ∈ spin S (tier S X (n^2) n) D, M.Z.Near x (tiny D 6950))
    (l : a ≤ j*band n+12*n^2)
    (hx : x ∈ spin S (first S A (tier S X (n^2) n) n) a) :
    M.Z.Near x (tiny D 6000) := by
  have h := c.v.h
  have r : a+n^2 ≤ (j+1)*band n := by
    have := h.step_offset
    rw [Nat.succ_mul]
    omega
  obtain ⟨u,hu,v,hv,e⟩ := spun_pair (spin_comp c.v.s hx)
  have ua : u ∈ S^D := short (spin_mono c.v.s r hu)
  have vb := spin_mono c.v.s (r.trans (h.pool_room hj)) hv
  have vs := c.spun_size (Nat.le_succ n) (h.pow (by decide : 0 < 2)) vb
  have z := mixed_twist M h (pow_subset_pow_left M.base (c.v.s.pad ua (h.pow (by decide))))
    (pow_subset_pow_left M.base vs) (near _ vb)
  rcases e with rfl|rfl
  · exact z.1
  exact z.2

end BGT.Gap.Squared
