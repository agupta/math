module
public import EffectiveBGT.PatchBuild

/-! The projection used for the growth bound remembers exactly
the action on the small test elements. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Classical Finset Subgroup Local Local.Paths
open scoped Pointwise

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ : ℝ} {M N r n : ℕ} (P : Patch R ρ H)

abbrev S := P.ball 1
abbrev T (N : ℕ) := P.ball (1/N)

theorem one_le : (1:ℝ)/N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with e|p
  · simp [e]
  exact div_le_self zero_le_one (by exact_mod_cast p)

theorem incl (N : ℕ) : P.T N ⊆ P.S := P.mono one_le

theorem sym : ∀ a ∈ P.S, a⁻¹ ∈ P.S := fun _ h => P.inv h le_rfl

theorem stable (N : ℕ) : Stable P.S (P.T N) := by
  intro x hx y hy
  have a := P.bracket hx hy le_rfl one_le
  rwa [one_mul] at a

instance acts_normal (N : ℕ) : (level (P.T N) 0).Normal := (P.stable N).normal P.gen P.sym

abbrev Action (N : ℕ) := P.W ⧸ level (P.T N) 0
abbrev label (N : ℕ) : P.W →* P.Action N := QuotientGroup.mk' _

theorem label_eq {x y : P.W} (e : ∀ t ∈ P.T N, x*t*x⁻¹ = y*t*y⁻¹) :
    P.label N x = P.label N y := by
  apply QuotientGroup.eq.mpr
  apply level_zero.mpr
  intro t ht
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  calc
    _ = x⁻¹*(y*t*y⁻¹)*y := by group
    _ = _ := by rw [← e _ ht]; group

structure Ready (r M N : ℕ) : Prop where
  top : upperCentralSeries P.W r = ⊤
  large : 9*cost (4^r*M) r ≤ N
  digits : 1+2*r ≤ N

namespace Ready
variable {P} (h : P.Ready r M N)
include h

theorem pos : 0 < N := by have := h.digits; omega

theorem test {x t : P.W} (hx : x ∈ P.S^n) (len : n ≤ M) (ht : t ∈ P.T N) :
    x*t*x⁻¹ ∈ P.S := by
  have ok : cost n r ≤ N :=
    (cost_mono (len.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4^r))) le_rfl).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 9)).trans h.large)
  have f := (P.gauge h.pos).motion (x := x) (y := t) h.top
    (by rwa [P.gauge_top]) (by rwa [P.gauge_one]) ok
  have a := (P.gauge h.pos).mono ok f
  rwa [P.gauge_top] at a

theorem digit : (P.T N)^r ⊆ P.S := by
  have a := ((P.gauge h.pos).small_power h.digits).trans ((P.gauge h.pos).mono h.digits)
  rwa [P.gauge_one,P.gauge_top] at a

theorem growth {X : Finset P.W} (l : n ≤ M) (a : X ⊆ P.S^n) (p : 1 ≤ n) (le : r ≤ n) :
    2^steps (P.T N) r * mass (P.label N) X ≤ mass (P.label N) (X*(P.T N)^r*X) := by
  have lim : 9*cost (4^r*n) r ≤ N :=
    (Nat.mul_le_mul_left _ (cost_mono (Nat.mul_le_mul_left _ l) le_rfl)).trans h.large
  have b := (P.gauge h.pos).bounded h.top lim
  rw [P.gauge_top,P.gauge_one] at b
  exact b.growth P.gen h.top (QuotientGroup.ker_mk' _) (P.unit (by positivity))
    (P.incl N) P.sym p le a

theorem upper : upperCentralSeries (span (P.T N)) (steps (P.T N) r+1) = ⊤ :=
  (P.stable N).class_bound (P.incl N) h.top

end Ready
end BGT.Layers.Patch
