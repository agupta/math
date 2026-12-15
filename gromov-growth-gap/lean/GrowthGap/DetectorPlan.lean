module
public import GrowthGap.SignalProjection

/-! Parameters shared by the paired walks and the product decoder.
The speed bands and number of stages can be chosen independently
of the rank bound. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

structure Plan where
  size : ℕ
  bits : ℕ
  bands : ℕ
  count : ℕ

def Plan.peak (p : Plan) (D : ℕ) := D^p.bands
def Plan.window (p : Plan) (D : ℕ) := (p.peak D)^8

/-- Only inequalities used in a paired walk. -/
structure Sized (p : Plan) (D : ℕ) : Prop where
  big : 4294967296 ≤ p.size
  exp : D = 2^p.bits
  bits_pos : 0 < p.bits
  speed : 1000000 ≤ p.bands
  count_le : p.count ≤ D
  small : ∀ {a : ℕ}, a ≤ 100000 → p.size^a ≤ D

def relativePlan (u : ℕ) : Plan := ⟨u,bits u,u^8,u^30⟩

theorem Frame.sized {u D : ℕ} (h : Frame u D) : Sized (relativePlan u) D where
  big := h.big
  exp := h.exp
  bits_pos := h.bits_pos
  speed := (by have := h.big; omega : 1000000 ≤ u).trans (h.u_pow (by decide))
  count_le := h.small (by decide)
  small := h.small

namespace Sized

variable {u : Plan} {D i k : ℕ} (h : Sized u D)
include h

theorem large : 4294967296 ≤ D := h.big.trans (by simpa using h.small (by decide : 1 ≤ 100000))
theorem dp : 0 < D := by have := h.large; omega
theorem dt : 2 ≤ D := by have := h.large; omega
theorem rlarge : 4294967296 ≤ (D:ℝ) := by exact_mod_cast h.large
theorem rdp : 0 < (D:ℝ) := Nat.cast_pos.mpr h.dp
theorem rd1 : 1 ≤ (D:ℝ) := by linarith only [h.rlarge]
theorem rsmall {a : ℕ} (le : a ≤ 100000) : (u.size:ℝ)^a ≤ D := by exact_mod_cast h.small le
theorem prec_pos (i : ℕ) : 0 < precision D i := by
  have := speed_pos i
  have := h.rdp
  unfold precision
  positivity

theorem max_pow (le : k ≤ 1000000) : D^k ≤ u.peak D :=
  Nat.pow_le_pow_right h.dp (le.trans h.speed)

theorem max_le : D ≤ u.peak D := by simpa using h.max_pow (by decide : 1 ≤ 1000000)
theorem max_pos : 0 < u.peak D := h.dp.trans_le h.max_le
theorem radius_pow (le : k ≤ 1000000) : D^k ≤ u.window D :=
  (h.max_pow le).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)

theorem speed_bound (hi : i ≤ u.bits*u.bands) : 2^i ≤ u.peak D := by
  rw [Plan.peak,h.exp,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hi

theorem speed_real (hi : i ≤ u.bits*u.bands) : Walks.speed i ≤ (u.peak D:ℝ) := by
  unfold Walks.speed
  exact_mod_cast h.speed_bound hi

theorem blend_short {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
    (s : Alphabet S) (inc : T ⊆ S^(u.peak D)) (B : Choice T) (i : ℕ) :
    (B.law.blend (ambient s) i).dom ⊆ S^(u.peak D) := by
  rw [blend_dom]
  exact union_subset inc (pow_subset_pow_right s.unit (h.dt.trans h.max_le))

end Sized
end BGT.Gap
