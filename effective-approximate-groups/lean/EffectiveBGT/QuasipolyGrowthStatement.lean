module
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Direct relative one-scale growth consequences. All logarithms
are natural. The second exponent uses the small ball of the chart
before extraction of a normal-form progression. -/

@[expose] public section
namespace BGT
open scoped Pointwise

def QuasipolyGrowth (D : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1:G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S^R).card:ℝ) ≤ (R:ℝ)^((Real.log R)^((1:ℝ)/D) / 68719476736) * S.card →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

def Corollary14Quasipoly : Prop := QuasipolyGrowth 23120000
def Corollary14Chart : Prop := QuasipolyGrowth 11560000

end BGT
