module
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Nat.Log

/-! A logarithmic bound for derived length in finite soluble linear groups. -/

@[expose] public section
namespace BGT

/-- Finite soluble images. The representation need not be faithful. -/
def SolvableLinearLength : Prop :=
  ∀ (K G V : Type) [Field K] [Group G] [Finite G] [Group.IsSolvable G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V),
    Subgroup.derivedSeries G (64 * Nat.log 2 (Module.finrank K V) + 4) ≤ ρ.ker

end BGT
