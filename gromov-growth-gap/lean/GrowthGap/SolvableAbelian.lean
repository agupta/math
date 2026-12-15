module
public import GrowthGap.SolvableOrbit

/-! A nonscalar abelian normal subgroup gives a proper inertia
subgroup. Its index is charged against the decrease in dimension. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} {E : Subgroup G}

theorem scalar_center (faith : Function.Injective ρ) {x : G} {c : K}
    (sc : ∀ v, ρ x v = c • v) : x ∈ center G := by
  apply mem_center_iff.mpr
  intro g
  apply faith
  apply LinearMap.ext
  intro v
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,sc,sc,map_smul]

theorem SimpleSpace.proper [E.Normal] (u : SimpleSpace ρ) (faith : Function.Injective ρ)
    (out : ¬ E ≤ center G) {χ : E → K} (ne : weight (ρ.comp E.subtype) χ ≠ ⊥) :
    inertia E χ ≠ ⊤ := by
  intro eq
  have stable : Stable ρ (weight (ρ.comp E.subtype) χ) := by
    intro g
    exact inertia_stable ρ χ ⟨g,by rw [eq]; trivial⟩
  have top := u _ stable ne
  apply out
  intro x hx
  exact scalar_center faith (c := χ ⟨x,hx⟩) (fun v =>
    weight_mem.mp (show v ∈ weight (ρ.comp E.subtype) χ by rw [top]; trivial) ⟨x,hx⟩)

theorem SimpleSpace.abelian [Finite G] [Group.IsSolvable G] [FiniteDimensional K V]
    [Nontrivial V] [IsAlgClosed K] [E.Normal] [IsMulCommutative E]
    (u : SimpleSpace ρ) (faith : Function.Injective ρ)
    (sm : Smaller (finrank K V)) (out : ¬ E ≤ center G) :
    Subgroup.derivedSeries G (cost (finrank K V) - 2) ≤ ρ.ker := by
  obtain ⟨χ,ne⟩ := weight_exists (ρ.comp E.subtype)
  have size := orbit_size ρ χ
  have proper := u.proper faith out ne
  have pos := Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr ne)
  have lt := (lt_mul_of_one_lt_left pos (one_lt_index_of_ne_top proper)).trans_le size
  obtain ⟨i,le,bd⟩ := sm.stabilizer proper pos size
  exact u.kill sm (inertia_stable ρ χ) ne lt le bd

end BGT.LinearLength
