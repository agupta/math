module
public import GrowthGap.SolvableIrred
public import GrowthGap.SolvableLengthStatement
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Pass to a faithful image for the irreducible factor and extend
scalars for the main induction. Both operations preserve dimension. -/

@[expose] public noncomputable section
namespace BGT
namespace LinearLength
open Subgroup Module Classical

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

def imageRep (ρ : Representation K G V) : Representation K ρ.asGroupHom.range V :=
  (Units.coeHom _).comp ρ.asGroupHom.range.subtype

theorem image_faithful (ρ : Representation K G V) : Function.Injective (imageRep ρ) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem pull_image (ρ : Representation K G V) {i : ℕ}
    (h : Subgroup.derivedSeries ρ.asGroupHom.range i ≤ (imageRep ρ).ker) :
    Subgroup.derivedSeries G i ≤ ρ.ker := fun _ hx =>
  h (Subgroup.map_derivedSeries_le_derivedSeries ρ.asGroupHom.rangeRestrict i
    (mem_map_of_mem ρ.asGroupHom.rangeRestrict hx))

variable [FiniteDimensional K V] [Group.IsSolvable G]

theorem middle [Finite G] [IsAlgClosed K] {n : ℕ} (sm : Smaller n) : Middle G K n := by
  intro U _ _ _ τ le u
  let : Finite τ.asGroupHom.range := Finite.of_surjective _ τ.asGroupHom.rangeRestrict_surjective
  let : Group.IsSolvable τ.asGroupHom.range := Group.isSolvable_of_surjective τ.asGroupHom.rangeRestrict_surjective
  apply pull_image τ
  apply irreducible _ (image_faithful τ) (sm.mono le)
  exact fun W s => u W fun g => s (τ.asGroupHom.rangeRestrict g)

theorem extend (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L : Type) [Field L] [Algebra K L] :
    ∃ f : End K V →* End L (Fin (finrank K V) → L), Function.Injective f := by
  let b := finBasis K V
  let a := (LinearMap.toMatrixAlgEquiv b)
  let e := (algebraMap K L).mapMatrix (m := Fin (finrank K V))
  let t := Matrix.toLinAlgEquiv' (n := Fin (finrank K V)) (R := L)
  refine ⟨t.toMonoidHom.comp (e.toMonoidHom.comp a.toMonoidHom),?_⟩
  intro x y he
  apply a.injective
  ext i j
  apply (algebraMap K L).injective
  exact congrArg (fun M => M i j) (show e (a x) = e (a y) from t.injective he)

theorem induction_step [Finite G] (ρ : Representation K G V)
    (sm : Smaller (finrank K V)) : Subgroup.derivedSeries G (cost (finrank K V)) ≤ ρ.ker := by
  let L := AlgebraicClosure K
  let W := Fin (finrank K V) → L
  obtain ⟨f,inj⟩ := extend K V L
  let τ : Representation L G W := f.comp ρ
  have eq : finrank L W = finrank K V := by rw [finrank_pi,Fintype.card_fin]
  have s : Smaller (finrank L W) := eq.symm ▸ sm
  have h := flag τ s (middle s)
  rw [eq] at h
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply inj
  exact (MonoidHom.mem_ker.mp (h hx)).trans f.map_one.symm

theorem all_smaller (n : ℕ) : Smaller n := by
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro K G V _ _ _ _ _ _ _ ρ lt
    exact induction_step ρ (ih.mono (Nat.le_of_lt_succ lt))

theorem finite_action {ρ : Representation K G V} [Finite ρ.asGroupHom.range] :
    Subgroup.derivedSeries G (cost (finrank K V)) ≤ ρ.ker := by
  let : Group.IsSolvable ρ.asGroupHom.range := Group.isSolvable_of_surjective ρ.asGroupHom.rangeRestrict_surjective
  exact pull_image ρ (induction_step _ (all_smaller _))

end LinearLength

theorem solvableLinearLength : SolvableLinearLength :=
  fun _ _ _ _ _ _ _ _ _ _ ρ => LinearLength.induction_step ρ (LinearLength.all_smaller _)

end BGT
