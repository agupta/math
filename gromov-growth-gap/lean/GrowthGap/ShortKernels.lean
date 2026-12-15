module
public import GrowthGap.CentralSchur
public import GrowthGap.ForestTree

/-! Generating the kernel cheaply suffices even for very large quotients. -/

@[expose] public noncomputable section
namespace BGT.Forest
open Finset Subgroup Gap
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {K A P : Subgroup G} {S : Finset G}
  {m W D r R : ℕ}

def KernelAt (S : Finset G) (D : ℕ) (K : Subgroup G) : Prop :=
  K.FiniteIndex ∧ Node S (2*D+1) K

theorem Room.kernel (v : Room S m W) (a : Admissible K D) : KernelAt S D K := by
  have n : (gen S).Normal := v.top.symm ▸ (inferInstance : (⊤ : Subgroup G).Normal)
  have c := a.2 S v.s n
  rw [v.top,top_inf_eq] at c
  exact ⟨Covers.finiteIndex ⟨_,c⟩,v.leaf a le_rfl⟩

theorem Room.cross_short (v : Room S m W) (x : Node S r K)
    (fi : (K.subgroupOf A).FiniteIndex) (mr : m ≤ r) (w : 8*r ≤ W) (long : W ≤ R)
    (a : Node S r A) (z : Node S W P) (built : Built S R (⁅A,K⁆ ⊔ P)) :
    Built S R (A ⊔ P) := by
  letI := a.norm
  letI := z.norm
  letI := x.norm
  have mix : Node S W ⁅A,K⁆ := v.bracket a x (by omega) le_rfl
  have pure : Node S W ⁅A,A⁆ := v.bracket a a (by omega) le_rfl
  letI := fi
  have ready := built.grow le_sup_right (schur_cover (A := A) (K := K) le_sup_left)
  have low := (pure.join (mix.join z)).mono v.s long
  have high := ((a.mono v.s (by omega : r ≤ W)).join z).mono v.s long
  apply low.abelian high _ _ ready
  · exact sup_le ((commutator_le_left _ _).trans le_sup_left)
      (sup_le_sup (commutator_le_left _ _) le_rfl)
  exact (derived_sup_le le_normalizer_of_normal).trans
    (sup_le_sup le_rfl le_sup_right)

end BGT.Forest
