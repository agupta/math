module
public import GrowthGap.SolvableCentral

/-! When all abelian normal subgroups are central, the center of every
normal subgroup acts by scalars in a faithful irreducible representation. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  {N : Subgroup G} {ρ : Representation K G V}

def CentralAbelian (G : Type) [Group G] : Prop :=
  ∀ E : Subgroup G, E.Normal → IsMulCommutative E → E ≤ center G

theorem CentralAbelian.center_le [N.Normal] (c : CentralAbelian G)
    {x : N} (hx : x ∈ center N) : x.val ∈ center G := by
  let L : Subgroup G := N ⊓ centralizer (N : Set G)
  have ab : IsMulCommutative L :=
    le_centralizer_iff_isMulCommutative.mp (fun _ ha _ hb => ha.2 _ hb.1)
  apply c L inferInstance ab
  refine ⟨x.property,?_⟩
  intro y hy
  exact congrArg (fun z : N => z.val) (mem_center_iff.mp hx ⟨y,hy⟩)

theorem SimpleSpace.centerActs [N.Normal] [FiniteDimensional K V] [Nontrivial V]
    [IsAlgClosed K] (u : SimpleSpace ρ) (faith : Function.Injective ρ)
    (c : CentralAbelian G) : Nonempty (CenterActs (ρ.comp N.subtype)) := by
  let τ := ρ.comp N.subtype
  have act (a : center N) : ∃ t : K, ∀ v, τ a.val v = t • v := by
    refine u.schur _ ?_
    intro g
    change ρ a.val.val * ρ g = ρ g * ρ a.val.val
    rw [← map_mul,← map_mul,mem_center_iff.mp (c.center_le a.property) g]
  choose χ scal using act
  obtain ⟨v,nz⟩ := exists_ne (0:V)
  let z : center N →* K :=
    { toFun := χ
      map_one' := by
        change χ 1 = 1
        apply smul_left_injective K nz
        change χ 1 • v = (1:K) • v
        rw [← scal,one_smul,coe_one,map_one,one_apply_eq_self]
      map_mul' := fun a b => by
        apply smul_left_injective K nz
        change χ (a*b) • v = (χ a*χ b) • v
        rw [← scal,coe_mul,map_mul,mul_apply_eq_comp,scal,scal,mul_smul] }
  have inj : Function.Injective z := by
    intro a b eq
    apply Subtype.ext
    apply Subtype.ext
    apply faith
    change τ a.val = τ b.val
    apply LinearMap.ext
    intro w
    rw [scal,scal,show χ a = χ b from eq]
  exact ⟨z,inj,scal⟩

theorem centralizer_stable {A : Subgroup N} (ρ : Representation K G V) (χ : A → K) :
    Stable (ρ.comp (centralizer (N : Set G)).subtype)
      (weight ((ρ.comp N.subtype).comp A.subtype) χ) := by
  intro x v hv
  apply weight_mem.mpr
  intro a
  change ρ a.val.val (ρ x.val v) = χ a • ρ x.val v
  have e : ρ a.val.val v = χ a • v := weight_mem.mp hv a
  rw [← mul_apply_eq_comp,← map_mul,x.property _ a.val.property,map_mul,mul_apply_eq_comp,e,map_smul]

end BGT.LinearLength
