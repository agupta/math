module
public import GrowthGap.SolvablePerm
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Simultaneous eigenvectors, and propagation from a nonzero fixed
space in an irreducible representation. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} {W : Submodule K V} {n i : ℕ}

theorem SimpleSpace.normal_fix (u : SimpleSpace ρ) (N : Subgroup G) [N.Normal]
    (ne : W ≠ ⊥) (fix : ∀ g ∈ N, ∀ x ∈ W, ρ g x = x) : N ≤ ρ.ker := by
  let L : Submodule K V := ⨅ g : N, LinearMap.ker (ρ g.val - 1)
  have spec (v : V) : v ∈ L ↔ ∀ g ∈ N, ρ g v = v := by
    simp only [L,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
      one_apply_eq_self,sub_eq_zero,Subtype.forall]
  have sub : W ≤ L := fun x hx => (spec x).mpr fun g hg => fix g hg x hx
  have stable : Stable ρ L := by
    intro g x hx
    apply (spec _).mpr
    intro a ha
    have d := (spec x).mp hx _ (Subgroup.Normal.conj_mem (H := N) _ ha g⁻¹)
    have e : a*g = g*(g⁻¹*a*(g⁻¹)⁻¹) := by group
    rw [← mul_apply_eq_comp,← map_mul,e,map_mul,mul_apply_eq_comp,d]
  have top := u L stable (fun e => ne (le_bot_iff.mp (sub.trans e.le)))
  intro g hg
  exact ker_iff.mpr fun x => (spec x).mp (by rw [top]; trivial) _ hg

theorem SimpleSpace.kill [Finite G] [Group.IsSolvable G] [FiniteDimensional K V]
    (u : SimpleSpace ρ) (sm : Smaller (finrank K V))
    {H : Subgroup G} (t : Stable (ρ.comp H.subtype) W)
    (ne : W ≠ ⊥) (lt : finrank K W < finrank K V)
    (le : Subgroup.derivedSeries G i ≤ H) (bd : i+cost (finrank K W)+2 ≤ cost (finrank K V)) :
    Subgroup.derivedSeries G (cost (finrank K V)-2) ≤ ρ.ker := by
  apply (Subgroup.derivedSeries_antitone G
    (by omega : i+cost (finrank K W) ≤ cost (finrank K V)-2)).trans
  apply u.normal_fix _ ne
  intro g hg x hx
  obtain ⟨y,hy,rfl⟩ := restrict_derived le _ hg
  exact t.fix (sm t.onSpace lt hy) hx

theorem SimpleSpace.schur [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    (s : SimpleSpace ρ) (f : End K V) (comm : ∀ g, Commute f (ρ g)) :
    ∃ c : K, ∀ v, f v = c • v := by
  obtain ⟨c,hc⟩ := f.exists_eigenvalue
  have t : Stable ρ (f.eigenspace c) := by
    intro g x hx
    rw [Submodule.mem_comap,End.mem_eigenspace_iff,← mul_apply_eq_comp,(comm g).eq,mul_apply_eq_comp,
      End.mem_eigenspace_iff.mp hx,map_smul]
  have e := s _ t hc
  exact ⟨c,fun x => End.mem_eigenspace_iff.mp (by rw [e]; trivial)⟩

def weight (ρ : Representation K G V) (χ : G → K) : Submodule K V :=
  ⨅ g : G, End.eigenspace (ρ g) (χ g)

theorem weight_mem {χ : G → K} {v : V} :
    v ∈ weight ρ χ ↔ ∀ g : G, ρ g v = χ g • v := by
  simp only [weight,Submodule.mem_iInf,End.mem_eigenspace_iff]

theorem weight_exists [IsMulCommutative G] [IsAlgClosed K] [FiniteDimensional K V]
    [Nontrivial V] (ρ : Representation K G V) : ∃ χ : G → K, weight ρ χ ≠ ⊥ := by
  let : CommGroup G := IsMulCommutative.instCommGroup
  obtain ⟨W,t,ne,s⟩ := simple_subspace ρ finrank_pos
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have : Nontrivial W := ⟨⟨⟨v,hv⟩,0,fun e => nz (congrArg (fun w : W => w.val) e)⟩⟩
  have ex (g : G) := s.schur (t.onSpace g) (fun h => by
    rw [Commute,SemiconjBy,← map_mul,← map_mul,mul_comm])
  choose χ act using ex
  have mem : v ∈ weight ρ χ := weight_mem.mpr fun g =>
    congrArg (fun w : W => w.val) (act g ⟨v,hv⟩)
  exact ⟨χ,fun e => nz (show v ∈ (⊥ : Submodule K V) by rwa [← e])⟩

theorem weight_independent [IsMulCommutative G] (ρ : Representation K G V) :
    iSupIndep (weight ρ) := by
  let : CommGroup G := IsMulCommutative.instCommGroup
  have comm (g h : G) : Commute (ρ g) (ρ h) := by
    rw [Commute,SemiconjBy,← map_mul,← map_mul,mul_comm]
  apply (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun g => ρ g)
    (fun g h => End.mapsTo_maxGenEigenspace_of_comm (comm h g))).mono
  exact fun _ => iInf_mono fun _ => End.eigenspace_le_maxGenEigenspace

end BGT.LinearLength
