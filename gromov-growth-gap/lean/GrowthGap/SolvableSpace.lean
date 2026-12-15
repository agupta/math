module
public import GrowthGap.SolvableLayers

/-! Reduction to an irreducible middle factor with two smaller outer
factors. The flag costs just two additional derived steps. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} {i j : ℕ}

def Stable (ρ : Representation K G V) (W : Submodule K V) : Prop :=
  ∀ g : G, W ≤ W.comap (ρ g)

def SimpleSpace (ρ : Representation K G V) : Prop :=
  ∀ W : Submodule K V, Stable ρ W → W ≠ ⊥ → W = ⊤

variable {W : Submodule K V}

def Stable.onSpace (h : Stable ρ W) : Representation K G W :=
  (⟨W,fun g _ hx => h g hx⟩ : Subrepresentation ρ).toRepresentation

def Stable.factor (h : Stable ρ W) : Representation K G (V ⧸ W) :=
  ρ.quotient W h

theorem Stable.factor_mk (h : Stable ρ W) (g : G) (v : V) :
    h.factor g (W.mkQ v) = W.mkQ (ρ g v) := rfl

theorem Stable.on_apply (h : Stable ρ W) (g : G) (v : W) :
    (h.onSpace g v).val = ρ g v.val := rfl

theorem ker_iff {g : G} : g ∈ ρ.ker ↔ ∀ x : V, ρ g x = x :=
  ⟨fun h x => by rw [MonoidHom.mem_ker.mp h,one_apply_eq_self],
    fun h => MonoidHom.mem_ker.mpr (LinearMap.ext h)⟩

theorem Stable.fix (h : Stable ρ W) {g : G} (hg : g ∈ h.onSpace.ker)
    {x : V} (hx : x ∈ W) : ρ g x = x :=
  congrArg Subtype.val (ker_iff.mp hg ⟨x,hx⟩)

theorem Stable.diff (h : Stable ρ W) {g : G} (hg : g ∈ h.factor.ker)
    (x : V) : ρ g x - x ∈ W :=
  (Submodule.Quotient.eq W).mp (ker_iff.mp hg (W.mkQ x))

theorem Stable.bound (h : Stable ρ W) (onW : Subgroup.derivedSeries G i ≤ h.onSpace.ker)
    (onQ : Subgroup.derivedSeries G i ≤ h.factor.ker) : Subgroup.derivedSeries G (i+1) ≤ ρ.ker := by
  apply commutator_le.mpr
  intro x hx y hy
  have eq : ρ x * ρ y = ρ y * ρ x := by
    apply LinearMap.ext
    intro v
    have a := h.fix (onW hx) (h.diff (onQ hy) v)
    have b := h.fix (onW hy) (h.diff (onQ hx) v)
    rw [map_sub] at a b
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    rw [sub_eq_iff_eq_add.mp a,sub_eq_iff_eq_add.mp b]
    abel
  rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,eq,
    ← map_mul,← map_mul,← map_mul]
  simp

theorem Stable.subspace {Y : Submodule K W} (s : Stable ρ W)
    (t : Stable s.onSpace Y) : Stable ρ (Y.map W.subtype) := by
  intro g _ hx
  obtain ⟨v,hv,rfl⟩ := hx
  exact ⟨s.onSpace g v,t g hv,rfl⟩

variable [FiniteDimensional K V]

theorem simple_subspace (ρ : Representation K G V) (pos : 0 < finrank K V) :
    ∃ (W : Submodule K V) (s : Stable ρ W), W ≠ ⊥ ∧ SimpleSpace s.onSpace := by
  have ex : ∃ n : ℕ, ∃ U : Submodule K V, Stable ρ U ∧ U ≠ ⊥ ∧ finrank K U = n := by
    have ne : (⊤ : Submodule K V) ≠ ⊥ := by
      intro eq
      have z := Submodule.finrank_eq_zero.mpr eq
      rw [finrank_top] at z
      omega
    exact ⟨_,⊤,fun _ _ _ => Submodule.mem_top,ne,rfl⟩
  obtain ⟨U,h,ne,size⟩ := Nat.find_spec ex
  refine ⟨U,h,ne,?_⟩
  intro Y s nz
  have dim := (Submodule.equivMapOfInjective U.subtype U.injective_subtype Y).finrank_eq
  have yne : Y.map U.subtype ≠ ⊥ := by
    rwa [Ne,← Submodule.finrank_eq_zero,← dim,Submodule.finrank_eq_zero]
  have l := Nat.find_min' ex ⟨_,h.subspace s,yne,rfl⟩
  rw [← dim] at l
  exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top]; omega)

theorem half_space (ρ : Representation K G V) :
    ∃ W : Submodule K V, Stable ρ W ∧ 2*finrank K W ≤ finrank K V ∧
      ∀ Z : Submodule K V, Stable ρ Z → W < Z → finrank K V < 2*finrank K Z := by
  let P := fun n : ℕ => ∃ W : Submodule K V, Stable ρ W ∧ finrank K W = n ∧
    2*finrank K W ≤ finrank K V
  have bot : P 0 := ⟨⊥,fun _ => bot_le,by simp,by simp⟩
  obtain ⟨U,h,size,le⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank K V)) bot
  refine ⟨U,h,le,?_⟩
  intro Z s lt
  by_contra! small
  have a := Nat.le_findGreatest (P := P) Z.finrank_le ⟨Z,s,rfl,small⟩
  have b := Submodule.finrank_lt_finrank_of_lt lt
  omega

end BGT.LinearLength
