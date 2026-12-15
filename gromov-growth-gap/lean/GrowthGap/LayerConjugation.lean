module
public import GrowthGap.LayerDepth
public import Mathlib.GroupTheory.Abelianization.Defs

/-! The conjugation action on an abelian layer, in ambient notation. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup Module LinearLength
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {H J : Subgroup G}

abbrev Layer (H : Subgroup G) := Additive (Group.Abelianization H)

def symbol (x : H) : Layer H := Additive.ofMul (Group.Abelianization.of x)

theorem symbol_surj (H : Subgroup G) : Function.Surjective (symbol (H := H)) := by
  intro x
  obtain ⟨y,hy⟩ := QuotientGroup.mk_surjective (s := _root_.commutator H) x.toMul
  exact ⟨y,congrArg Additive.ofMul hy⟩

theorem symbol_mul (x y : H) : symbol (x*y) = symbol x + symbol y := by
  rw [symbol,map_mul,ofMul_mul]; rfl

theorem symbol_inv (x : H) : symbol x⁻¹ = -symbol x := by
  rw [symbol,map_inv,ofMul_inv]; rfl

theorem symbol_one : symbol (1 : H) = 0 := by
  rw [symbol,map_one]; rfl

theorem symbol_span {X : Set G} (gen : Subgroup.closure X = H) :
    Submodule.span ℤ (symbol '' {x : H | x.val ∈ X}) = ⊤ := by
  let C := Submodule.span ℤ (symbol '' {x : H | x.val ∈ X})
  apply top_unique
  intro a _
  obtain ⟨x,rfl⟩ := symbol_surj H a
  have hx : x.val ∈ Subgroup.closure X := gen.symm ▸ x.property
  have le := gen.le
  change symbol (⟨x.val,le hx⟩ : H) ∈ C
  apply Subgroup.closure_induction (p := fun g hg => symbol (⟨g,le hg⟩ : H) ∈ C) _ _ _ _ hx
  · intro g hg
    exact Submodule.subset_span (Set.mem_image_of_mem _ (show (⟨g,le (subset_closure hg)⟩ : H) ∈
      {x : H | x.val ∈ X} from hg))
  · change symbol (1 : H) ∈ C
    rw [symbol_one]
    exact C.zero_mem
  · intro x y hx hy a b
    change symbol ((⟨x,le hx⟩ : H)*⟨y,le hy⟩) ∈ C
    rw [symbol_mul]
    exact C.add_mem a b
  · intro x hx a
    change symbol (⟨x,le hx⟩ : H)⁻¹ ∈ C
    rw [symbol_inv]
    exact C.neg_mem a

variable [H.Normal]

def actionMap (H : Subgroup G) [H.Normal] (g : G) : End ℤ (Layer H) :=
  (MonoidHom.toAdditive (Group.Abelianization.map (conjugation H g).toMonoidHom)).toIntLinearMap

theorem actionMap_symbol (g : G) (x : H) :
    actionMap H g (symbol x) = symbol (conjugation H g x) :=
  congrArg Additive.ofMul (Group.Abelianization.map_of _ _)

def action (H : Subgroup G) [H.Normal] : Representation ℤ G (Layer H) where
  toFun := actionMap H
  map_one' := by
    ext x
    obtain ⟨y,rfl⟩ := symbol_surj H x
    rw [actionMap_symbol,map_one]
    rfl
  map_mul' g h := by
    ext x
    obtain ⟨y,rfl⟩ := symbol_surj H x
    rw [mul_apply_eq_comp,actionMap_symbol,actionMap_symbol,actionMap_symbol,map_mul]
    rfl

theorem action_symbol (g : G) (x : H) :
    action H g (symbol x) = symbol (conjugation H g x) := actionMap_symbol g x

theorem action_inner (H : Subgroup G) [H.Normal] : H ≤ (action H).ker := by
  intro g hg
  let a : H := ⟨g,hg⟩
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := symbol_surj H x
  rw [action_symbol,one_apply_eq_self,show conjugation H g y = a*y*a⁻¹ from rfl,
    symbol_mul,symbol_mul,symbol_inv]
  abel

theorem action_central (le : J ≤ (action H).ker) : ⁅J,H⁆ ≤ ⁅H,H⁆ := by
  apply commutator_le.mpr
  intro g hg h hh
  let a : H := ⟨h,hh⟩
  have eq := congrArg (fun f : End ℤ (Layer H) => f (symbol a))
    (MonoidHom.mem_ker.mp (le hg))
  change action H g (symbol a) = symbol a at eq
  rw [action_symbol] at eq
  rw [← map_subtype_commutator]
  refine ⟨conjugation H g a * a⁻¹,?_,rfl⟩
  change conjugation H g a * a⁻¹ ∈ _root_.commutator H
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,
    show Group.Abelianization.of (conjugation H g a) = Group.Abelianization.of a from
      congrArg Additive.toMul eq,mul_inv_cancel]

end BGT.Layers
