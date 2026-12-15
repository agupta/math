module
public import EffectiveBGT.LayerCentral

/-! Elements whose action on T is trivial modulo a specified term
of the upper central series. We use only commutators with generators
to define the coordinates. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup Classical
open scoped Pointwise commutatorElement IsMulCommutative

variable {W H : Type} [Group W] [Group H] {S T : Finset W} {i r n : ℕ} {x y : W}
  {π : W →* H}

def level (T : Finset W) (i : ℕ) : Subgroup W :=
  let f := QuotientGroup.mk' (upperCentralSeries W i)
  (centralizer (f '' (T:Set W))).comap f

theorem mem_level : x ∈ level T i ↔ ∀ t ∈ T, ⁅x,t⁆ ∈ upperCentralSeries W i := by
  rw [level,mem_comap,mem_centralizer_iff]
  constructor
  · intro h t ht
    exact Global.comm_mem.mpr (h _ ⟨_,ht,rfl⟩).symm
  rintro h _ ⟨t,ht,rfl⟩
  exact (Global.comm_mem.mp (h t ht)).symm

theorem level_mono (T : Finset W) : Monotone (level T) :=
  fun _ _ le _ hx => mem_level.mpr (fun t ht =>
    upperCentralSeries_mono W le (mem_level.mp hx t ht))

theorem level_zero : x ∈ level T 0 ↔ ∀ t ∈ T, ⁅x,t⁆ = 1 := mem_level

theorem level_top (T : Finset W) (h : upperCentralSeries W r = ⊤) : level T r = ⊤ :=
  top_unique (fun _ _ => mem_level.mpr (by rw [h]; intros; trivial))

theorem level_drop (h : x ∈ level T (i+1)) (hy : y ∈ T) : ⁅x,y⁆ ∈ level T i :=
  mem_level.mpr (fun t _ => mem_upperCentralSeries_succ_iff.mp (mem_level.mp h y hy) t)

abbrev Label (S T : Finset W) (i : ℕ) := ↥T × Path S i → center W

def coordinate (S T : Finset W) (i : ℕ) (x : W) : Label S T i :=
  if h : x ∈ level T (i+1) then
    fun u => ⟨_,central (mem_level.mp h u.1.val u.1.property) u.2⟩
  else 1

theorem coord (h : x ∈ level T (i+1)) (t : ↥T) (p : Path S i) :
    (coordinate S T i x (t,p)).val = test S i ⁅x,t.val⁆ p := by
  rw [coordinate,dite_eq_left h]

theorem coord_mul (a : x ∈ level T (i+1)) (b : y ∈ level T (i+1)) :
    coordinate S T i (x*y) = coordinate S T i x * coordinate S T i y := by
  funext u
  obtain ⟨t,p⟩ := u
  apply Subtype.ext
  rw [Pi.mul_apply,Subgroup.coe_mul,coord ((level T _).mul_mem a b),coord a,coord b]
  have h := mem_level.mp a t.val t.property
  have k := mem_level.mp b t.val t.property
  exact (test_step h k p).trans (test_mul h k p)

theorem coord_ker (gen : closure (S:Set W) = ⊤) (a : x ∈ level T (i+1)) :
    coordinate S T i x = 1 ↔ x ∈ level T i := by
  rw [mem_level]
  constructor
  · intro e t ht
    apply (detect gen).mp
    intro p
    rw [← coord a (⟨t,ht⟩ : ↥T) p,e]
    rfl
  intro h
  funext u
  obtain ⟨t,p⟩ := u
  apply Subtype.ext
  rw [coord a]
  exact (detect gen).mpr (h t.val t.property) p

theorem coord_layer (gen : closure (S:Set W) = ⊤) (h : π.ker ≤ level T 0) (i : ℕ) :
    Layer π (level T (i+1)) (level T i) (coordinate S T i) :=
  ⟨level_mono T (Nat.le_succ i),h.trans (level_mono T (Nat.zero_le _)),
    coord_mul,fun hx => coord_ker gen hx⟩

variable [DecidableEq W]

def BoundedTests (S T : Finset W) (r m : ℕ) : Prop :=
  ∀ i < r, ∀ t ∈ T, ∀ p : Path S i, ∀ a g : W,
    (∀ n : ℕ, ∃ x ∈ S^m, test S i ⁅x,t⁆ p = a*g^n) → g = 1

theorem BoundedTests.chain (gen : closure (S:Set W) = ⊤) (h : π.ker ≤ level T 0)
    (b : BoundedTests S T r n) : Chain π (level T) S r n := by
  intro i hi
  refine ⟨Label S T i,inferInstance,inferInstance,coordinate S T i,coord_layer gen h i,?_⟩
  intro Z hz a g p
  funext u
  obtain ⟨t,d⟩ := u
  apply Subtype.ext
  apply b i hi t.val t.property d (a (t,d)).val
  intro j
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (p j)
  refine ⟨x,hz.cost hx,?_⟩
  rw [← coord (hz.inside hx) t d,e,Pi.mul_apply,Pi.pow_apply,Subgroup.coe_mul,Subgroup.coe_pow]

end BGT.Layers
