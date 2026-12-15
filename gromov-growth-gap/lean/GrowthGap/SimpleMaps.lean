module
public import GrowthGap.SimpleFactor
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Distinct simple kernels can be separated simultaneously. -/

@[expose] public noncomputable section
namespace BGT.Factors
open scoped commutatorElement
open Subgroup Classical

variable {G T : Type} [Group G] [Group T] {q f : G →* T} {A B : Subgroup G}

def Full (T : Type) [Group T] := ⁅(⊤ : Subgroup T),(⊤ : Subgroup T)⁆ = ⊤

theorem image_top (sur : Function.Surjective q) : (⊤ : Subgroup G).map q = ⊤ :=
  (MonoidHom.range_eq_map _).symm.trans (MonoidHom.range_eq_top.mpr sur)

theorem kernel_ne [Nontrivial T] (sur : Function.Surjective q) : q.ker ≠ ⊤ := by
  intro t
  obtain ⟨x,ne⟩ := exists_ne (1 : T)
  obtain ⟨y,rfl⟩ := sur x
  exact ne (MonoidHom.mem_ker.mp (show y ∈ q.ker by rw [t]; trivial))

theorem normal_detect [IsSimpleGroup T] (sur : Function.Surjective q)
    (n : A.Normal) (le : q.ker ≤ A) (ne : A ≠ ⊤) : A = q.ker := by
  rcases (n.map q sur).eq_bot_or_eq_top with h|h
  · exact le_antisymm ((Subgroup.map_eq_bot_iff _).mp h) le
  apply (ne _).elim
  rw [← sup_eq_left.mpr le,← comap_map_eq,h,comap_top]

theorem other_image [IsSimpleGroup T] (sur : Function.Surjective q)
    (onto : Function.Surjective f) (ne : f.ker ≠ q.ker) : f.ker.map q = ⊤ := by
  rcases ((show f.ker.Normal from inferInstance).map q sur).eq_bot_or_eq_top with h|h
  · exact (ne (normal_detect onto inferInstance ((Subgroup.map_eq_bot_iff _).mp h)
      (kernel_ne sur)).symm).elim
  exact h

theorem image_bracket (perf : Full T) (a : A.map q = ⊤) (b : B.map q = ⊤) :
    (⁅A,B⁆).map q = ⊤ := by rw [map_commutator,a,b]; exact perf

theorem image_inf (perf : Full T) [A.Normal] [B.Normal] (a : A.map q = ⊤) (b : B.map q = ⊤) :
    (A ⊓ B).map q = ⊤ :=
  top_unique ((image_bracket perf a b).ge.trans (Subgroup.map_mono (commutator_le_inf _ _)))

variable {ι : Type} {p : ι → G →* T}

def simultaneous (p : ι → G →* T) : G →* (ι → T) where
  toFun g i := p i g
  map_one' := funext fun i => (p i).map_one
  map_mul' x y := funext fun i => (p i).map_mul x y

theorem simultaneous_surj [IsSimpleGroup T] [Finite ι] (perf : Full T)
    (sur : ∀ i, Function.Surjective (p i))
    (distinct : Function.Injective fun i => (p i).ker) :
    Function.Surjective (simultaneous p) := by
  let := Fintype.ofFinite ι
  have separate (i : ι) (s : Finset ι) (out : i ∉ s) :
      ∃ U : Subgroup G, U.Normal ∧ U.map (p i) = ⊤ ∧ ∀ j ∈ s, U ≤ (p j).ker := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤,inferInstance,image_top (sur i),by simp⟩
    | @insert j s hj ih =>
      have ne : j ≠ i := fun e => out (Finset.mem_insert.mpr (.inl e.symm))
      obtain ⟨U,n,a,all⟩ := ih (fun h => out (Finset.mem_insert_of_mem h))
      exact ⟨(p j).ker ⊓ U,inferInstance,
        image_inf perf (other_image (sur i) (sur j) (fun e => ne (distinct e))) a,
        fun k h => (Finset.mem_insert.mp h).elim
          (fun e => e.symm ▸ inf_le_left) (fun t => inf_le_right.trans (all k t))⟩
  intro v
  have realize (s : Finset ι) : ∃ g : G, ∀ i ∈ s, p i g = v i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,a⟩ := ih
      obtain ⟨U,_,e,b⟩ := separate i s hi
      have mem : v i * (p i x)⁻¹ ∈ U.map (p i) := by rw [e]; trivial
      obtain ⟨y,hy,t⟩ := mem
      refine ⟨y*x,?_⟩
      intro j hj
      rw [map_mul]
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [t,inv_mul_cancel_right]
      rw [MonoidHom.mem_ker.mp (b _ h hy),one_mul,a j h]
  obtain ⟨x,hx⟩ := realize Finset.univ
  exact ⟨x,funext (fun i => hx _ (Finset.mem_univ _))⟩

end BGT.Factors
