module
public import GrowthGap.ShortChain
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Working inside a subgroup of the original ambient group. A quotient
map only needs its group laws on that subgroup. Applying a local diameter
estimate twice gives representatives in the metric of every subalphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] {H K J : Subgroup G} {q : G → F}
  {S T : Finset G} {R L o w : ℕ}

def ShortDiameter (R L o w : ℕ) : Prop :=
  ∀ {G : Type} [Group G] [DecidableEq G] {S : Finset G}, Alphabet S →
    (S^R).card < 2^w → ShortOrders (S^L) o → ∀ x ∈ gen S, x ∈ S^R

structure QuotientOn (J H : Subgroup G) (q : G → F) : Prop where
  mul : ∀ x ∈ J, ∀ y ∈ J, q (x*y) = q x*q y
  eq : ∀ x ∈ J, ∀ y ∈ J, q x = q y ↔ x⁻¹*y ∈ H

theorem quotient_on (norm : J ≤ (Subgroup.normalizer H)) :
    ∃ (F : Type) (_ : Group F) (q : G → F), QuotientOn J H q := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' (H.subgroupOf J)
  let q := fun x : G => if hx : x ∈ J then f ⟨x,hx⟩ else 1
  refine ⟨_,_,q,?_,?_⟩
  · intro x hx y hy
    simp only [q,dite_eq_left (J.mul_mem hx hy),dite_eq_left hx,dite_eq_left hy]
    exact map_mul f ⟨x,hx⟩ ⟨y,hy⟩
  intro x hx y hy
  simp only [q,dite_eq_left hx,dite_eq_left hy]
  exact QuotientGroup.eq (a := (⟨x,hx⟩ : J)) (b := ⟨y,hy⟩)

namespace QuotientOn
variable (f : QuotientOn J H q) {x y : G}
include f

theorem one : q 1 = 1 := by
  have t := f.mul _ J.one_mem _ J.one_mem
  rw [mul_one] at t
  exact mul_left_cancel (a := q 1) (t.symm.trans (mul_one _).symm)

theorem inv (hx : x ∈ J) : q x⁻¹ = (q x)⁻¹ := by
  apply mul_left_cancel (a := q x)
  rw [← f.mul _ hx _ (J.inv_mem hx),mul_inv_cancel,mul_inv_cancel,f.one]

theorem pow (hx : x ∈ J) (m : ℕ) : q (x^m) = (q x)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,f.one]
  | succ m ih => rw [pow_succ,f.mul _ (J.pow_mem hx _) _ hx,ih,pow_succ]

theorem kernel (hx : x ∈ J) : q x = 1 ↔ x ∈ H := by
  simpa only [f.one,inv_one,one_mul,eq_comm (a := (1:F))] using f.eq 1 J.one_mem x hx

variable [DecidableEq G] [DecidableEq F]

omit [DecidableEq G] in
theorem alpha (s : Alphabet S) (le : gen S ≤ J) : Alphabet (S.image q) := by
  refine ⟨mem_image.mpr ⟨1,s.unit,f.one⟩,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨_,s.inv _ hx,f.inv (le (letter hx))⟩

theorem image_pow (le : gen S ≤ J) (i : ℕ) : (S.image q)^i = (S^i).image q := by
  ext a
  induction i generalizing a with
  | zero => simp [f.one]
  | succ i ih =>
    rw [pow_succ,pow_succ]
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ((ih x).mp hx)
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,mul_mem_mul hz hu,f.mul _ (le (word hz)) _ (le (letter hu))⟩
    intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    rw [f.mul _ (le (word hx)) _ (le (letter hy))]
    exact mul_mem_mul ((ih _).mpr (mem_image_of_mem _ hx)) (mem_image_of_mem _ hy)

omit [DecidableEq G] in
theorem gen_mem (s : Alphabet T) (le : gen T ≤ J) (hx : x ∈ gen T) : q x ∈ gen (T.image q) := by
  apply s.induction_left (p := fun v => v ∈ J ∧ q v ∈ gen (T.image q)) _ _ hx |>.2
  · simp [f.one]
  intro y hy z hz
  rw [f.mul _ (le (letter hy)) _ hz.1]
  exact ⟨J.mul_mem (le (letter hy)) hz.1,(gen _).mul_mem
    (letter (mem_image_of_mem q hy)) hz.2⟩

omit [DecidableEq G] in
theorem gen_mono_image (s : Alphabet S) (le : gen S ≤ J) (sub : gen T ≤ gen S) :
    gen (T.image q) ≤ gen (S.image q) := by
  apply gen_le.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact f.gen_mem s le (sub (letter hy))

/-- The first application controls the entire quotient, including
orders. The second uses a possibly very different word metric. -/
theorem short_for_subgroups (s : Alphabet S) (le : gen S ≤ J)
    (ih : ShortDiameter R L o w)
    (small : ((S^R).image q).card < 2^w) (orders : ShortOrders ((S^R).image q) o)
    (lr : L ≤ R) (t : Alphabet T) (sub : gen T ≤ gen S) :
    ShortCover (T^R) (gen T ⊓ H) (gen T) := by
  rw [← f.image_pow le] at small orders
  have a := f.alpha s le
  have full := ih a small (fun _ hx => orders _ (a.pad hx lr))
  have b := f.alpha t (sub.trans le)
  have incl (n : ℕ) : (T.image q)^n ⊆ (S.image q)^R :=
    fun _ hx => full _ (f.gen_mono_image s le sub (word hx))
  have reach := ih b ((card_le_card (incl R)).trans_lt small) (fun _ hx => orders _ (incl L hx))
  intro x hx
  have hit := reach _ (f.gen_mem t (sub.trans le) hx)
  rw [f.image_pow (sub.trans le)] at hit
  obtain ⟨y,hy,eq⟩ := mem_image.mp hit
  exact ⟨_,hy,(gen T).mul_mem ((gen T).inv_mem (word hy)) hx,
    (f.eq _ (le (sub (word hy))) _ (le (sub hx))).mp eq⟩

end QuotientOn

variable [DecidableEq G]

/-- Short Schreier generators, expressed in the subgroup alphabet
which was used to find the coset representatives. -/
theorem ShortCover.schreier (cover : ShortCover (T^R) K (gen T)) (t : Alphabet T)
    (le : K ≤ gen T) :
    ∃ X ⊆ T^(2*R+1), Alphabet X ∧ gen X = K := by
  let X := (T^(2*R+1)).filter (· ∈ K)
  have sub : gen X ≤ K := gen_le.mpr fun _ h => (mem_filter.mp h).2
  have alpha : Alphabet X := by
    refine ⟨mem_filter.mpr ⟨one_mem_pow t.unit,K.one_mem⟩,?_⟩
    intro a ha
    obtain ⟨e,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨inv_power t.inv e,K.inv_mem h⟩
  have first {x} (hx : x ∈ gen T) : ∃ y ∈ T^R, y⁻¹*x ∈ gen X := by
    apply t.induction_left (p := fun x => ∃ y ∈ T^R, y⁻¹*x ∈ gen X)
      ⟨_,one_mem_pow t.unit,by simp⟩ _ hx
    rintro g hg z ⟨y,hy,eq⟩
    obtain ⟨u,hu,p⟩ := cover _ ((gen T).mul_mem (letter hg) (word hy))
    have v : u⁻¹*(g*y) ∈ X := mem_filter.mpr
      ⟨mem_power_le t.unit (inv_power t.inv hu)
        (mem_power (in_power t.unit hg (by decide : 1 ≤ 1)) hy) (by omega),p⟩
    refine ⟨_,hu,?_⟩
    simpa [mul_assoc] using (gen X).mul_mem (letter v) eq
  refine ⟨X,filter_subset _ _,alpha,le_antisymm sub ?_⟩
  intro x hx
  obtain ⟨y,hy,eq⟩ := first (le hx)
  have mem : y ∈ K := by simpa using K.mul_mem hx (K.inv_mem (sub eq))
  have inX : y ∈ X := mem_filter.mpr ⟨t.pad hy (by omega),mem⟩
  simpa only [mul_inv_cancel_left] using (gen X).mul_mem (letter inX) eq

end BGT.Gap
