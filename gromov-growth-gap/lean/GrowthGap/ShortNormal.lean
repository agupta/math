module
public import GrowthGap.ShortQuotient
public import GrowthGap.RelativeNormal

/-! Bounded normal generation inside the subgroup of the current
alphabet. Commutators of two different normal subgroups use the
same ambient conjugating words as derived subgroups. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {H K J : Subgroup G}
  {S X Y T : Finset G} {x y : G} {i j k b : ℕ}

omit [DecidableEq G] in
theorem norm_inf (a : J ≤ (Subgroup.normalizer H)) (b : J ≤ (Subgroup.normalizer K)) :
    J ≤ (Subgroup.normalizer (H ⊓ K)) :=
  (le_inf a b).trans Subgroup.inf_normalizer_le_normalizer_inf

theorem spin_le_of_norm (n : gen S ≤ (Subgroup.normalizer H)) (le : gen T ≤ H) (i : ℕ) :
    gen (spin S T i) ≤ H := by
  apply gen_le.mpr
  intro g hg
  obtain ⟨x,hx,t,ht,rfl⟩ := mem_spin.mp hg
  exact conjugate_mem (n (word hx)) (le (letter ht))

/-- The same fixed conjugating radius works for every seed in the
specified ball. -/
theorem short_normal (s : Alphabet S) (t : Alphabet T) (sub : T ⊆ S^b)
    (bound : (S^((2*k+b)*k+b)).card < 2^k) :
    gen S ≤ (Subgroup.normalizer (gen (spin S T k))) := by
  obtain ⟨i,hi,n⟩ := normalizes_stage s sub
    (bound.trans_le (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,t.unit⟩)))
  have eq : gen (spin S T k) = gen (spin S T i) :=
    le_antisymm (spin_le_of_norm n (gen_mono (spin_base s)) _) (gen_mono (spin_mono s hi.le))
  rwa [eq]

def rawPairs (X Y : Finset G) := X.biUnion fun x => Y.image (fun y => twist x y 1)

def cross (X Y : Finset G) := rawPairs X Y ∪ rawPairs Y X

theorem mem_cross : x ∈ cross X Y ↔
    ∃ a ∈ X, ∃ b ∈ Y, twist a b 1 = x ∨ twist b a 1 = x := by
  simp only [cross,rawPairs,mem_union,mem_biUnion,mem_image]
  constructor
  · rintro (⟨a,u,b,v,e⟩|⟨b,v,a,u,e⟩)
    · exact ⟨a,u,b,v,Or.inl e⟩
    exact ⟨a,u,b,v,Or.inr e⟩
  rintro ⟨a,u,b,v,e|e⟩
  · exact Or.inl ⟨a,u,b,v,e⟩
  exact Or.inr ⟨b,v,a,u,e⟩

theorem cross_alpha (a : Alphabet X) (b : Alphabet Y) : Alphabet (cross X Y) := by
  refine ⟨mem_cross.mpr ⟨1,a.unit,1,b.unit,Or.inl (by simp [twist])⟩,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,h⟩ := mem_cross.mp hz
  refine mem_cross.mpr ⟨x,hx,y,hy,?_⟩
  rcases h with rfl|rfl
  · exact Or.inr (by unfold twist; group)
  exact Or.inl (by unfold twist; group)

theorem cross_sub (s : Alphabet S) (a : X ⊆ S^i) (b : Y ⊆ S^j) :
    cross X Y ⊆ S^(2*i+2*j) := by
  have bound {u v : G} {m n : ℕ} (e : u ∈ S^m) (f : v ∈ S^n)
      (h : n+m+(m+n) ≤ 2*i+2*j) : twist u v 1 ∈ S^(2*i+2*j) := by
    simp only [twist,inv_one,mul_one,one_mul]
    exact mem_power_le s.unit (inv_power s.inv (mem_power f e)) (mem_power e f) h
  intro z hz
  obtain ⟨x,hx,y,hy,h⟩ := mem_cross.mp hz
  rcases h with rfl|rfl
  · exact bound (a hx) (b hy) (by omega)
  exact bound (b hy) (a hx) (by omega)

theorem mem_spun_cross (s : Alphabet S) {g : G} :
    g ∈ spin S (cross X Y) k ↔
      ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ S^k, twist x y z = g ∨ twist y x z = g := by
  constructor
  · intro hg
    obtain ⟨w,hw,u,hu,rfl⟩ := mem_spin.mp hg
    obtain ⟨x,hx,y,hy,h⟩ := mem_cross.mp hu
    refine ⟨x,hx,y,hy,w⁻¹,inv_power s.inv hw,?_⟩
    rcases h with rfl|rfl
    · exact Or.inl (by unfold twist; group)
    exact Or.inr (by unfold twist; group)
  rintro ⟨x,hx,y,hy,z,hz,h⟩
  rcases h with rfl|rfl
  · exact mem_spin.mpr ⟨_,inv_power s.inv hz,_,
      mem_cross.mpr ⟨x,hx,y,hy,Or.inl rfl⟩,by unfold twist; group⟩
  exact mem_spin.mpr ⟨_,inv_power s.inv hz,_,
    mem_cross.mpr ⟨x,hx,y,hy,Or.inr rfl⟩,by unfold twist; group⟩

theorem gen_spun_cross (s : Alphabet S) (a : Alphabet X) (b : Alphabet Y)
    (sx : gen X ≤ gen S) (sy : gen Y ≤ gen S)
    (nx : gen S ≤ (Subgroup.normalizer (gen X))) (ny : gen S ≤ (Subgroup.normalizer (gen Y)))
    (st : gen S ≤ (Subgroup.normalizer (gen (spin S (cross X Y) k)))) :
    gen (spin S (cross X Y) k) = ⁅gen X,gen Y⁆ := by
  let K := gen (spin S (cross X Y) k)
  apply le_antisymm
  · apply spin_le_of_norm (normalizes_bracket nx ny)
    apply gen_le.mpr
    intro g hg
    obtain ⟨x,hx,y,hy,h⟩ := mem_cross.mp hg
    have e : twist x y 1 ∈ ⁅gen X,gen Y⁆ := by
      rw [show twist x y 1 = ⁅x⁻¹,y⁻¹⁆ by unfold twist; rw [commutatorElement_def]; group]
      exact Subgroup.commutator_mem_commutator (letter (a.inv _ hx)) (letter (b.inv _ hy))
    rcases h with rfl|rfl
    · exact e
    rw [show twist y x 1 = (twist x y 1)⁻¹ by unfold twist; group]
    exact Subgroup.inv_mem _ e
  have base (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : ⁅x,y⁆ ∈ K := by
    apply letter
    apply spin_base s
    exact mem_cross.mpr ⟨_,a.inv _ hx,_,b.inv _ hy,Or.inl (by
      unfold twist; rw [commutatorElement_def]; group)⟩
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  refine lift_comm a (H := K) (fun _ hu _ hv => conjugate_mem (st (sx (letter hu))) hv) ?_ hx
  intro t ht
  rw [← commutatorElement_inv]
  exact K.inv_mem (lift_comm b (fun _ hu _ hv => conjugate_mem (st (sy (letter hu))) hv)
    (fun z hz => by rw [← commutatorElement_inv]; exact K.inv_mem (base t ht z hz)) hy)

end BGT.Gap
