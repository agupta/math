module
public import GrowthGap.ForestShort

/-! Lift a chain across a leaf, including a normal subgroup that
must be retained throughout the lift. -/

@[expose] public noncomputable section
namespace BGT.Forest
open Finset Subgroup Gap Walks Classical
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {A B P J K : Subgroup G}

theorem join_covers [P.Normal] {X : Finset G} (h : ShortCover X J A) :
    ShortCover X (J ⊔ P) (A ⊔ P) := by
  intro x hx
  obtain ⟨p,hp,a,ha,rfl⟩ := sup_form le_rfl le_normalizer_of_normal hx
  obtain ⟨t,ht,mem⟩ := h a ha
  have v := conjugate_mem (show t⁻¹ ∈ (Subgroup.normalizer P) by rw [normalizer_eq_top]; trivial) hp
  refine ⟨t,ht,?_⟩
  have r := (J ⊔ P).mul_mem ((le_sup_right : P ≤ J ⊔ P) v)
    ((le_sup_left : J ≤ J ⊔ P) mem)
  simpa only [inv_inv,mul_assoc,mul_inv_cancel_left] using r

variable [DecidableEq G] {S : Finset G} {m W D r : ℕ}

theorem Built.grow (b : Built S W A) (sub : A ≤ B) (fi : Covers A B) : Built S W B := by
  obtain ⟨k,s⟩ := b
  exact ⟨_,s.extend sub fi⟩

/-- Two lifting operations suffice, both for building a series
and for tracking diameter in a finite group. -/
structure Builder (S : Finset G) (W : ℕ) (f : Subgroup G → Prop) : Prop where
  abelian : ∀ {A B}, Node S W A → Node S W B → A ≤ B → ⁅B,B⁆ ≤ A → f A → f B
  cover : ∀ {A B : Subgroup G}, A ≤ B → B ≤ (Subgroup.normalizer A) → ShortCover (S^W) A B → f A → f B

theorem series_builder (S : Finset G) (W : ℕ) : Builder S W (Built S W) :=
  ⟨fun a b l n => a.abelian b l n,fun l _ c h => h.grow l ⟨_,c⟩⟩

theorem chain_builder (S : Finset G) (W : ℕ) : Builder S W (ShortChain (S^W)) := by
  refine ⟨?_,fun l n c h => h.cover l n c⟩
  intro A B a b l n h
  obtain ⟨X,_,xs,rfl⟩ := a.words
  obtain ⟨Y,_,ys,rfl⟩ := b.words
  exact h.abelian ys xs l n

variable {f : Subgroup G → Prop}

theorem Node.enlarge (z : Node S W P) (b : Node S W B) (v : Builder S W f)
    (der : ⁅B,B⁆ ≤ P) (base : f P) : f (B ⊔ P) := by
  letI := z.norm
  apply v.abelian z (b.join z) le_sup_right _ base
  exact (derived_sup_le le_normalizer_of_normal).trans (sup_le der le_rfl)

theorem Room.cross_leaf (v : Room S m W) (a : Node S r A) (z : Node S W P)
    (h : Admissible K D) (w : 4*r+2*(2*D+1)+2*m ≤ W)
    (len : r*(2*D+1) ≤ W)
    (d : Builder S W f) (built : f (⁅A,K⁆ ⊔ P)) : f (A ⊔ P) := by
  letI := a.norm
  letI := z.norm
  letI := h.1
  obtain ⟨X,x,xs,hx⟩ := a.words
  have c : ShortCover (X^D) (A ⊓ K) A := by
    rw [← hx]
    exact h.2 X x (hx.symm ▸ a.norm)
  have covers : ShortCover (S^W) (A ⊓ K) A :=
    c.mono ((flatten xs).trans (pow_subset_pow_right v.s.unit
      ((Nat.mul_le_mul_left r (by omega : D ≤ 2*D+1)).trans len)))
  have small : Node S W (A ⊓ K) := by
    rw [← hx] at c ⊢
    obtain ⟨Y,ys,y,e⟩ := c.schreier x inf_le_left
    exact ⟨by rw [hx]; infer_instance,Y,y,
      (ys.trans (flatten xs)).trans (pow_subset_pow_right v.s.unit len),e⟩
  have sub : ⁅A,K⁆ ≤ A ⊓ K := commutator_le_inf _ _
  have br : Node S W ⁅A,K⁆ := v.bracket a (v.leaf h le_rfl) (by omega) le_rfl
  have der : ⁅A ⊓ K,A ⊓ K⁆ ≤ ⁅A,K⁆ := commutator_mono inf_le_left inf_le_right
  have b := d.abelian (br.join z) (small.join z) (sup_le_sup sub le_rfl)
    ((derived_sup_le le_normalizer_of_normal).trans (sup_le_sup der le_rfl)) built
  exact d.cover (sup_le_sup inf_le_left le_rfl) le_normalizer_of_normal (join_covers covers) b

inductive Tree (G : Type) [Group G] (p : Subgroup G → Prop) : ℕ → Subgroup G → Prop
  | leaf {K : Subgroup G} (q : p K) (n : K.Normal) : Tree G p 0 K
  | fork {h : ℕ} {J K : Subgroup G} (l : Tree G p h J) (r : Tree G p h K) : Tree G p (h+1) ⁅J,K⁆

omit [DecidableEq G] in
theorem Tree.normal {p : Subgroup G → Prop} {h : ℕ} (t : Tree G p h K) : K.Normal := by
  induction t with
  | leaf _ n => exact n
  | fork _ _ a b => infer_instance

end BGT.Forest
