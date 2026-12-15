module
public import GrowthGap.LayerConclusion

/-! Working with normal subgroups generated at a controlled radius. -/

@[expose] public noncomputable section
namespace BGT.Forest
open Finset Subgroup Gap Walks Classical
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {m W i j r D : ℕ} {A B P : Subgroup G}

structure Room (S : Finset G) (m W : ℕ) : Prop where
  s : Alphabet S
  top : gen S = ⊤
  pos : 1 ≤ m
  cap : (S^((2*m+W)*m+W)).card < 2^m

structure Node (S : Finset G) (i : ℕ) (A : Subgroup G) : Prop where
  norm : A.Normal
  words : ∃ X : Finset G, Alphabet X ∧ X ⊆ S^i ∧ gen X = A

def Built (S : Finset G) (W : ℕ) (A : Subgroup G) := ∃ k, ShortSeries (S^W) k A

def Admissible (K : Subgroup G) (D : ℕ) := K.Normal ∧
  ∀ X : Finset G, Alphabet X → (gen X).Normal → ShortCover (X^D) (gen X ⊓ K) (gen X)

theorem top_admissible (G : Type) [Group G] [DecidableEq G] (D : ℕ) :
    Admissible (⊤ : Subgroup G) D := by
  refine ⟨inferInstance,?_⟩
  intro X a _ x hx
  exact ⟨1,one_mem_pow a.unit,by simpa using hx⟩

theorem Room.base (v : Room S m W) (p : 1 ≤ r) : Node S r ⊤ :=
  ⟨inferInstance,S,v.s,fun _ h => in_power v.s.unit h p,v.top⟩

theorem Room.bot (v : Room S m W) (r : ℕ) : Node S r ⊥ := by
  refine ⟨inferInstance,{1},⟨by simp,by simp⟩,singleton_subset_iff.mpr (one_mem_pow v.s.unit),?_⟩
  exact eq_bot_iff.mpr (gen_le.mpr (fun x hx => mem_bot.mpr (mem_singleton.mp hx)))

theorem Room.leaf (v : Room S m W) (h : Admissible A D) (le : 2*D+1 ≤ r) :
    Node S r A := by
  have t : (gen S).Normal := v.top.symm ▸ (inferInstance : (⊤ : Subgroup G).Normal)
  obtain ⟨X,xs,a,e⟩ := (h.2 S v.s t).schreier v.s inf_le_left
  rw [v.top,top_inf_eq] at e
  exact ⟨h.1,X,a,xs.trans (pow_subset_pow_right v.s.unit le),e⟩

theorem Node.mono (a : Node S i A) (s : Alphabet S) (le : i ≤ j) : Node S j A := by
  obtain ⟨X,alpha,sub,e⟩ := a.words
  exact ⟨a.norm,X,alpha,sub.trans (pow_subset_pow_right s.unit le),e⟩

theorem Node.join (a : Node S i A) (b : Node S i B) : Node S i (A ⊔ B) := by
  letI := a.norm
  letI := b.norm
  obtain ⟨X,x,xs,hx⟩ := a.words
  obtain ⟨Y,y,ys,hy⟩ := b.words
  refine ⟨inferInstance,X ∪ Y,⟨mem_union_left _ x.unit,?_⟩,union_subset xs ys,?_⟩
  · intro g hg
    exact (mem_union.mp hg).elim (fun h => mem_union_left _ (x.inv _ h))
      (fun h => mem_union_right _ (y.inv _ h))
  rw [gen_union,hx,hy]

theorem Node.abelian (a : Node S W A) (b : Node S W B) (sub : A ≤ B) (der : ⁅B,B⁆ ≤ A)
    (start : Built S W A) : Built S W B := by
  obtain ⟨X,_,xs,rfl⟩ := a.words
  obtain ⟨Y,_,ys,rfl⟩ := b.words
  obtain ⟨k,t⟩ := start
  exact ⟨_,t.abelian ys xs sub der⟩

theorem Room.bracket (v : Room S m W) (a : Node S i A) (b : Node S j B)
    (size : 2*i+2*j+2*m ≤ r) (le : r ≤ W) : Node S r ⁅A,B⁆ := by
  letI := a.norm
  letI := b.norm
  obtain ⟨X,x,xs,rfl⟩ := a.words
  obtain ⟨Y,y,ys,rfl⟩ := b.words
  have t := cross_alpha x y
  have base := cross_sub v.s xs ys
  have cap := base.trans (pow_subset_pow_right v.s.unit (by omega : 2*i+2*j ≤ W))
  refine ⟨inferInstance,_,spin_alpha v.s t m,?_,gen_spun_cross v.s x y (gen_power xs)
    (gen_power ys) le_normalizer_of_normal le_normalizer_of_normal
    (short_normal v.s t cap v.cap)⟩
  exact (spin_sub v.s base m).trans (pow_subset_pow_right v.s.unit (by omega))

end BGT.Forest
