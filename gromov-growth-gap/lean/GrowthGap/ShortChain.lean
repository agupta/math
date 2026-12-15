module
public import GrowthGap.GapAbelian

/-! A series with short representatives and short generators, with no
restriction on its length. Cyclic extensions and finite coverings play
different roles in the diameter and virtual nilpotence arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {H K J : Subgroup G}
  {B C X Y S T : Finset G} {w o L R : ℕ}

def ShortCover (B : Finset G) (H K : Subgroup G) : Prop :=
  ∀ x ∈ K, ∃ t ∈ B, t⁻¹*x ∈ H

def ShortOrders (B : Finset G) (o : ℕ) : Prop :=
  ∀ x ∈ B, ∃ p : ℕ, 0 < p ∧ p ≤ o ∧ x^p = 1

inductive ShortChain (B : Finset G) : Subgroup G → Prop
  | start {H : Subgroup G} (short : ∀ x ∈ H, x ∈ B) : ShortChain B H
  | cover {H K : Subgroup G} (chain : ShortChain B H) (le : H ≤ K) (norm : K ≤ Subgroup.normalizer H)
      (c : ShortCover B H K) :
      ShortChain B K
  | cyclic {Y : Finset G} {g : G} (chain : ShortChain B (gen Y)) (sub : Y ⊆ B)
      (hg : g ∈ B) (norm : g ∈ Subgroup.normalizer (gen Y)) : ShortChain B (extendBy (gen Y) g)

omit [DecidableEq G] in
theorem ShortCover.mono (a : ShortCover B H K) (le : B ⊆ C) : ShortCover C H K := by
  intro x hx
  obtain ⟨t,ht,m⟩ := a _ hx
  exact ⟨_,le ht,m⟩

omit [DecidableEq G] in
theorem ShortChain.mono (a : ShortChain B H) (le : B ⊆ C) : ShortChain C H := by
  induction a with
  | start short => exact .start fun x hx => le (short x hx)
  | cover _ h n c ih => exact ih.cover h n (c.mono le)
  | cyclic _ sub hg norm ih => exact ih.cyclic (sub.trans le) (le hg) norm

theorem ShortChain.abelian (a : ShortChain B (gen Y)) (xs : X ⊆ B) (ys : Y ⊆ B)
    (base : gen Y ≤ gen X) (comm : ⁅gen X,gen X⁆ ≤ gen Y) : ShortChain B (gen X) := by
  have sub (T : Finset G) (ts : T ⊆ X) : gen (T ∪ Y) ≤ gen X := by
    apply gen_le.mpr
    intro x hx
    exact (mem_union.mp hx).elim (fun e => letter (ts e)) (fun e => base (letter e))
  have aux (T : Finset G) (ts : T ⊆ X) : ShortChain B (gen (T ∪ Y)) := by
    induction T using Finset.induction_on with
    | empty => rwa [empty_union]
    | @insert g T _ ih =>
      obtain ⟨gx,t⟩ := insert_subset_iff.mp ts
      rw [insert_union,gen_insert]
      exact (ih t).cyclic (union_subset (t.trans xs) ys) (xs gx)
        (normalizes_of_comm (sub T t) (comm.trans (gen_mono subset_union_right)) (letter gx))
  rw [← show gen (X ∪ Y) = gen X from le_antisymm (sub _ Subset.rfl)
    (gen_mono subset_union_left)]
  exact aux X Subset.rfl

theorem cyclic_reps {g : G} (s : Alphabet S) (hg : g ∈ S^L) (norm : g ∈ (Subgroup.normalizer H))
    (period : ∃ p : ℕ, 0 < p ∧ p ≤ o ∧ g^p ∈ H) :
    ShortCover (S^(L*o)) H (extendBy H g) := by
  obtain ⟨p,hp,le,eq⟩ := period
  intro x hx
  obtain ⟨z,y,hy,rfl⟩ := extend_form norm hx
  let i := (z % (p:ℤ)).toNat
  have nn : 0 ≤ z % (p:ℤ) := Int.emod_nonneg _ (by omega)
  have lt : i < p := (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ (by omega))
  have e : g^z = g^i*(g^p)^(z/(p:ℤ)) := by
    rw [← zpow_natCast g i,← zpow_natCast g p,← zpow_mul,← zpow_add]
    unfold i
    rw [Int.toNat_of_nonneg nn,Int.emod_add_mul_ediv]
  refine ⟨_,s.pad (repeated hg i) (Nat.mul_le_mul_left _ (lt.le.trans le)),?_⟩
  rw [e,mul_assoc,inv_mul_cancel_left]
  exact H.mul_mem (H.zpow_mem eq _) hy

theorem ShortOrders.cyclic {g : G} (orders : ShortOrders (S^L) o)
    (s : Alphabet S) (hg : g ∈ S^L) (norm : g ∈ (Subgroup.normalizer H)) :
    ShortCover (S^(L*o)) H (extendBy H g) := by
  obtain ⟨p,hp,le,eq⟩ := orders _ hg
  exact cyclic_reps s hg norm ⟨p,hp,le,eq.symm ▸ H.one_mem⟩

/-- Count strict steps by disjoint translates, using just one short element
per step. Only the diameter calculation spends the order bound. The predicate
P permits order tests restricted to subnormal sections. -/
theorem ShortChain.section_diameter (chain : ShortChain (S^L) H) (s : Alphabet S)
    {P : Subgroup G → Prop} (root : P H)
    (down : ∀ {A B : Subgroup G}, A ≤ B → B ≤ (Subgroup.normalizer A) → P B → P A)
    (orders : ∀ {A : Subgroup G} {g : G}, g ∈ S^L → g ∈ (Subgroup.normalizer A) → P (extendBy A g) →
      ∃ p : ℕ, 0 < p ∧ p ≤ o ∧ g^p ∈ A)
    (op : 0 < o) (room : L*w ≤ R) (cap : (S^R).card < 2^w) :
    ∀ x ∈ H, x ∈ S^(L*o*(w+1)) := by
  let a := L*o
  have la : L ≤ a := Nat.le_mul_of_pos_right _ op
  let V := fun H : Subgroup G => ∃ i ≤ w, (∀ x ∈ H, x ∈ S^(a*(i+1))) ∧
    ∃ C : Finset G, C ⊆ S^(L*i) ∧ (∀ x ∈ C, x ∈ H) ∧ C.card = 2^i
  have step {H K : Subgroup G} (ih : V H) (le : H ≤ K) (cov : ShortCover (S^a) H K)
      (ex : ¬K ≤ H → ∃ x ∈ S^L, x ∈ K ∧ x ∉ H) : V K := by
    by_cases same : K ≤ H
    · rwa [le_antisymm same le]
    obtain ⟨i,hi,all,C,inc,inside,size⟩ := ih
    obtain ⟨x,sh,hx,out⟩ := ex same
    have large : 2^i < 2^w := by
      rw [← size]
      exact (card_le_card (inc.trans (pow_subset_pow_right s.unit
        ((Nat.mul_le_mul_left _ hi).trans room)))).trans_lt cap
    have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp large
    refine ⟨i+1,lt,?_,C ∪ C.image (fun y => x*y),?_,?_,?_⟩
    · intro y hy
      obtain ⟨t,ht,u⟩ := cov _ hy
      rw [Nat.mul_succ a (i+1),add_comm]
      simpa only [mul_inv_cancel_left] using mem_power ht (all _ u)
    · intro y hy
      rcases mem_union.mp hy with c|c
      · exact s.pad (inc c) (Nat.mul_le_mul_left L (Nat.le_succ i))
      obtain ⟨v,hv,rfl⟩ := mem_image.mp c
      rw [Nat.mul_succ,add_comm]
      exact mem_power sh (inc hv)
    · intro y hy
      rcases mem_union.mp hy with c|c
      · exact le (inside _ c)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp c
      exact K.mul_mem hx (le (inside _ hv))
    rw [extend_code out inside,size,pow_succ']
  have aux : V H := by
    induction chain with
    | start short =>
      refine ⟨0,Nat.zero_le _,fun x hx => s.pad (short x hx) ?_,{1},by simp,by simp,by simp⟩
      simpa using la
    | @cover H K _ le norm c ih =>
      apply step (ih (down le norm root)) le (c.mono (pow_subset_pow_right s.unit la))
      intro ne
      obtain ⟨x,hx,out⟩ := Set.not_subset.mp (show ¬(K : Set G) ⊆ H from ne)
      obtain ⟨t,ht,m⟩ := c x hx
      refine ⟨t,ht,?_,?_⟩
      · simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using K.mul_mem hx (K.inv_mem (le m))
      intro u
      exact out (by simpa only [SetLike.mem_coe, mul_inv_cancel_left] using H.mul_mem u m)
    | @cyclic Y g _ _ hg norm ih =>
      have d := down (base_le _ _) (extend_le Subgroup.le_normalizer norm) root
      exact step (ih d) (base_le _ _) (cyclic_reps s hg norm (orders hg norm root))
        (fun ne => ⟨g,hg,extension_mem _ _,fun h => ne (extend_le le_rfl h)⟩)
  obtain ⟨i,hi,all,_⟩ := aux
  exact fun x hx => s.pad (all _ hx) (Nat.mul_le_mul_left a (Nat.succ_le_succ hi))

theorem ShortChain.diameter (chain : ShortChain (S^L) H) (s : Alphabet S)
    (orders : ShortOrders (S^L) o) (op : 0 < o)
    (room : L*o*(w+1) ≤ R) (cap : (S^R).card < 2^w) :
    ∀ x ∈ H, x ∈ S^R := by
  have fit : L*w ≤ R := (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ op)
    (Nat.le_succ _)).trans room
  have period {A : Subgroup G} {g : G} (hg : g ∈ S^L) (_ : g ∈ (Subgroup.normalizer A)) (_ : True) :
      ∃ p : ℕ, 0 < p ∧ p ≤ o ∧ g^p ∈ A := by
    obtain ⟨p,hp,le,eq⟩ := orders _ hg
    exact ⟨p,hp,le,eq.symm ▸ A.one_mem⟩
  have all := chain.section_diameter s (P := fun _ => True) trivial
    (fun _ _ _ => trivial) period op fit cap
  exact fun x hx => s.pad (all _ hx) room

/-- Lift while retaining all the rank witnesses accumulated in the
lower part of the series. Only a genuinely new infinite cyclic quotient
increases the rank. -/
theorem ShortChain.lift (chain : ShortChain (S^L) H) (s : Alphabet S)
    {n : ℕ} (size : 2^n ≤ L) (lp : 1 < L)
    (room : L^2*(n+1) ≤ R) (cap : (S^R).card < 2^(n^2))
    (lift : ∀ Y ⊆ S^L, ∀ g ∈ S^L, g ∈ (Subgroup.normalizer (gen Y)) →
      PowerRank (gen Y) n → Virtual (gen Y) → Virtual (extendBy (gen Y) g)) :
    ∃ j ≤ n, Box S L j H ∧ PowerRank H j ∧ Virtual H := by
  induction chain with
  | @start H short =>
    have fin : Finite H := Finite.of_injective (fun x : H => (⟨x.val,short x x.property⟩ : ↥(S^L)))
      (fun _ _ h => Subtype.ext (congrArg (fun y : ↥(S^L) => y.val) h))
    exact ⟨0,Nat.zero_le _,⟨{1},by simp,by simp,by simp⟩,rank_finite fin,virtual_finite fin⟩
  | cover _ le _ c ih =>
    obtain ⟨j,ju,box,p,w⟩ := ih
    have v : Covers _ _ := ⟨_,c⟩
    exact ⟨j,ju,box.mono le,p.extend le v,w.extend le v⟩
  | @cyclic Y g _ sub hg norm ih =>
    obtain ⟨j,ju,box,p,w⟩ := ih
    by_cases e : ∃ k : ℕ, 0 < k ∧ g^k ∈ gen Y
    · obtain ⟨k,hk,pow⟩ := e
      have c := (Covers.of_le le_rfl).cyclic norm hk pow
      exact ⟨j,ju,box.mono (base_le _ _),p.extend (base_le _ _) c,w.extend (base_le _ _) c⟩
    push Not at e
    have box' := box.adjoin s hg e
    refine ⟨j+1,?_,box',p.cyclic norm,lift Y sub g hg norm (p.mono ju) w⟩
    obtain ⟨C,cs,_,sz⟩ := box'
    have a : L^(j+1) < 2^(n^2) := sz.symm.le.trans_lt
      ((card_le_card (cs.trans (pow_subset_pow_right s.unit
        ((Nat.mul_le_mul_left _ (Nat.succ_le_succ ju)).trans room)))).trans_lt cap)
    have b : 2^(n^2) ≤ L^n := by rw [sq, pow_mul]; exact Nat.pow_le_pow_left size _
    exact ((Nat.pow_lt_pow_iff_right lp).mp (a.trans_le b)).le

end BGT.Gap
