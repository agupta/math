module
public import GrowthGap.SectionTest
public import Mathlib.Data.Fintype.Perm

/-! Any finite truncation of an action on a bounded-degree rooted tree
has bounded simple sections. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Subgroup Classical

variable {G X : Type} [Group G] [MulAction G X] {d : ℕ} {o : X} {p : X → X}

structure Branching (d : ℕ) (o : X) (p : X → X) : Prop where
  root : p o = o
  down : ∀ x, ∃ n : ℕ, p^[n] x = o
  children : ∀ x, let C := {y : X | y ≠ o ∧ p y = x}
    C.Finite ∧ C.ncard ≤ d

structure Respects (G : Type) [Group G] [MulAction G X] (o : X) (p : X → X) : Prop where
  fixed : ∀ g : G, g • o = o
  parent : ∀ (g : G) x, p (g • x) = g • p x

def level (o : X) (p : X → X) (n : ℕ) := {y | p^[n] y = o}

theorem Branching.finite (t : Branching d o p) (n : ℕ) :
    (level o p n).Finite := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    let C (x : X) := {y : X | y ≠ o ∧ p y = x}
    have all := ih.biUnion (t := C) (fun x _ => (t.children x).1)
    apply (all.insert o).subset
    intro x h
    by_cases eq : x = o
    · exact Set.mem_insert_iff.mpr (Or.inl eq)
    change p^[n+1] x = o at h
    rw [Function.iterate_succ_apply] at h
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_iUnion₂.mpr ⟨p x,h,eq,rfl⟩))

def Respects.vertices (a : Respects G o p) (n : ℕ) : SubMulAction G X where
  carrier := level o p n
  smul_mem' := by
    intro g x hx
    have e : Function.Commute (fun y => g • y) p := fun y => (a.parent g y).symm
    change p^[n] (g • x) = o
    exact (e.iterate_right n x).symm.trans
      ((congrArg (fun y => g • y) hx).trans (a.fixed g))

theorem Branching.ancestor (t : Branching d o p) {n : ℕ} {x : X}
    (h : p^[n] x = o) : p^[n] (p x) = o := by
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',h,t.root]

theorem Blind.orbit (h : Blind G d.factorial) (C : SubMulAction G X)
    (small : Nat.card C ≤ d) [Finite C] {x : X} (hx : x ∈ C) (g : G) :
    g • x = x := by
  letI := Fintype.ofFinite C
  have bound : Nat.card (Equiv.Perm C) ≤ d.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    exact Nat.factorial_le small
  have e := h _ (MulAction.toPermHom G C) bound g
  exact congrArg Subtype.val (DFunLike.congr_fun e (⟨x,hx⟩ : C))

theorem Branching.sections (t : Branching d o p) (a : Respects G o p) (n : ℕ) :
    SmallSections (MulAction.toPermHom G (a.vertices n)).range d.factorial := by
  let V := a.vertices n
  letI : Finite V := (t.finite n).to_subtype
  let q := MulAction.toPermHom G V
  change SmallSections q.range d.factorial
  apply sections_of_test
  intro H h
  have fix (k : ℕ) (x : V) (hx : p^[k] x.val = o) (g : H) :
      g • x = x := by
    induction k generalizing x g with
    | zero =>
      change x.val = o at hx
      obtain ⟨u,hu⟩ := g.val.property
      apply Subtype.ext
      change (g.val.val x).val = x.val
      rw [← hu]
      exact (congrArg (fun y => u • y) hx).trans ((a.fixed _).trans hx.symm)
    | succ k ih =>
      by_cases eq : x.val = o
      · obtain ⟨u,hu⟩ := g.val.property
        apply Subtype.ext
        change (g.val.val x).val = x.val
        rw [← hu]
        exact (congrArg (fun y => u • y) eq).trans ((a.fixed _).trans eq.symm)
      rw [Function.iterate_succ_apply] at hx
      let z : V := ⟨p x.val,t.ancestor x.property⟩
      let C : SubMulAction H V :=
        { carrier := {y | y.val ≠ o ∧ p y.val = p x.val}
          smul_mem' := by
            intro v y hy
            obtain ⟨u,hu⟩ := v.val.property
            have hz := congrArg Subtype.val (ih z hx v)
            change (v.val.val z).val = p x.val at hz
            rw [← hu] at hz
            change (v.val.val y).val ≠ o ∧ p (v.val.val y).val = p x.val
            rw [← hu]
            change u • y.val ≠ o ∧ p (u • y.val) = p x.val
            refine ⟨fun e => hy.1 (smul_left_cancel u (e.trans (a.fixed _).symm)),?_⟩
            rw [a.parent,hy.2]
            exact hz }
      have le : Nat.card C ≤ d := by
        let Y := {y | y ≠ o ∧ p y = p x.val}
        letI : Finite Y := (t.children (p x.val)).1.to_subtype
        let f : C → Y := fun y => ⟨y.val.val,y.property⟩
        have inj : Function.Injective f := fun _ _ e =>
          Subtype.ext (Subtype.ext (congrArg (fun z : Y => z.val) e))
        exact (Nat.card_le_card_of_injective f inj).trans
          ((Nat.card_coe_set_eq _).trans_le (t.children (p x.val)).2)
      exact h.orbit C le (show x ∈ C from ⟨eq,rfl⟩) g
  apply eq_bot_iff.mpr
  intro g hg
  exact mem_bot.mpr (Subtype.ext (Equiv.Perm.ext (fun x => fix n x x.property ⟨g,hg⟩)))

end BGT.Factors
