module
public import GrowthGap.FiniteCost

/-! Locating nontrivial inner actions on a nonabelian minimal normal
subgroup without passing to a monolithic quotient. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Gap Walks Classical
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [Finite G] [DecidableEq G] {S T : Finset G}
  {m b i j r : ℕ} {N : Subgroup G}

omit [Finite G] in
theorem Meets.enlarge (h : Meets T i N) (s : Alphabet S) (sub : T ⊆ S^j)
    (le : j*i ≤ r) : Meets S r N := by
  obtain ⟨x,hx,u,v⟩ := h
  exact ⟨x,s.pad (flatten sub hx) le,u,v⟩

theorem meet_atom (s : Alphabet S) (big : 2 ≤ b) (small : SmallSections G b)
    (cap : Nat.card G < 2^m) (a : Atom (gen S) N) (non : ⁅N,N⁆ ≠ ⊥) :
    Meets S (reach b m (weight N)) N := by
  generalize he : weight N = n
  induction n using Nat.strong_induction_on generalizing S N with
  | ind n ih =>
    subst n
    by_cases simple : IsSimpleGroup N
    · have pos : 1 ≤ m := by
        have h : 0 < Nat.card G := Nat.card_pos
        by_contra v
        rw [show m = 0 by omega,pow_zero] at cap
        omega
      obtain ⟨x,hx,u,v⟩ := base_meets s small a non
      exact ⟨x,s.pad hx (reach_init pos a.pos),u,v⟩
    obtain ⟨L,A,max,t,le,size⟩ := split a non simple
    let V := L.normalCore.map (gen S).subtype
    let I := family (gen S) A
    have h : Part (gen S) V := part_map _
    have two := index_two max.1
    have tw : 2 ≤ I.card := two.trans size
    have w : weight A * I.card ≤ weight N := a.weights non h.norm t le
    have lt : weight A < weight N := lt_of_lt_of_le
      (by have := t.pos; nlinarith) w
    have p : Packet V I := a.parts non h.norm t le
    obtain ⟨T,ts,alpha,e⟩ := core_words s big small max
    have pack : Packet (gen T) I := e.symm ▸ p
    have all (B) (hb : B ∈ I) : Meets T (reach b m (weight A)) B := by
      exact ih (weight A) lt alpha (pack B hb).1 (pack B hb).2
        (congrArg (Nat.log 2) (family_card hb))
    have step := assemble alpha cap (reach_base big t.pos) pack ⟨_,own (gen S) A⟩ tw
      (le_refl _) all
    have hit := step.total_meets pack
    rw [show total I = N from a.cover le t.ne] at hit
    exact hit.enlarge s ts (reach_step two size w b m)

end BGT.Diameter
