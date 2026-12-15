module
public import GrowthGap.StageQuiet

/-! Terminate in a short series, or produce many successive projections
that are small on all the subsequent active alphabets. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S T V : Finset G}
  {u D n p : ℕ}

structure Sequence (S T : Finset G) (u D n : ℕ) where
  obs : Fin n → MixedDetector S (relativePlan u) D
  origin : ∀ i, ∃ U ⊆ T^((stageCost u)^n), (obs i).B = spin S U (span u)
  small : ∀ i, (obs i).B ⊆ S^(D^2)
  quiet : ∀ i j, i < j → ∀ x ∈ (obs j).B, (obs i).Quiet x

namespace Frame
variable (h : Frame u D)
include h

theorem prepend (v : Ready S u D) (t : Alphabet T) (ts : T ⊆ S^D)
    (M : MixedDetector S (relativePlan u) D) (eq : M.B = spin S T (span u))
    (a : Alphabet V) (sub : V ⊆ T^(stageCost u))
    (later : ∀ W ⊆ V^D, ∀ x ∈ spin S W (span u), M.Quiet x)
    (hn : n ≤ stages u) (L : Sequence S V u D n) : Nonempty (Sequence S T u D (n+1)) := by
  refine ⟨⟨Fin.cons (α := fun _ => MixedDetector S (relativePlan u) D) M L.obs,?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact ⟨T,fun _ hx => in_power t.unit hx (pow_pos (by unfold stageCost; positivity : 0 < stageCost u) _),eq⟩
    | succ i =>
      rw [Fin.cons_succ,pow_succ']
      obtain ⟨U,inc,e⟩ := L.origin i
      exact ⟨U,inc.trans (flatten sub),e⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero,eq]; exact h.spin_size v.alpha ts
    | succ i => rw [Fin.cons_succ]; exact L.small i
  intro i j ij
  cases j using Fin.cases with
  | zero => exact False.elim ((Fin.not_lt_zero i) ij)
  | succ j =>
    rw [Fin.cons_succ]
    cases i using Fin.cases with
    | zero =>
      obtain ⟨U,inc,e⟩ := L.origin j
      rw [Fin.cons_zero,e]
      exact later U (inc.trans (pow_subset_pow_right a.unit (h.total_cost hn)))
    | succ i =>
      rw [Fin.cons_succ]
      exact L.quiet i j (Fin.succ_lt_succ_iff.mp ij)

theorem series_or_sequence (v : Ready S u D) (n p : ℕ) (le : p+n ≤ stages u)
    (t : Alphabet T) (inc : T ⊆ S^((stageCost u)^p)) :
    (∃ i ≤ u^12+1+n*(u+1), Series (S^(D^4)) i (gen T)) ∨
      Nonempty (Sequence S T u D n) := by
  induction n generalizing p T with
  | zero =>
    exact Or.inr ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    have ts := inc.trans (pow_subset_pow_right v.alpha.unit (h.total_cost (by omega)))
    by_cases b : FiniteDown (gen T)
    · obtain ⟨i,hi,e⟩ := finite_series v.alpha t (h.stage_vol v) b ts h.finite_budget.1 h.dt h.dt
        ((card_le_card (pow_subset_pow_right v.alpha.unit h.finite_budget.2)).trans v.relative)
      exact Or.inl ⟨i,by omega,e⟩
    obtain ⟨M,V,eq,sub,a,later,lift⟩ := h.stage v t ts b
    have vs : V ⊆ S^((stageCost u)^(p+1)) := by rw [pow_succ]; exact sub.trans (flatten inc)
    rcases ih (p+1) (by omega) a vs with ⟨i,hi,e⟩ | pack
    · exact Or.inl ⟨_,by rw [Nat.succ_mul]; omega,lift i e⟩
    obtain ⟨L⟩ := pack
    exact Or.inr (h.prepend v t ts M eq a sub later (by omega) L)

theorem sequence_goal (v : Ready S u D) (impossible : Sequence S S u D (stages u) → False) :
    ∃ i ≤ u^50, Series (S^(D^4)) i (gen S) := by
  rcases h.series_or_sequence v (stages u) 0 (by omega) v.alpha (by simp) with ⟨i,hi,e⟩ | pack
  · exact ⟨i,hi.trans (h.stage_bound le_rfl le_rfl),e⟩
  obtain ⟨L⟩ := pack
  exact False.elim (impossible L)

end Frame
end BGT.Gap
