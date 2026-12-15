module
public import GrowthGap.WideQuiet

/-! Termination with no changes of ambient alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A X T : Finset G}
  {D n C i j : ℕ}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

structure Line (S A : Finset G) (n D j : ℕ) where
  obs : Fin j → MixedDetector S (plan n) D
  origin : ∀ i, (obs i).B ⊆ (spin S A (fringe D j))^(factor n^j)
  quiet : ∀ i k, i < k → ∀ x ∈ (obs k).B, (obs i).Quiet x

theorem Scale.cons (h : Scale n D) (hj : j+1 ≤ rounds n)
    (s : Alphabet S) (v : Alphabet A) (b : Alphabet T)
    (M : MixedDetector S (plan n) D) (eq : M.B = spin S A i)
    (upper : i ≤ fringe D (j+1))
    (sub : spin S T (fringe D j) ⊆ (spin S A i)^(factor n))
    (quiet : ∀ x ∈ (spin S T (fringe D j))^D, M.Quiet x)
    (L : Line S T n D j) : Nonempty (Line S A n D (j+1)) := by
  refine ⟨⟨Fin.cons (α := fun _ => MixedDetector S (plan n) D) M L.obs,?_,?_⟩⟩
  · intro r
    have e := spin_mono (T := A) s upper
    cases r using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,eq]
      exact fun _ hx => in_power (spin_alpha s v _).unit (e hx) (pow_pos h.factor_pos _)
    | succ r =>
      rw [Fin.cons_succ,pow_succ']
      exact ((L.origin r).trans (flatten sub)).trans (pow_subset_pow_left e)
  intro r k lt
  cases k using Fin.cases with
  | zero => exact False.elim ((Fin.not_lt_zero r) lt)
  | succ k =>
    rw [Fin.cons_succ]
    cases r using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact fun _ hx => quiet _ ((L.origin k).trans
        (pow_subset_pow_right (spin_alpha s b _).unit (h.iterate (by omega))) hx)
    | succ r =>
      rw [Fin.cons_succ]
      exact L.quiet _ _ (Fin.succ_lt_succ_iff.mp lt)

namespace Bounded
variable (v : Bounded S n D)
include v

theorem run (j : ℕ) (hj : j ≤ rounds n) (a : Alphabet A)
    (norm : gen S ≤ (Subgroup.normalizer (gen A))) (sub : A ⊆ S^C) (le : seed n^4 ≤ C)
    (budget : C*factor n^j ≤ D) :
    Built (S^(width D)) (gen A) ∨ Nonempty (Line S A n D j) := by
  have h := v.h
  induction j generalizing A C with
  | zero => exact Or.inr ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ j rec =>
    have short := sub.trans (pow_subset_pow_right v.s.unit
      ((Nat.le_mul_of_pos_right _ (pow_pos h.factor_pos _)).trans budget))
    by_cases stop : FiniteDown (gen A)
    · exact Or.inl (v.finish a short norm stop)
    have f : fringe D (j+1) = fringe D j+strip D+strip D := by unfold fringe; ring
    have cap := h.fringe_cap hj
    obtain ⟨i,li,hi,bad⟩ := v.escape a short
      (by omega : fringe D j+strip D ≤ D^110012) stop
    have hi' : i ≤ fringe D (j+1) := by omega
    have bound := hi'.trans cap
    have inc := (spin_sub v.s short i).trans (pow_subset_pow_right v.s.unit (h.fringe_big bound))
    obtain ⟨M,eq,rk,strong⟩ := v.detector (spin_alpha v.s a _) inc bad
    obtain ⟨X,c,near⟩ := wide_kernel M v (safe _) rk
    let T := lower S A (tier S X (seed n) n) n
    obtain ⟨b,nt,lift⟩ := c.lower a short norm
    have small : T ⊆ S^(C*factor n) := h.lower_size v.s a sub le (c.short (Nat.le_succ n))
    have step : spin S T (fringe D j) ⊆ (spin S A i)^(factor n) :=
      h.expanded_wide (a := fringe D j) (t := 12) v.s a (c.short (Nat.le_succ n)) li le_rfl le_rfl
    have quiet := long_quiet M c a short strong eq li bound near
    have len : C*factor n*factor n^j ≤ D := by rwa [mul_assoc,← pow_succ']
    have lc := le.trans (Nat.le_mul_of_pos_right C h.factor_pos)
    rcases rec (by omega) b nt small lc len with ok | non
    · exact Or.inl (lift ok)
    obtain ⟨L⟩ := non
    exact Or.inr (h.cons hj v.s a b M eq hi' step quiet L)

theorem no_roster (L : Roster S (plan n) D) : False := by
  have room : (plan n).bands*n < (plan n).count := by
    change 1000000*n < 1000000*(n+1)
    omega
  obtain ⟨J,large,cmp⟩ := L.select room
  obtain ⟨C,sub,size,_⟩ := L.pack cmp (fun _ _ => Observers.digits _) J (Subset.refl _)
  have length := v.h.sized.code_inside (J.card_le_univ.trans_eq (Fintype.card_fin _))
  have win : (plan n).window D ≤ radius D :=
    (Nat.le_mul_of_pos_left _ (pow_pos v.h.dp 2)).trans v.h.walk_room
  have b := (card_le_card sub).trans (v.relative (Subset.refl _) (length.trans win))
  rw [size,sq n,pow_mul] at b
  have e := Nat.le_of_mul_le_mul_right b (card_pos.mpr ⟨1,v.s.unit⟩)
  exact (Nat.pow_lt_pow_right v.h.dt large).not_ge (e.trans (Nat.pow_le_pow_left v.h.two_pow _))

theorem series : Built (S^(width D)) (gen S) := by
  have h := v.h
  have start : S ⊆ S^(seed n^4) := subset_pow v.s.unit (pow_pos h.sp _).ne'
  rcases v.run _ le_rfl v.s (gen S).le_normalizer start le_rfl h.start_length with ok | non
  · exact ok
  obtain ⟨L⟩ := non
  have b := (spin_sub v.s (show S ⊆ S^D from subset_pow v.s.unit h.dp.ne') _).trans
    (pow_subset_pow_right v.s.unit (h.fringe_big (h.fringe_cap le_rfl)))
  have cap : long D * factor n^(rounds n) ≤ (plan n).peak D := by
    apply (Nat.mul_le_mul_left _ (h.iterate le_rfl)).trans
    rw [long,← pow_succ]
    exact h.sized.max_pow (by decide)
  exact (v.no_roster ⟨L.obs,fun i => (L.origin i).trans (flatten_le v.s.unit b cap),L.quiet⟩).elim

end Bounded
end BGT.Gap.Squared
