module
public import GrowthGap.SquareQuiet

/-! Termination of the fixed-alphabet run. A long run gives a family
of detectors to which the paired-walk decoder applies. A short run
returns a contained alphabet and a lift of short chains. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S A X T : Finset G}
  {n D i j t a C : ℕ}

set_option exponentiation.threshold 1000000000

def Ended (S A : Finset G) (n D j : ℕ) : Prop :=
  ∃ X, Alphabet X ∧ X ⊆ (pool S A n j)^(factor n^j) ∧ Contained S X D ∧
    (ShortChain (S^(width D)) (gen X) → ShortChain (S^(width D)) (gen A))

structure Trail (S A : Finset G) (n D j : ℕ) where
  obs : Fin j → MixedDetector S (plan n) D
  origin : ∀ i, (obs i).B ⊆ (pool S A n j)^(factor n^j)
  quiet : ∀ i k, i < k → ∀ x ∈ (obs k).B, (obs i).Quiet x

theorem Scale.prepend (h : Scale n D) (hj : j+1 ≤ rounds n)
    (s : Alphabet S) (v : Alphabet A) (b : Alphabet T)
    (M : MixedDetector S (plan n) D) (eq : M.B = pool S A n (j+1))
    (sub : pool S T n j ⊆ (pool S A n (j+1))^(factor n))
    (quiet : ∀ x ∈ (pool S T n j)^D, M.Quiet x)
    (L : Trail S T n D j) : Nonempty (Trail S A n D (j+1)) := by
  refine ⟨⟨Fin.cons (α := fun _ => MixedDetector S (plan n) D) M L.obs,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,eq]
      exact fun _ hx => in_power (pool_alpha s v _ _).unit hx (pow_pos h.factor_pos _)
    | succ i =>
      rw [Fin.cons_succ,pow_succ']
      exact (L.origin i).trans (flatten sub)
  intro i k lt
  cases k using Fin.cases with
  | zero => exact False.elim ((Fin.not_lt_zero i) lt)
  | succ k =>
    rw [Fin.cons_succ]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact fun _ hx => quiet _ ((L.origin k).trans
        (pow_subset_pow_right (pool_alpha s b _ _).unit (h.iterate (by omega))) hx)
    | succ i =>
      rw [Fin.cons_succ]
      exact L.quiet _ _ (Fin.succ_lt_succ_iff.mp lt)

theorem Ready.run (v : Ready S n D) (ih : Safe (child n)) (j : ℕ)
    (hj : j ≤ rounds n) (a : Alphabet A) (norm : gen S ≤ (Subgroup.normalizer (gen A)))
    (sub : pool S A n j ⊆ S^C) (length : C*factor n^j ≤ D) :
    Ended S A n D j ∨ Nonempty (Trail S A n D j) := by
  have h := v.h
  induction j generalizing A C with
  | zero => exact Or.inr ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ j rec =>
    have short := sub.trans (pow_subset_pow_right v.s.unit
      ((Nat.le_mul_of_pos_right _ (pow_pos h.factor_pos _)).trans length))
    have ba : A ⊆ pool S A n (j+1) := spin_base v.s
    by_cases stop : Contained S A D
    · exact Or.inl ⟨A,a,fun _ hx => in_power (pool_alpha v.s a _ _).unit (ba hx)
        (pow_pos h.factor_pos _),stop,id⟩
    have escape : ¬Contained S (pool S A n (j+1)) D :=
      fun c => stop ((pow_subset_pow_left ba).trans c)
    obtain ⟨M,eq,rk⟩ := v.detector (pool_alpha v.s a _ _)
      (short.trans (pow_subset_pow_right v.s.unit (h.pow (by decide)))) escape
    obtain ⟨X,c,near⟩ := mixed_kernel M v.toSmall ih rk
    let T := descend S A (tier S X (n^2) n) n
    obtain ⟨b,nt,lift⟩ := c.descend a (ba.trans short) norm
    have next : pool S T n j ⊆ (pool S A n (j+1))^(factor n) :=
      h.step_pool v.s a (c.short (Nat.le_succ n)) j
    have quiet := active_quiet M c a eq short hj near
    have len : C*factor n*factor n^j ≤ D := by rwa [mul_assoc,← pow_succ']
    rcases rec (by omega) b nt (next.trans (flatten sub)) len with ⟨Y,y,ys,stop,up⟩ | trail
    · left
      exact ⟨Y,y,by rw [pow_succ']; exact ys.trans (flatten next),stop,lift ∘ up⟩
    obtain ⟨L⟩ := trail
    exact Or.inr (h.prepend hj v.s a b M eq next quiet L)

theorem runs (n D : ℕ) (h : Scale n D) (ih : Safe (child n)) : Runs n D := by
  intro G g d S A v e
  have inc : pool S A n (rounds n) ⊆ S^(2*(rounds n*band n)+seed n^3) :=
    spin_sub v.s e.sub _
  rcases v.run ih _ le_rfl e.alpha e.norm inc h.initial_room with ⟨X,x,xs,stop,lift⟩ | trail
  · refine ⟨X,x,xs.trans ?_,stop,lift⟩
    exact (pow_subset_pow_left (spin_mono v.s (h.pool_room le_rfl))).trans
      (pow_subset_pow_right (spin_alpha v.s e.alpha _).unit (h.iterate le_rfl))
  obtain ⟨L⟩ := trail
  have small := (flatten_le v.s.unit inc h.initial_room).trans
    (pow_subset_pow_right v.s.unit h.sized.max_le)
  exact (v.no_roster ⟨L.obs,fun i => (L.origin i).trans small,L.quiet⟩).elim

/-- Finite-scale diameter from a volume bound and local orders. -/
theorem safe (n : ℕ) : Safe n := safe_of_runs runs n

/-- The unified short-chain theorem. No order hypothesis is required. -/
theorem Small.series (v : Small S n D) : ShortChain (S^(width D)) (gen S) :=
  v.chain (safe _) (runs _ _ v.h (safe _))

end BGT.Gap.Squared
