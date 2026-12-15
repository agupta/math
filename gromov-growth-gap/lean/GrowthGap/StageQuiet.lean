module
public import GrowthGap.StageTower

/-! Later alphabets have small projected translations and rotations
for all detectors constructed at earlier stages. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S T U V : Finset G}
  {D n : ℕ} {x : G}

namespace MixedDetector
variable {u : Plan} (M : MixedDetector S u D)

structure Quiet (x : G) : Prop where
  size : M.O.q x ≤ (D:ℝ)^3
  flux : M.Z.flux x ≤ M.eta 6000
  turn : M.Z.turn x ≤ M.eta 6000
  dist : M.Z.d x ≤ M.eta 6000

theorem words (inc : T ⊆ M.B^D) (hn : n ≤ D) : T^n ⊆ M.B^(D^2) :=
  flatten_le M.alpha.unit inc ((Nat.mul_le_mul_left _ hn).trans_eq (sq D).symm)

theorem power_small (inc : T ⊆ M.B^D)
    (small : ∀ t ∈ T, M.Z.Near t (M.eta 7000) ∧ M.Z.d t ≤ M.eta 6900)
    (hn : n ≤ D) (hx : x ∈ T^n) :
    M.Z.Near x ((n:ℝ)*M.eta 7000) ∧ M.Z.d x ≤ n*M.eta 6800 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at hx
    subst x
    simp only [Nat.cast_zero,zero_mul,Slice.d,Slice.c,M.O.zero,Matrix.mulVec_zero,len_zero]
    exact ⟨M.Z.near_one,le_rfl⟩
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,t,ht,rfl⟩ := mem_mul.mp hx
    have e := M.slack
    have w := M.words inc (show n ≤ D by omega) hy
    have yn := M.inside w le_rfl
    have tn := M.inside (inc ht) (by omega)
    obtain ⟨ay,dy⟩ := ih (by omega) hy
    obtain ⟨at',dt⟩ := small _ ht
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    refine ⟨M.Z.near_mul yn tn ay at', (M.Z.product yn tn).trans ?_⟩
    have f := mul_le_mul (M.short_flux w le_rfl) (M.short_q (inc ht) (by omega))
      (M.O.motion.nn _) (M.eta_pos _).le
    linarith only [f,dy,dt,M.eta_gap (by decide : 6800 < 6900)
      (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ)),
      M.eta_charge (by decide : 3+6800 < 7998) (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))]

theorem power_quiet (inc : T ⊆ M.B^D)
    (small : ∀ t ∈ T, M.Z.Near t (M.eta 7000) ∧ M.Z.d t ≤ M.eta 6900)
    (hx : x ∈ T^D) : M.Quiet x := by
  have w := M.words inc le_rfl hx
  obtain ⟨a,d⟩ := M.power_small inc small le_rfl hx
  refine ⟨M.short_q w le_rfl,(M.short_flux w le_rfl).trans (M.eta_mono (by decide)),?_,
    d.trans (M.eta_gap (by decide) le_rfl)⟩
  have e := M.Z.near_mass a
  have s : Spectral.mass M.Z.Q ≤ (D:ℝ)^2 :=
    M.Z.size.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast M.h.small (by decide)) _)
  have f : D * M.eta 7000 * D ≤ M.eta 6000 := by
    rw [mul_right_comm,← sq]
    exact M.eta_pay (by decide)
  apply le_of_sq_le_sq _ (M.eta_pos _).le
  apply e.trans
  have q : 0 ≤ (D:ℝ)*M.eta 7000*D :=
    mul_nonneg (mul_nonneg M.h.rdp.le (M.eta_pos _).le) M.h.rdp.le
  have b := pow_le_pow_left₀ q f 2
  rw [mul_pow ((D:ℝ)*M.eta 7000)] at b
  exact (mul_le_mul_of_nonneg_left s (sq_nonneg _)).trans b

end MixedDetector

namespace MixedDetector
variable {u : ℕ} (M : MixedDetector S (relativePlan u) D)

theorem later (eq : M.B = spin S T (span u)) (t : Alphabet T)
    (a : Alphabet U) (sub : U ⊆ T^(2*colors u))
    (near : ∀ w ∈ spin S U (span u), M.Z.Near w (1/100))
    (inc : V ⊆ (layers U u (u+1))^D) :
    ∀ x ∈ spin S V (span u), M.Quiet x := by
  have b : spin S (layers U u (u+1)) (span u) ⊆ M.B^D := by
    rw [eq]
    exact spin_product M.s ((layers_local M.frame t a sub le_rfl).trans
      (pow_subset_pow_right t.unit M.frame.stage_le))
  exact fun _ hx => M.power_quiet b (M.layers_shrink eq a sub near) (spin_product M.s inc hx)

end MixedDetector

theorem Frame.stage (h : Frame u D) (v : Ready S u D) (t : Alphabet T)
    (ts : T ⊆ S^D) (bad : ¬FiniteDown (gen T)) :
    ∃ (M : MixedDetector S (relativePlan u) D) (V : Finset G), M.B = spin S T (span u) ∧
      V ⊆ T^(stageCost u) ∧ Alphabet V ∧
      (∀ W ⊆ V^D, ∀ x ∈ spin S W (span u), M.Quiet x) ∧
      ∀ n : ℕ, Series (S^(D^4)) n (gen V) → Series (S^(D^4)) (n+(u+1)) (gen T) := by
  obtain ⟨M,eq⟩ := h.detector v t ts bad
  obtain ⟨U,sub,a,fi,near⟩ := M.subgroup t (by rw [eq]; exact spin_base v.alpha)
  refine ⟨M,_,eq,layers_local h t a sub le_rfl,layers_alpha a _ _,
    fun _ inc => M.later eq t a sub near inc,?_⟩
  intro n prev
  exact (layers_lift h v t a sub ts le_rfl prev).extend (gen_power sub) fi

end BGT.Gap
