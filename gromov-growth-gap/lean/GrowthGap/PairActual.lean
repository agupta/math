module
public import GrowthGap.PairState

/-! A pair of positive score gives actual progress. The difference
between predicted and actual radii costs the leakage of the left factor
times the displacement of the new word. -/

@[expose] public noncomputable section
namespace BGT.Gap.MixedDetector
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} (M : MixedDetector S u D) {g : G} {p : G × G}

theorem predicted (short : M.ShortPair p) (b : M.Z.d g ≤ (D:ℝ)^120*M.a) :
    len (M.Z.c g + M.Z.inc g p) ≤ (D:ℝ)^121*M.a := by
  apply (len_add _ _).trans
  apply (add_le_add b ((M.Z.inc_size g p).trans (M.pair_size short))).trans
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ M.h.rd1 (by decide : 101 ≤ 120)) M.ap.le
  linarith only [t,M.h.power_charge (by decide : 120 < 121)
    (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ)) M.ap.le]

theorem actual (loc : Inside M.P.dom (u.window D) g p)
    (short : M.ShortPair p) (b : M.Z.d g ≤ (D:ℝ)^120*M.a)
    (lim : M.Limited (update g p)) (gain : M.a^2*tiny D 12 ≤ M.Z.gain g p) :
    M.Z.d g^2 + M.a^2*tiny D 15 ≤ M.Z.d (update g p)^2 ∧
      M.Z.d (update g p) ≤ M.Z.d g + (D:ℝ)^102*M.a := by
  have e := M.move_error lim short
  constructor
  · let z := len (M.Z.c g + M.Z.inc g p)
    have t : z - M.Z.d (update g p) ≤ tiny D 4000*M.a :=
      (abs_sub_le_iff.mp ((M.Z.score_update loc).trans e)).2
    have low : (z - M.Z.d (update g p))*z ≤ tiny D 4000*M.a*((D:ℝ)^121*M.a) :=
      mul_le_mul t (M.predicted short b) (len_nn _) (mul_nonneg (M.h.tiny_pos _).le M.ap.le)
    have f := mul_le_mul_of_nonneg_right (M.h.tiny_charge (by decide : 121+15 < 4000)
      (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))) (sq_nonneg M.a)
    have r := mul_le_mul_of_nonneg_right (M.h.tiny_gap (by decide : 12 < 15)
      (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))) (sq_nonneg M.a)
    change M.a^2*tiny D 12 ≤ z^2 - M.Z.d g^2 at gain
    linarith only [low,f,r,gain,sq_nonneg (z-M.Z.d (update g p))]
  have h := (M.h.tiny_one 4000).trans (one_le_pow₀ M.h.rd1 (n := 101))
  have a := M.h.power_charge (by decide : 101 < 102)
    (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ)) M.ap.le
  linarith only [M.Z.update_upper loc,e,M.pair_size short,a,
    mul_le_mul_of_nonneg_right h M.ap.le]

end BGT.Gap.MixedDetector

namespace BGT.Gap.Observers
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} {M : MixedDetector S u D} (L : Observers M) {g : G}

structure State (n : ℕ) (g : G) : Prop where
  word : g ∈ S^(pathRadius u D n)
  current : M.Moved n g
  past : ∀ i ∈ L.I, (L.H i).Held n g

theorem initial : L.State 0 1 :=
  ⟨one_mem_pow M.s.unit,M.initial,fun _ _ => MixedDetector.initial_held _⟩

theorem step (le : n < D^270) (state : L.State n g) (b : M.Z.d g ≤ (D:ℝ)^120*M.a) :
    ∃ x : G, L.State (n+1) x ∧ M.Z.d g^2 + M.a^2*tiny D 15 ≤ M.Z.d x^2 ∧
      M.Z.d x ≤ M.Z.d g + (D:ℝ)^102*M.a := by
  obtain ⟨p,hp,good,gain⟩ := L.move b
  obtain ⟨a,c⟩ := M.pairs_in L.small hp
  have loc := M.local_update le state.word a c
  have t := M.moved_step state.current good.1 loc
  refine ⟨update g p,⟨update_mem M.s state.word a c,t,?_⟩,M.actual loc good.1 b
    (M.moved_limited le t) gain⟩
  intro i hi
  exact (L.H i).held_step le (state.past i hi) (good.2 i hi)
    ((L.H i).local_update le state.word a c)

end BGT.Gap.Observers
