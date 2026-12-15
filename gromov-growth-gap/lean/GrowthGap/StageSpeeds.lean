module
public import GrowthGap.StageSequence
public import Mathlib.Combinatorics.Pigeonhole

/-! A logarithmic partition of the possible speeds. We only need
successive projections in a single part, so their speeds are comparable. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ}

namespace MixedDetector
variable (M : MixedDetector S u D)

def band : Fin (u.bands) :=
  ⟨M.i / u.bits,(Nat.div_lt_iff_lt_mul M.h.bits_pos).mpr (by rw [mul_comm]; exact M.index)⟩

theorem comparable (H : MixedDetector S u D) (e : M.band = H.band) :
    M.a ≤ H.a*D := by
  have t : M.i / u.bits = H.i / u.bits := congrArg Fin.val e
  have le : M.i ≤ H.i + u.bits := by
    have a := Nat.lt_mul_div_succ M.i M.h.bits_pos
    rw [t,Nat.mul_succ] at a
    have b := Nat.div_add_mod H.i (u.bits)
    omega
  apply (speed_mono le).trans
  rw [speed,pow_add,show (D:ℝ) = 2^(u.bits) by exact_mod_cast M.h.exp]
  exact le_rfl

end MixedDetector

/-- Paired-walk packing uses only these facts about a family of projections. -/
structure Roster (S : Finset G) (u : Plan) (D : ℕ) where
  obs : Fin u.count → MixedDetector S u D
  small : ∀ i, (obs i).B ⊆ S^(u.peak D)
  quiet : ∀ i j, i < j → ∀ x ∈ (obs j).B, (obs i).Quiet x

def Sequence.roster {w : ℕ} (L : Sequence S S w D (stages w)) :
    Roster S (relativePlan w) D := ⟨L.obs,
      fun i => (L.small i).trans (pow_subset_pow_right (L.obs i).s.unit
        ((L.obs i).h.max_pow (by decide))),L.quiet⟩

theorem Roster.select (L : Roster S u D) {n : ℕ} (room : u.bands*n < u.count) :
    ∃ J : Finset (Fin u.count), n < J.card ∧
      ∀ i ∈ J, ∀ j ∈ J, (L.obs i).a ≤ (L.obs j).a * D := by
  have a : Fintype.card (Fin u.bands)*n < Fintype.card (Fin u.count) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact room
  obtain ⟨b,hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun i => (L.obs i).band) a
  exact ⟨_,hb,fun _ hi _ hj =>
    MixedDetector.comparable _ _ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)⟩

/-- Conditions for constructing digits for one stage, relative to all
earlier stages selected in the same speed band. -/
structure Observers (M : MixedDetector S u D) where
  small : M.B ⊆ S^(u.peak D)
  I : Finset (Fin (u.count))
  H : Fin (u.count) → MixedDetector S u D
  speed : ∀ i ∈ I, M.a ≤ (H i).a * D
  quiet : ∀ i ∈ I, ∀ x ∈ M.B, (H i).Quiet x

namespace Observers
variable {M : MixedDetector S u D} (L : Observers M)

theorem count : L.I.card ≤ D := L.I.card_le_univ.trans (by
  rw [Fintype.card_fin]; exact M.h.count_le)

end Observers

namespace Roster
variable (L : Roster S u D) {J : Finset (Fin (u.count))}
  (cmp : ∀ i ∈ J, ∀ j ∈ J, (L.obs i).a ≤ (L.obs j).a * D)

def earlier (i : Fin (u.count)) (hi : i ∈ J) : Observers (L.obs i) where
  small := L.small i
  I := J.filter (· < i)
  H := L.obs
  speed _ hj := cmp i hi _ (mem_filter.mp hj).1
  quiet _ hj := L.quiet _ i (mem_filter.mp hj).2

end Roster

end BGT.Gap
