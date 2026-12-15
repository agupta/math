module
public import GrowthGap.LayerWords
public import GrowthGap.GapLeibniz

/-! A group acting trivially on every layer of a soluble series has
small derived length modulo the last term. No solubility of G is needed. -/

@[expose] public noncomputable section
namespace BGT.Layers
open scoped commutatorElement
open Subgroup Gap

variable {G : Type} [Group G] {m i j c d : ℕ}

theorem lower_comm (H : Subgroup G) [H.Normal] (i j : ℕ) :
    ⁅down H H i,down H H j⁆ ≤ down H H (i+j+1) := by
  induction i generalizing j with
  | zero =>
    rw [zero_add,down,commutator_comm]
    exact le_rfl
  | succ i ih =>
    letI := down_normal H H (i+1+j+1)
    rw [down]
    apply three
    · rw [commutator_comm,commutator_comm H,
        show i+1+j+1 = i+(j+1)+1 by omega]
      exact ih (j+1)
    rw [commutator_comm (down H H j),show i+1+j+1 = i+j+1+1 by omega]
    exact commutator_mono (ih j) le_rfl

theorem lower_derived (G : Type) [Group G] (c i : ℕ) :
    Subgroup.derivedSeries G (c+i) ≤ down (Subgroup.derivedSeries G c) (Subgroup.derivedSeries G c) (2^i-1) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [← Nat.add_assoc,Subgroup.derivedSeries_succ]
    have pos : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
    exact (commutator_mono ih ih).trans ((lower_comm _ _ _).trans (by
      rw [pow_succ,show 2^i-1+(2^i-1)+1 = 2^i*2-1 by omega]))

theorem lower_central (central : ∀ i < d, ⁅Subgroup.derivedSeries G c,Subgroup.derivedSeries G i⁆ ≤
    Subgroup.derivedSeries G (i+1)) :
    down (Subgroup.derivedSeries G c) (Subgroup.derivedSeries G c) d ≤ Subgroup.derivedSeries G d := by
  induction d with
  | zero => exact le_top
  | succ d ih =>
    rw [down,commutator_comm]
    exact (commutator_mono le_rfl (ih (fun i h => central i (by omega)))).trans
      (central d (Nat.lt_succ_self _))

theorem stop (sm : c+1 ≤ d) (big : d < 2^(d-1-c))
    (central : ∀ i < d, ⁅Subgroup.derivedSeries G c,Subgroup.derivedSeries G i⁆ ≤ Subgroup.derivedSeries G (i+1)) :
    Subgroup.derivedSeries G (d-1) = Subgroup.derivedSeries G d := by
  let D := Subgroup.derivedSeries G c
  apply le_antisymm _ (Subgroup.derivedSeries_antitone G (Nat.sub_le _ _))
  have sub : Subgroup.derivedSeries G (d-1) ≤ down D D (2^(d-1-c)-1) :=
    (Subgroup.derivedSeries_antitone G (by omega : c+(d-1-c) ≤ d-1)).trans
      (lower_derived G c (d-1-c))
  apply sub.trans
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d ≤ 2^(d-1-c)-1 by omega)
  rw [hj,down_add]
  have h : down D D d ≤ Subgroup.derivedSeries G d := lower_central (G := G) (c := c) (d := d) central
  exact (down_le (normalizes_down D.le_normalizer d) j).trans h

end BGT.Layers
