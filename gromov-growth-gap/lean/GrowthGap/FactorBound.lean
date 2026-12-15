module
public import GrowthGap.FactorSchedule

/-! Ruling out the large normal diameter obstruction under a simple
section bound on the separating finite image. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Finset Subgroup Diameter Gap Classical
open scoped Pointwise

variable {ι T : Type} [Group T] {m b D : ℕ}

theorem no_slow [Finite T] (le : Nat.card T ≤ D) : ¬SlowSimpleBall T m D := by
  rintro ⟨_,X,u,i,t,_,x,h⟩
  exact h (Squared.small_ball ⟨u,i⟩ ((count _).trans le) x (by rw [show gen X = ⊤ from t]; trivial))

variable [Finite ι] [Nonempty ι] [Finite T] [IsSimpleGroup T]

omit [Nonempty ι] [IsSimpleGroup T] in
theorem group_size (size : Nat.card T < 2^m) (few : Nat.card ι < m)
    (M : Subgroup (MulAut (ι → T))) : Nat.card M < 2^(m^4+1) := by
  have t : Nat.card (ι → T) ≤ 2^(m*m) := by
    rw [Nat.card_fun,pow_mul]
    exact (Nat.pow_le_pow_left size.le _).trans (Nat.pow_le_pow_right (by positivity) few.le)
  apply lt_of_le_of_lt (M.card_le_card_group.trans (autos t))
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

theorem group_order (n : Full T) (sz : Nat.card T ≤ b) (few : Nat.card ι < m)
    {M : Subgroup (MulAut (ι → T))} (small : SmallSections M b) :
    Orders M (maximum m b) := by
  have up : Nat.card T ^ Nat.card T ≤ b^b :=
    (Nat.pow_le_pow_right Nat.card_pos sz).trans (Nat.pow_le_pow_left sz _)
  have size := Nat.mul_le_mul few.le up
  have pos : 1 ≤ Nat.card ι * Nat.card T ^ Nat.card T :=
    Nat.mul_pos Nat.card_pos (Nat.pow_pos Nat.card_pos)
  exact fun g => ((detected n M).orders pos small g).trans (Nat.pow_le_pow_left size _)

theorem no_long (big : 2 ≤ b) (n : Full T) (sz : Nat.card T ≤ b)
    (size : Nat.card T < 2^m) (few : Nat.card ι < m)
    {M : Subgroup (MulAut (ι → T))} (small : SmallSections M b) :
    ¬ LongNormalBall M (barrier m b) := by
  rintro ⟨_,X,u,i,norm,x,hx,out⟩
  let A := gen X
  have order := group_order n sz few small
  have cap := (A.card_le_card_group).trans_lt (group_size size few M)
  have d : Cayley A (barrier m b) :=
    Cayley.mono (poly big (small.sub A) cap (order.sub A)) (barrier_fit (by omega) b)
  have node : Forest.Node X 1 A := ⟨norm,X,⟨u,i⟩,by rw [pow_one],rfl⟩
  have mem := d.of_node node hx
  rw [one_mul] at mem
  exact out mem

end BGT.Factors
