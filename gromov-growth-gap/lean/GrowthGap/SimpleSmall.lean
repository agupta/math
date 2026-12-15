module
public import GrowthGap.SimpleGapStatement
public import GrowthGap.SimpleCount

/-! Scale bookkeeping for the kernels of maps to a simple group. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Finset Subgroup Forest Gap Classical
open scoped Pointwise

variable {G T : Type} [Group G] [Group T] {m D W : ℕ}

theorem short_all [DecidableEq T] (no : ¬SlowSimpleBall T m D) {X : Finset T}
    (a : Alphabet X) (top : gen X = ⊤) (cap : (X^D).card < 2^m) (y : T) : y ∈ X^D :=
  by_contra fun h => no ⟨inferInstance,X,a.unit,a.inv,top,cap,y,h⟩

theorem short_simple [IsSimpleGroup T] (no : ¬SlowSimpleBall T m D)
    [DecidableEq G] {S : Finset G} (v : Room S m W) (lo : D ≤ W)
    {q : G →* T} (sur : Function.Surjective q) :
    Finite T ∧ Nat.card T < 2^m ∧ NormalDiameter T D := by
  let X := S.image q
  have t : gen X = ⊤ := by rw [show X = _ from rfl,gen_image,v.top,image_top sur]
  have c : (X^D).card < 2^m := by
    have cap := (card_le_card (pow_subset_pow_right v.s.unit
      (show D ≤ (2*m+W)*m+W by omega))).trans_lt v.cap
    unfold X
    rw [← image_pow]
    exact card_image_le.trans_lt cap
  have all := short_all no (alpha_image q v.s) t c
  have onto : Function.Surjective (fun z : ↥(X^D) => z.val) :=
    fun y => ⟨⟨y,all y⟩,rfl⟩
  letI : Finite T := Finite.of_surjective _ onto
  have size := Nat.card_le_card_of_surjective _ onto
  rw [Nat.card_eq_fintype_card (α := ↥(X^D)),Fintype.card_coe] at size
  refine ⟨inferInstance,size.trans_lt c,?_⟩
  intro _ Y one inv norm y hy
  rcases norm.eq_bot_or_eq_top with bot|top
  · rw [bot,mem_bot] at hy
    exact hy.symm ▸ one_mem_pow one
  have bound := Nat.card_le_card_of_injective (fun z : ↥(Y^D) => z.val) Subtype.val_injective
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at bound
  exact short_all no ⟨one,inv⟩ top (bound.trans_lt (size.trans_lt c)) _

theorem long_of_not_diameter (bad : ¬NormalDiameter G D) : LongNormalBall G D := by
  unfold NormalDiameter at bad
  push Not at bad
  exact bad

def window (D : ℕ) := (2*D)^5

theorem window_size (b : Forest.Budget m D) :
    (2*m+window D)*m+window D ≤ (2*D)^50 := by
  have h := b.dp
  have l := b.le
  have w : 2*D ≤ window D := b.two (by decide)
  have a : 2*m+window D ≤ (2*D)^6 := by
    rw [pow_succ]
    change 2*m + window D ≤ window D * (2*D)
    nlinarith
  have q := Nat.mul_le_mul a (by omega : m ≤ 2*D)
  rw [← pow_succ, show (6:ℕ)+1 = 7 by decide] at q
  have u : window D ≤ (2*D)^7 := b.pow (by decide)
  apply le_trans _ (b.pow (by decide : 8 ≤ 50))
  rw [pow_succ]
  have t := Nat.mul_le_mul_left ((2*D)^7) (by omega : 2 ≤ 2*D)
  omega

end BGT.Factors
