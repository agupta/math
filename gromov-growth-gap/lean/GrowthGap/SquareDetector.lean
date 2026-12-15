module
public import GrowthGap.SquareFine
public import GrowthGap.PairDigits

/-! Interface between the linear-rank projection and the paired-walk
product decoder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G} {n D : ℕ}

set_option exponentiation.threshold 1000000000

def plan (n : ℕ) : Plan := ⟨n,bits n,1000000,rounds n⟩

theorem Scale.sized (h : Scale n D) : Sized (plan n) D where
  big := h.large
  exp := h.exp
  bits_pos := h.bp
  speed := le_rfl
  count_le := h.many.trans (by simpa using h.sd (by decide : 1 ≤ 1000))
  small := h.small

theorem Ready.detector (v : Ready S n D) (t : Alphabet T) (inc : T ⊆ S^(D^2))
    (bad : ¬Contained S T D) :
    ∃ M : MixedDetector S (plan n) D, M.B = T ∧ M.Z.Q.rank ≤ rank n := by
  obtain ⟨ι,f,d,i,hi,B,O,Z,b,rk⟩ := v.mixed t inc bad
  refine ⟨⟨v.h.sized,v.s,T,t,B,i,hi,ι,O,b.lazy,?_,Z⟩,rfl,rk⟩
  intro s hs
  have a := b.active s (by rwa [B.dom])
  exact le_of_sq_le_sq ((O.triangleScore_q _ _ _).trans (a.trans (by norm_num))) (by norm_num)

theorem Small.no_roster (v : Small S n D) (L : Roster S (plan n) D) : False := by
  have room : (plan n).bands*n < (plan n).count := by
    change 1000000*n < 1000000*(n+1)
    omega
  obtain ⟨J,large,cmp⟩ := L.select room
  obtain ⟨C,sub,size,_⟩ := L.pack cmp (fun _ _ => Observers.digits _) J (Subset.refl _)
  have length := v.h.sized.code_inside (J.card_le_univ.trans_eq (Fintype.card_fin _))
  have win : (plan n).window D ≤ radius D :=
    (Nat.le_mul_of_pos_left _ (pow_pos v.h.dp 2)).trans v.h.walk_room
  have b := (card_le_card sub).trans_lt (v.below (length.trans win))
  rw [size] at b
  exact b.not_ge ((v.enough.trans (Nat.pow_le_pow_right v.h.dp large.le)).trans
    (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨1,v.s.unit⟩)))

end BGT.Gap.Squared
