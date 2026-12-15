module
public import GrowthGap.PairActual

/-! Follow the increasing path to the first crossing of each target
radius. These words supply the digits required by relative packing. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} {M : MixedDetector S u D} {r : ℝ}

namespace Observers
variable (L : Observers M)

theorem crossing_aux (rp : 0 ≤ r) (cap : r ≤ (D:ℝ)^120*M.a) (le : n ≤ D^270) :
    ∃ i ≤ n, ∃ g, L.State i g ∧ (r ≤ M.Z.d g ∨ (i = n ∧ n*(M.a^2*tiny D 15) ≤ M.Z.d g^2)) ∧
      M.Z.d g ≤ r + (D:ℝ)^102*M.a := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl,1,L.initial,Or.inr (by simp [M.Z.d_one]),by
      rw [M.Z.d_one]
      exact add_nonneg rp (mul_pos (pow_pos M.h.rdp _) M.ap).le⟩
  | succ n ih =>
    obtain ⟨i,hi,g,state,b,up⟩ := ih (by omega)
    by_cases hit : r ≤ M.Z.d g
    · exact ⟨i,by omega,g,state,Or.inl hit,up⟩
    obtain ⟨rfl,low⟩ := b.resolve_left hit
    obtain ⟨x,st,gain,hx⟩ := L.step le state ((le_of_not_ge hit).trans cap)
    exact ⟨_,le_rfl,x,st,Or.inr ⟨rfl,by rw [Nat.cast_succ]; linarith only [low,gain]⟩,
      hx.trans (add_le_add (le_of_not_ge hit) le_rfl)⟩

theorem crossing (rp : 0 ≤ r) (cap : r ≤ (D:ℝ)^120*M.a) :
    ∃ g ∈ S^(digitRadius u D), M.Limited g ∧
      (∀ j ∈ L.I, (L.H j).Limited g ∧ (L.H j).Z.d g ≤ (L.H j).a) ∧
      r ≤ M.Z.d g ∧ M.Z.d g ≤ r + (D:ℝ)^102*M.a := by
  have b : r^2 ≤ ((D^270:ℕ):ℝ)*(M.a^2*tiny D 15) := by
    apply (pow_le_pow_left₀ rp cap 2).trans
    rw [Nat.cast_pow,mul_pow,← pow_mul,tiny,← mul_assoc,← div_eq_mul_inv,
      le_div_iff₀ (pow_pos M.h.rdp _),mul_right_comm,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ M.h.rd1 (by decide)) (sq_nonneg _)
  obtain ⟨i,hi,g,state,low,up⟩ := L.crossing_aux rp cap (le_refl (D^270))
  exact ⟨g,M.s.pad state.word (M.h.path_inside hi),M.moved_limited hi state.current,
    fun j hj => ⟨(L.H j).moved_limited hi (state.past j hj).toMoved,
      (L.H j).held_dist hi (state.past j hj)⟩,
    low.elim id fun e => le_of_sq_le_sq (b.trans e.2) (M.Z.d_nonneg _),up⟩

end Observers

namespace MixedDetector
variable (H : MixedDetector S u D)

def target (i : Fin D) := (i.val:ℝ)*((D:ℝ)^110*H.a)

theorem target_nn (i : Fin D) : 0 ≤ H.target i :=
  mul_nonneg (Nat.cast_nonneg _) (mul_pos (pow_pos H.h.rdp _) H.ap).le

theorem target_cap (i : Fin D) : H.target i ≤ (D:ℝ)^120*H.a :=
  H.h.power_charge (by decide) (by exact_mod_cast i.isLt.le) H.ap.le

theorem target_gap {i j : Fin D} (lt : i < j) :
    H.target i + (D:ℝ)^102*H.a + (D:ℝ)^109*H.a ≤ H.target j := by
  have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt lt
  have t := mul_le_mul_of_nonneg_right e (mul_pos (pow_pos H.h.rdp 110) H.ap).le
  have a := H.h.power_charge (by decide : 109 < 110)
    (by linarith only [H.h.rlarge] : 2 ≤ (D:ℝ)) H.ap.le
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ H.h.rd1 (by decide : 102 ≤ 109)) H.ap.le
  unfold target
  linarith only [a,b,t]

end MixedDetector

theorem Observers.digits (L : Observers M) : Digits L := by
  choose f sub lim prev lo hi using fun i => L.crossing (M.target_nn i) (M.target_cap i)
  refine ⟨f,sub,lim,fun j hj i => prev i j hj,?_⟩
  have gap (i j : Fin D) (lt : i < j) : (D:ℝ)^109*M.a ≤ M.Z.d (f j)-M.Z.d (f i) := by
    linarith only [lo j,hi i,M.target_gap lt]
  intro i j ne
  rcases ne.lt_or_gt with lt|lt
  · rw [abs_sub_comm]
    exact (gap _ _ lt).trans (le_abs_self _)
  exact (gap _ _ lt).trans (le_abs_self _)

theorem Frame.unrestricted {w : ℕ} (h : Frame w D) (s : Alphabet S) (top : gen S = ⊤)
    (vol : Relative S w (outer w D)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H :=
  h.reduce s top vol (h.reduced (fun L => L.digits))

end BGT.Gap
