module
public import GrowthGap.SquareKernel
public import GrowthGap.TriangleRank

/-! The projection which supplies a digit at a restart. Here the
support is already trimmed and no reweighting is necessary. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Real
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {n D L r k m : ℕ}

set_option exponentiation.threshold 1000000000

theorem uniform_room (big : 4 ≤ L) (lim : 2^m ≤ L) :
    2*(L^512+L^500*2^m*L^512) ≤ L^1201 := by
  have lp : 0 < L := by omega
  have bound : L^500*2^m*L^512 ≤ L^1013 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lim)).trans_eq ?_
    rw [← pow_succ,← pow_add]
  have early := Nat.pow_le_pow_right lp (by decide : 512 ≤ 1013)
  calc
    _ ≤ 4*L^1013 := by omega
    _ ≤ L*L^1013 := Nat.mul_le_mul_right _ big
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right lp (by decide)

theorem uniform_precision (big : (10:ℝ)^15 ≤ L) (lim : 2^m ≤ L) :
    ((L^500*2^m:ℕ):ℝ)*sqrt (L^512:ℕ)*(((L:ℝ)^5000)⁻¹) ≤ 1/10^15 ∧
    (L:ℝ) ≤ sqrt (L^512:ℕ)/10^15 := by
  have lp : 0 < (L:ℝ) := by linarith
  have one : 1 ≤ (L:ℝ) := by linarith
  have a : sqrt (L^512:ℕ) = (L:ℝ)^256 := by
    rw [Nat.cast_pow,show 512 = (256:ℕ)*2 by decide,pow_mul,sqrt_sq (by positivity)]
  rw [a,Nat.cast_mul,Nat.cast_pow]
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ ≤ (L:ℝ)^500*L*L^256*L := by gcongr
      _ = (L:ℝ)^758 := by ring
      _ ≤ _ := pow_le_pow_right₀ one (by decide)
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_left big lp.le).trans
    ((sq _).symm.le.trans (pow_le_pow_right₀ one (by decide)))

theorem uniform_error (big : 4 ≤ (L:ℝ)) (rp : 0 < r) (rl : r ≤ L)
    (ctrl : P.Controls L) (O : Orbit P ι (L^1201) L (((L:ℝ)^5000)⁻¹))
    (hl : 2*L^512 ≤ L^1201) (s : G) (hs : s ∈ P.dom) :
    O.triangleErr P (2*L^512) s ≤ ((2*(r:ℝ)^3)⁻¹)^2 * (((L:ℝ)^200)⁻¹)^2 := by
  let l := 2*L^512
  let f := O.triangleErr P l
  have one : 1 ≤ (L:ℝ) := by linarith
  have lp := rp.trans_le rl
  have p := Nat.cast_pos (α := ℝ) |>.mpr lp
  have ll : 0 < l := by unfold l; positivity
  have ll' : 0 < (l:ℝ) := by positivity
  have bound : (l:ℝ)*P.avg f ≤ 2 := O.triangle_comm P.dominated_self ll (by unfold l; omega)
  have cap : f s ≤ (L:ℝ)*(2/(l:ℝ)) := by
    apply le_trans (ctrl f (fun x _ => O.triangleErr_nn _ _ x) s hs)
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ll').mpr (by rwa [mul_comm])) p.le
  refine cap.trans ?_
  unfold l
  push_cast
  field_simp
  calc
    _ ≤ (L:ℝ)*L^6 := by gcongr; norm_num; exact_mod_cast big
    _ = (L:ℝ)^7 := by ring
    _ ≤ _ := pow_le_pow_right₀ one (by decide)

theorem uniform_rank (h : Scale n D) (dl : D ≤ L)
    (sym : P.Symm) (ctrl : P.Controls L) (vol : (P.dom^(L^1201)).card < 2^(n^2))
    (O : Orbit P ι (L^1201) L (((L:ℝ)^5000)⁻¹)) :
    ∃ Z : Slice O (n^6) (((L:ℝ)^200)⁻¹), Z.Q.rank ≤ rank n := by
  have big := h.dlarge.trans dl
  have lp := h.dp.trans_le dl
  have lim : 2^bits n ≤ L := h.exp.symm.le.trans dl
  have room := uniform_room (by omega : 4 ≤ L) lim
  have q := uniform_precision (by exact_mod_cast (show 10^15 ≤ L by omega)) lim
  have rn : rank n ≤ n := Scale.rn
  have rl := rn.trans (h.nd.trans dl)
  have a : 2*rank n ≤ n^6 :=
    (Nat.mul_le_mul h.nt rn).trans (by rw [← sq]; exact Nat.pow_le_pow_right h.np (by decide))
  have cost := uniform_error (by exact_mod_cast show 4 ≤ L by omega) h.rp rl ctrl O
    (by omega)
  have share : (1:ℝ)/10^10 ≤ 32*P.avg (fun s => O.q s^2) := by
    unfold Orbit.q; rw [O.energy]; norm_num
  have rb := (Nat.pow_le_pow_left rl 3).trans
    (Nat.pow_le_pow_right lp (by decide : 3 ≤ 500))
  have cap := vol.le.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr P.nonempty))
  obtain ⟨Z,rk⟩ := O.linear_rank P.dominated_self sym P.nonempty Subset.rfl
    h.rp a (by positivity : 0 < L^512) h.bp rb room cap h.scale_bits share
      q.1 q.2 (by positivity) cost cost
  exact ⟨Z.toSlice,rk⟩

end BGT.Gap.Squared
