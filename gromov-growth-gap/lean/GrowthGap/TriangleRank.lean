module
public import GrowthGap.TriangleBalance

/-! Local linear rank at a single volume scale. The noise can be
uniform on any subset of the support. All tests concern a finite walk. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R : Law G} {N k d r b m w : ℕ} {S : Finset G} {A δ ε η : ℝ}

theorem Law.noise_cap (ne : S.Nonempty) (sub : S ⊆ P.dom) (unit : 1 ∈ P.dom)
    (room : b*2^m*k+1 ≤ N) (volume : (P.dom^N).card ≤ 2^w*S.card)
    (bits : 10^41*w ≤ m*r) :
    (P.noise (Law.uniform S ne) (b*2^m*k)).entropy ≤
      (P.noise (Law.uniform S ne) (b*k)).entropy + (m:ℝ)*((r:ℝ)/10^41) := by
  let Q := Law.uniform S ne
  have card : (P.noise Q (b*2^m*k)).dom.card ≤ 2^w*S.card :=
    (card_le_card ((Law.noise_dom (Q := Q) sub _).trans
      (pow_subset_pow_right unit room))).trans volume
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have e : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hi : (P.noise Q (b*2^m*k)).entropy ≤ Real.log (S.card:ℝ) + (w:ℝ) := by
    apply Law.entropy_le
    refine (Nat.cast_le.mpr card).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.exp_add,Real.exp_log p,mul_comm]
    apply mul_le_mul_of_nonneg_left _ p.le
    rw [← mul_one (w:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) e _
  refine hi.trans (add_le_add (P.noise_entropy ne _) ?_)
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast bits

namespace Orbit
variable (O : Orbit P ι N A δ)

/-- If the logarithmic volume budget per dyadic interval is at most
r / 10^41, a projection of rank at most r suffices. The two error
hypotheses are scores controlled by balancing, or by the support size
for a uniform walk. -/
theorem linear_rank (dom : R.Dominated P) (sym : P.Symm) (ne : S.Nonempty) (sub : S ⊆ P.dom)
    (rp : 0 < r) (rd : 2*r ≤ d) (kp : 0 < k) (mp : 0 < m) (rb : r^3 ≤ b)
    (room : 2*(k+b*2^m*k) ≤ N)
    (volume : (P.dom^N).card ≤ 2^w*S.card) (bits : 10^41*w ≤ m*r)
    (share : 1/10^10 ≤ 32*R.avg (fun s => O.q s^2))
    (drift : ((b*2^m:ℕ):ℝ)*Real.sqrt k*δ ≤ 1/10^15) (width : A ≤ Real.sqrt k/10^15)
    (ep : 0 ≤ ε)
    (tol : ∀ s ∈ P.dom, O.triangleErr R (2*k) s ≤ ((2*(r:ℝ)^3)⁻¹)^2 * ε^2)
    (acc : ∀ s ∈ R.dom, O.triangleErr R (2*k) s ≤ ((2*(r:ℝ)^3)⁻¹)^2 * η^2) :
    ∃ Z : Fine O R d ε η, Z.Q.rank ≤ r := by
  have cap := Law.noise_cap ne sub O.unit (by omega : b*2^m*k+1 ≤ N) volume bits
  exact O.triangle_fine dom kp (by omega) rp rd
    (O.signal_of_entropy dom sym (Q := Law.uniform S ne) sub rp kp mp rb room
      share drift width cap) ep tol acc

end Orbit
end BGT.Walks
