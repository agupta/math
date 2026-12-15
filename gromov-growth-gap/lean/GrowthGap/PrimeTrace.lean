module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Bertrand

/-! A trace test for expansion. Reduce modulo a prime just above six
times the dimension. Small eigenvalues make this congruence an equality
for twice the dimension many powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Spectrum
open Matrix Polynomial Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p r : ℕ}

def embed : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix

theorem embed_injective : Function.Injective (embed (ι := ι)) := by
  intro A B e
  ext i j
  have t : (A i j : ℂ) = (B i j : ℂ) := congrArg (fun M => M i j) e
  exact_mod_cast t

theorem trace_embed (A : Matrix ι ι ℤ) : (embed A).trace = A.trace :=
  (AddMonoidHom.map_trace (Int.castRingHom ℂ) A).symm

theorem trace_mod (A : Matrix ι ι ℤ) (hp : p.Prime) :
    (p : ℤ) ∣ (A^p).trace - A.trace := by
  have : Fact p.Prime := ⟨hp⟩
  apply Int.ModEq.dvd
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  let f := Int.castRingHom (ZMod p)
  change f A.trace = f (A^p).trace
  rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace,Matrix.map_pow,
    ZMod.trace_pow_card,ZMod.pow_card]

theorem roots_spec (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ A.charpoly.roots ↔ z ∈ spectrum ℂ A := by
  rw [mem_roots A.charpoly_monic.ne_zero,mem_spectrum_iff_isRoot_charpoly]

theorem count_roots (A : Matrix ι ι ℂ) :
    A.charpoly.roots.card ≤ Fintype.card ι :=
  A.charpoly.card_roots'.trans_eq A.charpoly_natDegree_eq_dim

theorem trace_bound (A : Matrix ι ι ℤ) (small : ∀ z ∈ spectrum ℂ (embed A), ‖z‖ ≤ 3) :
    A.trace.natAbs ≤ 3*Fintype.card ι := by
  let s := (embed A).charpoly.roots
  have b : ‖s.sum‖ ≤ (s.card : ℝ) * 3 := by
    refine (norm_multiset_sum_le s).trans ?_
    have t : (s.map (‖·‖)).sum ≤ (s.map (‖·‖)).card • (3:ℝ) := by
      apply Multiset.sum_le_card_nsmul
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
      exact small _ ((roots_spec _ _).mp hz)
    rwa [Multiset.card_map,nsmul_eq_mul] at t
  have c := b.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (count_roots (embed A))) (by norm_num : (0:ℝ) ≤ 3))
  unfold s at c
  rw [← trace_eq_sum_roots_charpoly,trace_embed,Complex.norm_intCast,
    ← Int.cast_abs,← Nat.cast_natAbs,mul_comm (Fintype.card ι : ℝ)] at c
  exact_mod_cast c

theorem short_trace (A : Matrix ι ι ℤ) (rank : Fintype.card ι ≤ r) (hp : p.Prime)
    (lo : 6*r < p) (hi : p ≤ 12*r) (ne : (spectrum ℂ (embed A)).Nonempty)
    (small : ∀ z ∈ spectrum ℂ (embed A), ‖z‖^(24*r^2) ≤ 3)
    {j : ℕ} (hj : j < 2*r) :
    ((embed A)^j).trace = (((embed A)^p)^j).trace := by
  have bd (k : ℕ) (hk : k ≤ 24*r^2) : (A^k).trace.natAbs ≤ 3*r := by
    apply (trace_bound _ ?_).trans (Nat.mul_le_mul_left 3 rank)
    rw [map_pow,spectrum.map_pow_of_nonempty ne]
    rintro _ ⟨z,hz,rfl⟩
    rw [norm_pow]
    rcases le_total ‖z‖ 1 with q|q
    · exact (pow_le_one₀ (norm_nonneg z) q).trans (by norm_num)
    exact (pow_le_pow_right₀ q hk).trans (small _ hz)
  have lim : j*p ≤ 24*r^2 :=
    (Nat.mul_le_mul hj.le hi).trans_eq (by ring)
  have b := bd (j*p) lim
  rw [pow_mul] at b
  have c := bd j ((Nat.le_mul_of_pos_right _ hp.pos).trans lim)
  have t := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (trace_mod (A^j) hp)
    ((Int.natAbs_sub_le _ _).trans_lt (by omega))
  rw [← pow_mul, Nat.mul_comm p j, pow_mul, ← map_pow, ← map_pow,
    trace_embed,trace_embed,sub_eq_zero.mp t]

end BGT.Gap.Spectrum
