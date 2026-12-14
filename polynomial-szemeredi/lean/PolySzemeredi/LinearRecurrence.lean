import Mathlib

/-!
# `templates.tex` §3: unconditional components of Proposition 3.1 and Lemma 3.2

`templates.tex` §3 ("A finite linear recurrence lemma", l.310–494) proves
Proposition 3.1 using the LSS inverse theorem, Lemma 3.2 (via the
quantitative character criterion derived from Leng Theorem 4) and Lemma 3.3
(nilsequence flattening). Those analytic inputs are **not** formalized (see
`Interfaces.lean` and `FORMALIZATION.md`). This file proves, unconditionally,
every elementary step of the argument that does not involve nilsequences.

* **Base-`B` encoding of the grid** (l.443–452). Signed digits with
  `|c_a| < B` represent `0` only trivially (`signed_digits_eq_zero`). Hence the
  encoding `n(x) = ∑ x_a B^{a-1}` is injective on `[T]^D`
  (`encode_injOn`), and two-face equations hold for the encoded values iff
  they hold digitwise (`encode_face_iff`) when `B > 2T`; the paper uses
  `B = 5T`.
* **Lifting from `𝔽_p`** (l.444–446). A two-face equation modulo `p > 2T`
  among points of `[T]^D` holds over `ℤ` (`modp_face_lift`).
* **Density increment** (l.462–468). If the weighted absolute grid means of a
  mean-zero `f` are `≥ 4κ/5` and their signed sum is `≤ κ/10` in modulus, some
  grid has mean `≥ κ/4` (`density_increment_pigeonhole`).
* **Number of increments** (l.475–478). There are at most `4/κ + 1`
  (`increments_bound`).
* **Regridding** (l.470–474). If `V` contains the diagonal, the homothety
  `z ↦ b + qz` preserves `V` (`regrid_mem_iff`). A polynomial nonzero on `V`
  stays nonzero after pull-back (`regrid_nonvanishing`), with no larger total
  degree (`totalDegree_bind₁_le_of_le_one`).
* **Lemma 3.2, induction step** (l.343–351), with `‖·‖_𝕋` the distance to
  `ℤ`. The error of `q = |a_i| t` is at most `u/4 + L^j R^{-j/2}`
  (`power_step`). Also the exponent recursion
  `A_j(l) = (2l)^{C'}(1 + A_j(l-1))` gives `A_j(l) ≤ (Cl)^{Cl}`
  (`A_rec_le`).
-/

open Finset BigOperators

namespace PolySzemeredi.LinearRecurrence

/-! ### Base-`B` digits -/

/-- Signed digits `|c_a| < B` represent zero only trivially. -/
theorem signed_digits_eq_zero {D : ℕ} (B : ℤ) (c : Fin D → ℤ) (hc : ∀ a, |c a| < B)
    (h : ∑ a, c a * B ^ (a : ℕ) = 0) : c = 0 := by
  induction D with
  | zero => funext a; exact a.elim0
  | succ D ih =>
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have hB : 0 < B := lt_of_le_of_lt (abs_nonneg _) (hc 0)
    have hsum : ∑ a : Fin D, c a.succ * (B ^ (a : ℕ) * B) =
        B * ∑ a : Fin D, c a.succ * B ^ (a : ℕ) := by
      rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
    rw [hsum] at h
    have hdvd : B ∣ c 0 := ⟨-∑ a : Fin D, c a.succ * B ^ (a : ℕ), by linarith⟩
    have h0 : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (hc 0)
    rw [h0, zero_add] at h
    have htail : ∑ a : Fin D, c a.succ * B ^ (a : ℕ) = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hB.ne'
      · exact h'
    have := ih (fun a => c a.succ) (fun a => hc a.succ) htail
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · exact h0
    · exact congrFun this a

/-- The encoding `n(x) = ∑_a x_a B^a` of `ℤ^D` into `ℤ` (`templates.tex`
l.443, with `B = 5T`). -/
def encode {D : ℕ} (B : ℤ) (x : Fin D → ℤ) : ℤ := ∑ a, x a * B ^ (a : ℕ)

/-- The grid `[T]^D`. -/
def grid (D : ℕ) (T : ℤ) : Set (Fin D → ℤ) := {x | ∀ a, 1 ≤ x a ∧ x a ≤ T}

/-- **Two-face equations transfer through the encoding** when `B > 2T`
(`templates.tex` l.446–449). -/
theorem encode_face_iff {D : ℕ} (T B : ℤ) (hB : 2 * T < B) {x y z w : Fin D → ℤ}
    (hx : x ∈ grid D T) (hy : y ∈ grid D T) (hz : z ∈ grid D T) (hw : w ∈ grid D T) :
    encode B x + encode B y = encode B z + encode B w ↔ x + y = z + w := by
  constructor
  · intro h
    have hc := signed_digits_eq_zero B (fun a => x a + y a - z a - w a)
      (fun a => by
        have := hx a; have := hy a; have := hz a; have := hw a
        rw [abs_lt]; constructor <;> linarith)
      (by
        have : ∑ a, (x a + y a - z a - w a) * B ^ (a : ℕ) =
            encode B x + encode B y - encode B z - encode B w := by
          simp only [encode, ← sum_add_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun a _ => by ring
        rw [this]; linarith)
    funext a
    have := congrFun hc a
    simp only [Pi.zero_apply] at this
    simp only [Pi.add_apply]; linarith
  · intro h
    have : encode B (x + y) = encode B (z + w) := by rw [h]
    simpa [encode, add_mul, sum_add_distrib] using this

/-- The encoding is injective on `[T]^D` when `B > T`. -/
theorem encode_injOn {D : ℕ} (T B : ℤ) (hB : T < B) : Set.InjOn (encode (D := D) B) (grid D T) := by
  intro x hx z hz h
  have hc := signed_digits_eq_zero B (fun a => x a - z a)
    (fun a => by
      have := hx a; have := hz a
      rw [abs_lt]; constructor <;> linarith)
    (by
      have : ∑ a, (x a - z a) * B ^ (a : ℕ) = encode B x - encode B z := by
        simp only [encode, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => by ring
      rw [this, h, sub_self])
  funext a
  have := congrFun hc a
  simp only [Pi.zero_apply] at this
  linarith

/-- **Lifting from `ℤ/p`** (`templates.tex` l.444–446). A two-face equation
modulo `p > 2T` among points of `[T]^D` holds in `ℤ^D`. -/
theorem modp_face_lift {D : ℕ} (T p : ℤ) (hp : 2 * T < p) {x y z w : Fin D → ℤ}
    (hx : x ∈ grid D T) (hy : y ∈ grid D T) (hz : z ∈ grid D T) (hw : w ∈ grid D T)
    (hmod : ∀ a, p ∣ x a + y a - z a - w a) : x + y = z + w := by
  funext a
  have h0 := Int.eq_zero_of_abs_lt_dvd (hmod a) (by
    have := hx a; have := hy a; have := hz a; have := hw a
    rw [abs_lt]; constructor <;> linarith)
  simp only [Pi.add_apply]; linarith

/-! ### Density increment -/

/-- **Density increment pigeonhole** (`templates.tex` l.462–468). Let the
retained grids have weights `w_i ≥ 0` of total at most `1`, and let `m_i` be
the means of `f = 1_A - α 1_{[T]^D}` on them. If `∑ w_i |m_i| ≥ 4κ/5` and
`|∑ w_i m_i| ≤ κ/10`, some grid has `m_i ≥ κ/4`, i.e. density `≥ α + κ/4`. -/
theorem density_increment_pigeonhole {ι : Type*} (s : Finset ι) (w m : ι → ℝ) (κ : ℝ)
    (hκ : 0 < κ) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (habs : 4 * κ / 5 ≤ ∑ i ∈ s, w i * |m i|) (hsigned : |∑ i ∈ s, w i * m i| ≤ κ / 10) :
    ∃ i ∈ s, κ / 4 ≤ m i := by
  by_contra hcon
  push_neg at hcon
  have hpt : ∀ i ∈ s, w i * |m i| + w i * m i ≤ w i * (κ / 2) := by
    intro i hi
    have hm := hcon i hi
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw0 i hi)
    rcases le_total 0 (m i) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have h1 := sum_le_sum hpt
  rw [sum_add_distrib, ← sum_mul] at h1
  have h2 : (∑ i ∈ s, w i) * (κ / 2) ≤ κ / 2 := by nlinarith
  have h3 := neg_abs_le (∑ i ∈ s, w i * m i)
  linarith

/-- **At most `4/κ + 1` increments** (`templates.tex` l.475–476). A density
that starts at `≥ 0`, never exceeds `1`, and grows by `κ/4` at each of `n`
steps satisfies `n ≤ 4/κ`. -/
theorem increments_bound (α : ℕ → ℝ) (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (h0 : 0 ≤ α 0)
    (h1 : α n ≤ 1) (hstep : ∀ i < n, α i + κ / 4 ≤ α (i + 1)) : (n : ℝ) ≤ 4 / κ := by
  have : ∀ i ≤ n, α 0 + i * (κ / 4) ≤ α i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have := hstep i (by omega)
      have := ih (by omega)
      push_cast; linarith
  have := this n le_rfl
  rw [le_div_iff₀ hκ]; nlinarith

/-! ### Regridding (l.470–474) -/

section Regrid

variable {k D : ℕ}

/-- The homothety `z ↦ (b + q z_j)_j` on `(ℚ^D)^k`. -/
def regrid (b : Fin D → ℚ) (q : ℚ) (z : Fin k → Fin D → ℚ) : Fin k → Fin D → ℚ :=
  fun j => b + q • z j

/-- **Regridding preserves `V`** when `V` contains the diagonal, and is
invertible on `V` for `q ≠ 0` (`templates.tex` l.470–472). -/
theorem regrid_mem_iff (V : Submodule ℚ (Fin k → Fin D → ℚ))
    (hdiag : ∀ e : Fin D → ℚ, (fun _ => e) ∈ V) (b : Fin D → ℚ) {q : ℚ} (hq : q ≠ 0)
    (z : Fin k → Fin D → ℚ) : regrid b q z ∈ V ↔ z ∈ V := by
  have hsplit : regrid b q z = (fun _ => b) + q • z := by
    funext j; simp [regrid]
  rw [hsplit]
  constructor
  · intro h
    have h' : q • z ∈ V := by
      have := V.sub_mem h (hdiag b); simpa using this
    have := V.smul_mem q⁻¹ h'
    rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at this
  · intro h
    exact V.add_mem (hdiag b) (V.smul_mem q h)

/-- The pulled-back function is nonzero somewhere on `V` iff the original is. -/
theorem regrid_nonvanishing (V : Submodule ℚ (Fin k → Fin D → ℚ))
    (hdiag : ∀ e : Fin D → ℚ, (fun _ => e) ∈ V) (b : Fin D → ℚ) {q : ℚ} (hq : q ≠ 0)
    (F : (Fin k → Fin D → ℚ) → ℚ) :
    (∃ z ∈ V, F (regrid b q z) ≠ 0) ↔ (∃ z ∈ V, F z ≠ 0) := by
  constructor
  · rintro ⟨z, hz, hF⟩
    exact ⟨_, (regrid_mem_iff V hdiag b hq z).mpr hz, hF⟩
  · rintro ⟨z, hz, hF⟩
    refine ⟨regrid (-q⁻¹ • b) q⁻¹ z, (regrid_mem_iff V hdiag _ (inv_ne_zero hq) z).mpr hz, ?_⟩
    have : regrid b q (regrid (-q⁻¹ • b) q⁻¹ z) = z := by
      funext j a
      simp only [regrid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring
    rwa [this]

/-- Substituting polynomials of total degree `≤ 1` does not raise total degree.
This is the degree half of "the pulled-back polynomial stays nonzero on `V` and
has the same degree bound" (l.472–473). -/
theorem totalDegree_bind₁_le_of_le_one {σ τ : Type*} (f : σ → MvPolynomial τ ℚ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ ℚ) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun v hv => ?_)
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hv)
  refine (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _).trans ?_
  calc ∑ i ∈ v.support, v i * (f i).totalDegree ≤ ∑ i ∈ v.support, v i * 1 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hf i)
    _ = v.sum fun _ e => e := by simp [Finsupp.sum]

end Regrid

/-! ### Lemma 3.2: the induction step and the exponent recursion -/

/-- Distance to the nearest integer, `‖x‖_𝕋`. -/
noncomputable def tnorm (x : ℝ) : ℝ := |x - round x|

lemma tnorm_le_abs_sub_int (x : ℝ) (n : ℤ) : tnorm x ≤ |x - n| := round_le x n

lemma tnorm_add_int (x : ℝ) (n : ℤ) : tnorm (x + n) = tnorm x := by
  simp [tnorm, round_add_intCast]

lemma tnorm_add_le (x y : ℝ) : tnorm (x + y) ≤ tnorm x + tnorm y := by
  calc tnorm (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := tnorm_le_abs_sub_int _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _

lemma tnorm_neg (x : ℝ) : tnorm (-x) = tnorm x := by
  unfold tnorm
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by push_cast; rw [← abs_neg]; ring_nf
  · calc |x - round x| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le _ _
      _ = |-x - round (-x)| := by push_cast; rw [← abs_neg]; ring_nf

lemma tnorm_nsmul_le (x : ℝ) (n : ℕ) : tnorm (n * x) ≤ n * tnorm x := by
  induction n with
  | zero => simp [tnorm]
  | succ n ih =>
    push_cast
    calc tnorm ((n + 1) * x) = tnorm (n * x + x) := by ring_nf
      _ ≤ tnorm (n * x) + tnorm x := tnorm_add_le _ _
      _ ≤ n * tnorm x + tnorm x := by linarith
      _ = (n + 1) * tnorm x := by ring

lemma tnorm_zsmul_le (x : ℝ) (n : ℤ) : tnorm (n * x) ≤ |(n : ℝ)| * tnorm x := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [Int.cast_natCast, Nat.abs_cast]; exact tnorm_nsmul_le x k
  · simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, neg_mul, tnorm_neg]
    exact tnorm_nsmul_le x k

lemma tnorm_nonneg (x : ℝ) : 0 ≤ tnorm x := abs_nonneg _

/-- **Lemma 3.2, induction step** (`templates.tex` l.343–351). Let `a ∈ ℤ^l`
with `|a|_∞ ≤ L` and `‖a·α‖_𝕋 ≤ L R^{-j}`, let `a_i ≠ 0`, `1 ≤ t ≤ √R`, and
`‖t^j α_h‖_𝕋 ≤ u/(4lL^j)` for `h ≠ i`. Then `q = |a_i| t` satisfies
`‖q^j α_i‖_𝕋 ≤ u/4 + L^j R^{-j/2}`. -/
theorem power_step {l : ℕ} (α : Fin l → ℝ) (a : Fin l → ℤ) (i : Fin l) (j : ℕ) (hj : 1 ≤ j)
    (L R u : ℝ) (hL : 1 ≤ L) (hR : 0 < R) (hu : 0 ≤ u) (t : ℕ) (ht : (t : ℝ) ≤ Real.sqrt R)
    (ha : ∀ h, |(a h : ℝ)| ≤ L) (hai : a i ≠ 0)
    (hrow : tnorm (∑ h, (a h : ℝ) * α h) ≤ L * R⁻¹ ^ j)
    (hother : ∀ h, h ≠ i → tnorm ((t : ℝ) ^ j * α h) ≤ u / (4 * l * L ^ j)) :
    tnorm ((|(a i : ℝ)| * t) ^ j * α i) ≤ u / 4 + L ^ j * (Real.sqrt R)⁻¹ ^ j := by
  classical
  set s : ℤ := Int.sign (a i) * |a i| ^ (j - 1) * (t : ℤ) ^ j with hs
  -- the identity `q^j α_i = s · (a·α) - ∑_{h≠i} s a_h α_h`, with `s a_h` integral multiples
  have hsplit : ∑ h, (a h : ℝ) * α h = (a i : ℝ) * α i + ∑ h ∈ univ.erase i, (a h : ℝ) * α h := by
    rw [← add_sum_erase _ _ (mem_univ i)]
  have hsign : (Int.sign (a i) : ℝ) * |(a i : ℝ)| ^ (j - 1) * (a i : ℝ) = |(a i : ℝ)| ^ j := by
    have hj' : j = (j - 1) + 1 := by omega
    rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg, abs_of_neg (by exact_mod_cast hneg)]
      conv_rhs => rw [hj', pow_succ]
      push_cast; ring
    · exact absurd hzero hai
    · rw [Int.sign_eq_one_of_pos hpos, abs_of_pos (by exact_mod_cast hpos)]
      conv_rhs => rw [hj', pow_succ]
      push_cast; ring
  have hid : (|(a i : ℝ)| * t) ^ j * α i =
      ((s : ℤ) : ℝ) * (∑ h, (a h : ℝ) * α h) -
        ∑ h ∈ univ.erase i, (((Int.sign (a i) * |a i| ^ (j - 1) * a h : ℤ)) : ℝ) *
          ((t : ℝ) ^ j * α h) := by
    rw [hsplit, hs]
    push_cast
    rw [mul_add, mul_sum]
    have hsum_eq : ∑ h ∈ univ.erase i, (Int.sign (a i) : ℝ) * |(a i : ℝ)| ^ (j - 1) *
        (t : ℝ) ^ j * ((a h : ℝ) * α h) = ∑ h ∈ univ.erase i, (Int.sign (a i) : ℝ) *
        |(a i : ℝ)| ^ (j - 1) * (a h : ℝ) * ((t : ℝ) ^ j * α h) :=
      sum_congr rfl fun h _ => by ring
    rw [hsum_eq, add_sub_cancel_right, mul_pow, ← hsign]
    ring
  rw [hid]
  -- bound the two pieces
  have hsabs : |((s : ℤ) : ℝ)| ≤ L ^ (j - 1) * (t : ℝ) ^ j := by
    rw [hs]; push_cast
    rw [abs_mul, abs_mul, abs_pow, abs_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ j)]
    have h1 : |(Int.sign (a i) : ℝ)| ≤ 1 := by
      rcases lt_trichotomy (a i) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; simp
      · simp [h]
      · rw [Int.sign_eq_one_of_pos h]; simp
    have h2 : |(a i : ℝ)| ^ (j - 1) ≤ L ^ (j - 1) := pow_le_pow_left₀ (abs_nonneg _) (ha i) _
    have h3 : (0 : ℝ) ≤ |(a i : ℝ)| ^ (j - 1) := by positivity
    calc |(Int.sign (a i) : ℝ)| * |(a i : ℝ)| ^ (j - 1) * (t : ℝ) ^ j
        ≤ 1 * L ^ (j - 1) * (t : ℝ) ^ j := by gcongr
      _ = L ^ (j - 1) * (t : ℝ) ^ j := by ring
  have hpiece1 : tnorm (((s : ℤ) : ℝ) * ∑ h, (a h : ℝ) * α h) ≤ L ^ j * (Real.sqrt R)⁻¹ ^ j := by
    refine (tnorm_zsmul_le _ s).trans ?_
    have hsqrt : (0 : ℝ) < Real.sqrt R := Real.sqrt_pos.mpr hR
    have htj : (t : ℝ) ^ j ≤ Real.sqrt R ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) ht _
    have hRj : R⁻¹ ^ j = ((Real.sqrt R)⁻¹ ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, inv_pow, Real.sq_sqrt hR.le, inv_pow]
    have hLj : L ^ j = L ^ (j - 1) * L := by
      rw [← pow_succ]; congr 1; omega
    have hsR : Real.sqrt R ^ j * ((Real.sqrt R)⁻¹ ^ j) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hsqrt.ne', one_pow]
    calc |((s : ℤ) : ℝ)| * tnorm (∑ h, (a h : ℝ) * α h)
        ≤ (L ^ (j - 1) * (t : ℝ) ^ j) * (L * R⁻¹ ^ j) :=
          mul_le_mul hsabs hrow (tnorm_nonneg _) (by positivity)
      _ ≤ (L ^ (j - 1) * Real.sqrt R ^ j) * (L * R⁻¹ ^ j) := by gcongr
      _ = L ^ j * (Real.sqrt R)⁻¹ ^ j * (Real.sqrt R ^ j * (Real.sqrt R)⁻¹ ^ j) := by
          rw [hRj, hLj]; ring
      _ = L ^ j * (Real.sqrt R)⁻¹ ^ j := by rw [hsR, mul_one]
  have hpiece2 : tnorm (∑ h ∈ univ.erase i, (((Int.sign (a i) * |a i| ^ (j - 1) * a h : ℤ)) : ℝ) *
      ((t : ℝ) ^ j * α h)) ≤ u / 4 := by
    have hsum_le : ∀ (S : Finset (Fin l)) (g : Fin l → ℝ),
        tnorm (∑ h ∈ S, g h) ≤ ∑ h ∈ S, tnorm (g h) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [tnorm]
      | insert x S hx ih =>
        rw [sum_insert hx, sum_insert hx]
        exact (tnorm_add_le _ _).trans (by linarith)
    refine (hsum_le _ _).trans ?_
    have hl : (0 : ℝ) < l := by
      have : 0 < l := Fin.pos i
      exact_mod_cast this
    have hLpos : 0 < L ^ j := by positivity
    have hterm : ∀ h ∈ univ.erase i,
        tnorm ((((Int.sign (a i) * |a i| ^ (j - 1) * a h : ℤ)) : ℝ) * ((t : ℝ) ^ j * α h)) ≤
          u / (4 * l) := by
      intro h hh
      refine (tnorm_zsmul_le _ _).trans ?_
      have hc : |(((Int.sign (a i) * |a i| ^ (j - 1) * a h : ℤ)) : ℝ)| ≤ L ^ j := by
        push_cast
        rw [abs_mul, abs_mul, abs_pow, abs_abs]
        have h1 : |(Int.sign (a i) : ℝ)| ≤ 1 := by
          rcases lt_trichotomy (a i) 0 with h | h | h
          · rw [Int.sign_eq_neg_one_of_neg h]; simp
          · simp [h]
          · rw [Int.sign_eq_one_of_pos h]; simp
        have h2 : |(a i : ℝ)| ^ (j - 1) ≤ L ^ (j - 1) := pow_le_pow_left₀ (abs_nonneg _) (ha i) _
        have hLj : L ^ j = L ^ (j - 1) * L := by rw [← pow_succ]; congr 1; omega
        calc |(Int.sign (a i) : ℝ)| * |(a i : ℝ)| ^ (j - 1) * |(a h : ℝ)|
            ≤ 1 * L ^ (j - 1) * L := by gcongr; exact ha h
          _ = L ^ j := by rw [hLj]; ring
      have ho := hother h (Finset.ne_of_mem_erase hh)
      calc |(((Int.sign (a i) * |a i| ^ (j - 1) * a h : ℤ)) : ℝ)| * tnorm ((t : ℝ) ^ j * α h)
          ≤ L ^ j * (u / (4 * l * L ^ j)) := mul_le_mul hc ho (tnorm_nonneg _) hLpos.le
        _ = u / (4 * l) := by field_simp
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((l - 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
    calc ((l - 1 : ℕ) : ℝ) * (u / (4 * l)) ≤ l * (u / (4 * l)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = u / 4 := by field_simp
  calc tnorm (((s : ℤ) : ℝ) * ∑ h, (a h : ℝ) * α h -
        ∑ h ∈ univ.erase i, (((Int.sign (a i) * |a i| ^ (j - 1) * a h : ℤ)) : ℝ) *
          ((t : ℝ) ^ j * α h))
      ≤ tnorm (((s : ℤ) : ℝ) * ∑ h, (a h : ℝ) * α h) +
        tnorm (∑ h ∈ univ.erase i, (((Int.sign (a i) * |a i| ^ (j - 1) * a h : ℤ)) : ℝ) *
          ((t : ℝ) ^ j * α h)) := by
        rw [sub_eq_add_neg]; exact (tnorm_add_le _ _).trans (by rw [tnorm_neg])
    _ ≤ L ^ j * (Real.sqrt R)⁻¹ ^ j + u / 4 := add_le_add hpiece1 hpiece2
    _ = u / 4 + L ^ j * (Real.sqrt R)⁻¹ ^ j := by ring

/-- The exponent recursion of Lemma 3.2 (`templates.tex` l.351–353):
`A(0) = 1`, `A(l+1) = (2(l+1))^{C'} (1 + A(l))`. -/
def A_rec (C' : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => (2 * (l + 1)) ^ C' * (1 + A_rec C' l)

lemma A_rec_pos (C' l : ℕ) : 1 ≤ A_rec C' l := by
  cases l with
  | zero => simp [A_rec]
  | succ l =>
    simp only [A_rec]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))

/-- `A(l) ≤ (2l)^{(C'+1) l}` for `l ≥ 1`. -/
lemma A_rec_le_aux (C' : ℕ) : ∀ l, 1 ≤ l → A_rec C' l ≤ (2 * l) ^ ((C' + 1) * l) := by
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl'
    · simp [A_rec, pow_succ]
    · have ih' := ih hl'
      have h1 : 1 + A_rec C' l ≤ 2 * A_rec C' l := by have := A_rec_pos C' l; omega
      have h2 : 2 * l ≤ 2 * (l + 1) := by omega
      calc A_rec C' (l + 1) = (2 * (l + 1)) ^ C' * (1 + A_rec C' l) := rfl
        _ ≤ (2 * (l + 1)) ^ C' * (2 * (2 * l) ^ ((C' + 1) * l)) := by
            apply Nat.mul_le_mul_left; exact h1.trans (Nat.mul_le_mul_left _ ih')
        _ ≤ (2 * (l + 1)) ^ C' * ((2 * (l + 1)) * (2 * (l + 1)) ^ ((C' + 1) * l)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 _)
        _ = (2 * (l + 1)) ^ ((C' + 1) * (l + 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; ring

/-- **`A_j(l) ≤ (Cl)^{Cl}`** with `C = C' + 2` (`templates.tex` l.331–332). -/
theorem A_rec_le (C' l : ℕ) (hl : 1 ≤ l) :
    A_rec C' l ≤ ((C' + 2) * l) ^ ((C' + 2) * l) := by
  refine (A_rec_le_aux C' l hl).trans ?_
  calc (2 * l) ^ ((C' + 1) * l) ≤ ((C' + 2) * l) ^ ((C' + 1) * l) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ ((C' + 2) * l) ^ ((C' + 2) * l) :=
        Nat.pow_le_pow_right (by nlinarith) (Nat.mul_le_mul_right _ (by omega))

end PolySzemeredi.LinearRecurrence
