import Mathlib

/-!
# §1 and §5 of `tate-gal-cochains.tex`: f-, h- and γ-polynomials, and the
generating-function algebra of Lemma 5.1, Lemma 5.2 and Theorem 1.1

Paper reference: `papers/tate-gal-cochains.tex`, ll. 54–68 (definitions),
ll. 628–669 (Lemma 5.1), ll. 679–748 (Lemma 5.2), ll. 750–762 (proof of
Theorem 1.1), ll. 602–610 (Remark 4.3).

Everything in this file is proved unconditionally:

* combinatorial definitions of finite simplicial complexes, flagness, links,
  reduced `𝔽₂`-Betti numbers and flag `𝔽₂`-homology spheres;
* `hPoly`, `fPoly`, and `gamma` (the unique coefficients of the expansion
  (1.1), defined by triangular recursion);
* `gamma_eq_of_expansion` : uniqueness of the expansion (1.1);
* `gamma_formula` : from the Hilbert-numerator identity (5.1) of a pure
  resolution with Betti numbers `bᵢ`, the h-polynomial has the γ-expansion
  and `N γⱼ / 4ʲ = ∑ᵢ (-1)^(i-j) (i choose j) bᵢ` (paper l. 753–755).  No
  Dehn–Sommerville input is needed: (5.1) already forces the expansion;
* `descFactorial_two` : the line-bundle dimension count of Lemma 5.2,
  `∏_{a=1}^j 2(i-a+1) = 2ʲ j! (i choose j)` (paper l. 736);
* `gamma_nonneg_of_inputs`, `charney_davis_conjecture` : Theorem 1.1 from the
  outputs of Lemmas 5.1 and 5.2.
-/

namespace GalSinger

open Polynomial Finset

/-- A finite abstract simplicial complex on a finite vertex type. -/
structure FinComplex (V : Type*) [DecidableEq V] where
  /-- the faces (including the empty face) -/
  faces : Finset (Finset V)
  empty_mem : ∅ ∈ faces
  down_closed : ∀ F ∈ faces, ∀ G ⊆ F, G ∈ faces

namespace FinComplex

variable {V : Type*} [DecidableEq V] [Fintype V] (K : FinComplex V)

/-- Flagness: every clique of the graph spans a face (paper l. 55). -/
def IsFlag : Prop :=
  ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ({u, v} : Finset V) ∈ K.faces) → S ∈ K.faces

/-- Rank `d`: `dim X = d - 1` (paper l. 54). -/
def HasRank (d : ℕ) : Prop := (∀ F ∈ K.faces, F.card ≤ d) ∧ ∃ F ∈ K.faces, F.card = d

/-- The faces of the link `lk_X A`. -/
def linkFaces (A : Finset V) : Finset (Finset V) :=
  K.faces.filter (fun F => Disjoint F A ∧ F ∪ A ∈ K.faces)

/-- Faces of cardinality `m` of a family of finite sets. -/
abbrev cardFaces (Y : Finset (Finset V)) (m : ℕ) : Finset (Finset V) := Y.filter (·.card = m)

/-- The mod-two simplicial boundary from cardinality `m + 1` to cardinality `m`
(cardinality `0` is the empty face, giving *reduced* homology). -/
def bd (Y : Finset (Finset V)) (m : ℕ) :
    (cardFaces Y (m + 1) → ZMod 2) →ₗ[ZMod 2] (cardFaces Y m → ZMod 2) where
  toFun f G := ∑ F : cardFaces Y (m + 1), if (G : Finset V) ⊆ (F : Finset V) then f F else 0
  map_add' f g := by
    funext G
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro F _
    split_ifs <;> simp
  map_smul' c f := by
    funext G
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F _
    split_ifs <;> simp

/-- Dimension of the reduced cycles in cardinality `m` (homological degree `m - 1`). -/
noncomputable def cycDim (Y : Finset (Finset V)) : ℕ → ℕ
  | 0 => Module.finrank (ZMod 2) (cardFaces Y 0 → ZMod 2)
  | m + 1 => Module.finrank (ZMod 2) (LinearMap.ker (bd Y m))

/-- Dimension of the boundaries in cardinality `m`. -/
noncomputable def bndDim (Y : Finset (Finset V)) (m : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (bd Y m))

/-- Reduced `𝔽₂`-Betti number `dim H̃_{m-1}(Y; 𝔽₂)`. -/
noncomputable def rbetti (Y : Finset (Finset V)) (m : ℕ) : ℕ := cycDim Y m - bndDim Y m

/-- `Y` has the reduced `𝔽₂`-homology of `S^{r-1}` (paper ll. 56–58). -/
def IsF2HomologySphere (Y : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ m, rbetti Y m = if m = r then 1 else 0

/-- A flag `𝔽₂`-homology sphere of rank `d`: every link, including that of the
empty face, has the reduced `𝔽₂`-homology of a sphere of the right dimension
(paper ll. 54–58). -/
def IsFlagF2HomologySphere (d : ℕ) : Prop :=
  K.IsFlag ∧ K.HasRank d ∧
    ∀ A ∈ K.faces, IsF2HomologySphere (K.linkFaces A) (d - A.card)

/-- The f-polynomial `F_X(x) = ∑_{A ∈ X} x^{|A|}` (paper l. 61). -/
noncomputable def fPoly : ℚ[X] := ∑ F ∈ K.faces, (X : ℚ[X]) ^ F.card

/-- The h-polynomial `h_X(t) = (1-t)^d F_X(t/(1-t)) = ∑_A t^{|A|} (1-t)^{d-|A|}`
(paper l. 61, valid when every face has at most `d` vertices). -/
noncomputable def hPoly (d : ℕ) : ℚ[X] :=
  ∑ F ∈ K.faces, (X : ℚ[X]) ^ F.card * (1 - X) ^ (d - F.card)

end FinComplex

/-- The γ-coefficients of a polynomial `h` with respect to rank `d`: the unique
`γ₀, …, γ_{⌊d/2⌋}` with `h(t) = ∑ γⱼ tʲ (1+t)^{d-2j}`, defined by the triangular
recursion `γᵢ = hᵢ - ∑_{l<i} γₗ (d-2l choose i-l)`; zero for `2i > d`. -/
noncomputable def gammaOf (h : ℚ[X]) (d : ℕ) (i : ℕ) : ℚ :=
  if 2 * i ≤ d then
    h.coeff i - ∑ l : Fin i, gammaOf h d l * ((d - 2 * (l : ℕ)).choose (i - l) : ℚ)
  else 0
termination_by i
decreasing_by exact l.isLt

theorem gammaOf_eq (h : ℚ[X]) (d i : ℕ) (hi : 2 * i ≤ d) :
    gammaOf h d i = h.coeff i - ∑ l ∈ range i, gammaOf h d l * ((d - 2 * l).choose (i - l) : ℚ) := by
  rw [gammaOf, if_pos hi, ← Fin.sum_univ_eq_sum_range
    (fun l => gammaOf h d l * ((d - 2 * l).choose (i - l) : ℚ))]

theorem gammaOf_of_lt (h : ℚ[X]) (d i : ℕ) (hi : d < 2 * i) : gammaOf h d i = 0 := by
  rw [gammaOf, if_neg (by omega)]

/-- Coefficients of `∑ₗ aₗ tˡ (1+t)^{d-2l}`. -/
theorem coeff_expansion (a : ℕ → ℚ) (d i : ℕ) :
    (∑ l ∈ range (d / 2 + 1), C (a l) * X ^ l * (1 + X) ^ (d - 2 * l)).coeff i =
      ∑ l ∈ range (d / 2 + 1), if l ≤ i then a l * ((d - 2 * l).choose (i - l) : ℚ) else 0 := by
  rw [finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_X_pow]
  split_ifs <;> simp

/-- **Uniqueness of the expansion (1.1)** (paper ll. 64–68): if
`h = ∑_{l ≤ d/2} aₗ tˡ (1+t)^{d-2l}` then `aₗ = γₗ(h)`. -/
theorem gamma_eq_of_expansion (h : ℚ[X]) (d : ℕ) (a : ℕ → ℚ)
    (hexp : h = ∑ l ∈ range (d / 2 + 1), C (a l) * X ^ l * (1 + X) ^ (d - 2 * l)) :
    ∀ i, 2 * i ≤ d → gammaOf h d i = a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [gammaOf_eq h d i hi]
    have hc : h.coeff i = ∑ l ∈ range (d / 2 + 1),
        (if l ≤ i then a l * ((d - 2 * l).choose (i - l) : ℚ) else 0) := by
      rw [hexp, coeff_expansion]
    rw [hc]
    have hsplit : ∑ l ∈ range (d / 2 + 1),
        (if l ≤ i then a l * ((d - 2 * l).choose (i - l) : ℚ) else 0) =
        ∑ l ∈ range (i + 1), a l * ((d - 2 * l).choose (i - l) : ℚ) := by
      rw [← Finset.sum_subset (s₁ := range (i + 1)) (s₂ := range (d / 2 + 1))]
      · apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mem_range] at hl
        rw [if_pos (by omega)]
      · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
      · intro l _ hl
        rw [Finset.mem_range] at hl
        rw [if_neg (by omega)]
    rw [hsplit, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
      mul_one]
    have hrest : ∑ l ∈ range i, gammaOf h d l * ((d - 2 * l).choose (i - l) : ℚ) =
        ∑ l ∈ range i, a l * ((d - 2 * l).choose (i - l) : ℚ) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      rw [ih l hl (by omega)]
    rw [hrest]; ring

namespace FinComplex

variable {V : Type*} [DecidableEq V] [Fintype V] (K : FinComplex V)

/-- The γ-vector of `X` with respect to rank `d` (paper (1.1)). -/
noncomputable def gamma (d : ℕ) (j : ℕ) : ℚ := gammaOf (K.hPoly d) d j

omit [Fintype V] in
/-- `h₀ = 1`: the empty face is the only face of cardinality zero. -/
theorem hPoly_coeff_zero (d : ℕ) : (K.hPoly d).coeff 0 = 1 := by
  rw [hPoly, finset_sum_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp [coeff_zero_eq_eval_zero]
  · intro F _ hF
    have : F.card ≠ 0 := by
      rw [Ne, Finset.card_eq_zero]; exact hF
    rw [coeff_X_pow_mul', if_neg (by omega)]
  · intro h; exact absurd K.empty_mem h

omit [Fintype V] in
/-- `γ₀ = 1` (paper l. 758). -/
theorem gamma_zero (d : ℕ) : K.gamma d 0 = 1 := by
  rw [gamma, gammaOf_eq _ _ _ (by omega), hPoly_coeff_zero]; simp

end FinComplex

/-! ### Lemma 5.2: the dimension count on `(ℙ¹)ʲ` -/

/-- `∏_{a=1}^{j} 2(i - a + 1) = 2ʲ · j! · (i choose j)` (paper l. 736), the
dimension of `H^j` of a product of `j` line bundles of degrees
`2(a - i) - 3` on `(ℙ¹)ʲ`. -/
theorem descFactorial_two (i j : ℕ) :
    ∏ a ∈ range j, (2 * (i - a)) = 2 ^ j * j.factorial * i.choose j := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

/-! ### The outputs of Lemmas 5.1 and 5.2 and the proof of Theorem 1.1 -/

namespace FinComplex

variable {V : Type*} [DecidableEq V] [Fintype V] (K : FinComplex V)

/-- The numerical output of **Lemma 5.1** (pure resolution, paper ll. 628–669)
for a flag `𝔽₂`-homology sphere `X` of rank `d` on `n` vertices.  The minimal
finely graded free resolution of the squarefree module `M` of (5.0) has
`bᵢ` generators in homological degree `i`, all in total degree `s + 2i`
(`s = n - d`), with `bᵢ = 0` for `2i > d`.  Computing the Hilbert numerator
`(1-z)ⁿ Hilb_M(z)` from `dim_D M_α = N 2^{-|V∖supp α|}` and from the
resolution gives the identity below (paper l. 661–668, before the
substitution (1.1)). -/
structure PureResolutionOutput (d : ℕ) where
  /-- `N = dim_D U = 2ⁿ` -/
  N : ℚ
  N_pos : 0 < N
  /-- the Betti numbers of the minimal resolution -/
  b : ℕ → ℚ
  /-- (5.1) in the form `N ∑_F 2^{-|F|} z^{n-|F|} (1-z)^{|F|} = ∑ᵢ (-1)ⁱ bᵢ z^{s+2i}` -/
  numerator :
    C (N / 2 ^ d) * ∑ F ∈ K.faces,
        C ((2 : ℚ) ^ (d - F.card)) * X ^ (Fintype.card V - F.card) * (1 - X) ^ F.card =
      ∑ i ∈ range (d / 2 + 1), C ((-1) ^ i * b i) * X ^ (Fintype.card V - d + 2 * i)

/-- The numerical output of **Lemma 5.2** (positivity on `(ℙ¹)ʲ`, paper
ll. 679–748): for each `j ≥ 1`, the Euler characteristic of the twisted
hypercohomology, `∑_{i ≥ j} (-1)^{i-j} · ∏_{a<j} 2(i-a) · bᵢ`, equals the
dimension of `ℍ⁰`, hence is a natural number. -/
structure PositivityOutput (d : ℕ) (b : ℕ → ℚ) : Prop where
  hyper : ∀ j, 1 ≤ j → ∃ e : ℕ, (e : ℚ) =
    ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + j) * ((∏ a ∈ range j, (2 * (i - a)) : ℕ) : ℚ) * b i

/-- The inequality of Lemma 5.2 from its Euler-characteristic output. -/
theorem PositivityOutput.nonneg {d : ℕ} {b : ℕ → ℚ} (H : PositivityOutput d b) (j : ℕ)
    (hj : 1 ≤ j) :
    0 ≤ ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + j) * (i.choose j : ℚ) * b i := by
  obtain ⟨e, he⟩ := H.hyper j hj
  have hpos : (0 : ℚ) < 2 ^ j * j.factorial := by positivity
  have hmul : (2 ^ j * j.factorial : ℚ) *
      ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + j) * (i.choose j : ℚ) * b i = e := by
    rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [descFactorial_two]
    push_cast; ring
  have : (0 : ℚ) ≤ (2 ^ j * j.factorial : ℚ) *
      ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + j) * (i.choose j : ℚ) * b i := by
    rw [hmul]; exact Nat.cast_nonneg e
  exact (mul_nonneg_iff_of_pos_left hpos).mp this

/-- Evaluation identity behind the substitution `z = (1-t)/(1+t)`. -/
theorem subst_face (t : ℚ) (ht : 1 + t ≠ 0) (d m : ℕ) (hm : m ≤ d) :
    (1 + t) ^ d * ((2 : ℚ) ^ (d - m) * ((1 - t) / (1 + t)) ^ (d - m) *
      (1 - (1 - t) / (1 + t)) ^ m) = 2 ^ d * (t ^ m * (1 - t) ^ (d - m)) := by
  have h1 : 1 - (1 - t) / (1 + t) = 2 * t / (1 + t) := by field_simp; ring
  rw [h1, div_pow, div_pow]
  have hd : d = (d - m) + m := by omega
  conv_lhs => rw [hd, pow_add]
  conv_rhs => rw [hd, pow_add]
  rw [Nat.add_sub_cancel]
  field_simp
  ring

theorem subst_sq (t : ℚ) (ht : 1 + t ≠ 0) (d i : ℕ) (hi : 2 * i ≤ d) :
    (1 + t) ^ d * ((1 - t) / (1 + t)) ^ (2 * i) = (1 - t) ^ (2 * i) * (1 + t) ^ (d - 2 * i) := by
  have hd : d = (d - 2 * i) + 2 * i := by omega
  conv_lhs => rw [hd, pow_add]
  rw [div_pow]
  field_simp

variable {K}

/-- **Generating-function core of Lemma 5.1 and Theorem 1.1.**  From (5.1),
`N · h_X(t) = ∑ᵢ (-1)ⁱ bᵢ (1-t)^{2i} (1+t)^{d-2i}` as polynomials. -/
theorem hPoly_eq_of_numerator {d : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ d)
    (hdn : d ≤ Fintype.card V) (R : K.PureResolutionOutput d) :
    C R.N * K.hPoly d =
      ∑ i ∈ range (d / 2 + 1), C ((-1) ^ i * R.b i) * (1 - X) ^ (2 * i) * (1 + X) ^ (d - 2 * i) := by
  set n := Fintype.card V
  -- cancel the common factor `z^s`
  have hcancel : C (R.N / 2 ^ d) * ∑ F ∈ K.faces,
        C ((2 : ℚ) ^ (d - F.card)) * X ^ (d - F.card) * (1 - X) ^ F.card =
      ∑ i ∈ range (d / 2 + 1), C ((-1) ^ i * R.b i) * X ^ (2 * i) := by
    have h := R.numerator
    have eL : C (R.N / 2 ^ d) * ∑ F ∈ K.faces,
        C ((2 : ℚ) ^ (d - F.card)) * X ^ (n - F.card) * (1 - X) ^ F.card =
        X ^ (n - d) * (C (R.N / 2 ^ d) * ∑ F ∈ K.faces,
          C ((2 : ℚ) ^ (d - F.card)) * X ^ (d - F.card) * (1 - X) ^ F.card) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F hF
      have : n - F.card = (n - d) + (d - F.card) := by have := hrank F hF; omega
      rw [this, pow_add]; ring
    have eR : ∑ i ∈ range (d / 2 + 1), C ((-1) ^ i * R.b i) * X ^ (n - d + 2 * i) =
        X ^ (n - d) * ∑ i ∈ range (d / 2 + 1), C ((-1) ^ i * R.b i) * X ^ (2 * i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]; ring
    rw [eL, eR] at h
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h
  -- evaluate at `z = (1-t)/(1+t)` and clear denominators
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := {t : ℚ | t ≠ -1})
  · intro t ht
    simp only [Set.mem_setOf_eq] at ht ⊢
    have h1t : 1 + t ≠ 0 := by intro h; apply ht; linarith
    have hev := congrArg (Polynomial.eval ((1 - t) / (1 + t))) hcancel
    simp only [eval_mul, eval_C, eval_finset_sum, eval_pow, eval_X, eval_sub, eval_one] at hev
    have hev2 := congrArg (fun q => (1 + t) ^ d * q) hev
    simp only at hev2
    simp only [Finset.mul_sum] at hev2
    simp only [eval_mul, eval_C, eval_finset_sum, eval_pow, eval_X, eval_sub, eval_one,
      eval_add, hPoly]
    rw [Finset.mul_sum]
    have eL : ∀ F ∈ K.faces, (1 + t) ^ d * (R.N / 2 ^ d * ((2 : ℚ) ^ (d - F.card) *
        ((1 - t) / (1 + t)) ^ (d - F.card) * (1 - (1 - t) / (1 + t)) ^ F.card)) =
        R.N * (t ^ F.card * (1 - t) ^ (d - F.card)) := by
      intro F hF
      have := subst_face t h1t d F.card (hrank F hF)
      have h2d : (2 : ℚ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
      calc (1 + t) ^ d * (R.N / 2 ^ d * ((2 : ℚ) ^ (d - F.card) *
            ((1 - t) / (1 + t)) ^ (d - F.card) * (1 - (1 - t) / (1 + t)) ^ F.card))
          = R.N / 2 ^ d * ((1 + t) ^ d * ((2 : ℚ) ^ (d - F.card) *
            ((1 - t) / (1 + t)) ^ (d - F.card) * (1 - (1 - t) / (1 + t)) ^ F.card)) := by ring
        _ = R.N / 2 ^ d * (2 ^ d * (t ^ F.card * (1 - t) ^ (d - F.card))) := by rw [this]
        _ = R.N * (t ^ F.card * (1 - t) ^ (d - F.card)) := by field_simp
    have eR : ∀ i ∈ range (d / 2 + 1), (1 + t) ^ d * ((-1) ^ i * R.b i *
        ((1 - t) / (1 + t)) ^ (2 * i)) =
        (-1) ^ i * R.b i * (1 - t) ^ (2 * i) * (1 + t) ^ (d - 2 * i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have := subst_sq t h1t d i (by omega)
      calc (1 + t) ^ d * ((-1) ^ i * R.b i * ((1 - t) / (1 + t)) ^ (2 * i))
          = (-1) ^ i * R.b i * ((1 + t) ^ d * ((1 - t) / (1 + t)) ^ (2 * i)) := by ring
        _ = _ := by rw [this]; ring
    have hL : ∑ F ∈ K.faces, (1 + t) ^ d * (R.N / 2 ^ d * ((2 : ℚ) ^ (d - F.card) *
        ((1 - t) / (1 + t)) ^ (d - F.card) * (1 - (1 - t) / (1 + t)) ^ F.card)) =
        ∑ F ∈ K.faces, R.N * (t ^ F.card * (1 - t) ^ (d - F.card)) :=
      Finset.sum_congr rfl eL
    have hR : ∑ i ∈ range (d / 2 + 1), (1 + t) ^ d * ((-1) ^ i * R.b i *
        ((1 - t) / (1 + t)) ^ (2 * i)) =
        ∑ i ∈ range (d / 2 + 1), (-1) ^ i * R.b i * (1 - t) ^ (2 * i) * (1 + t) ^ (d - 2 * i) :=
      Finset.sum_congr rfl eR
    rw [hL, hR] at hev2
    exact hev2
  · exact Set.infinite_univ.diff (Set.finite_singleton (-1 : ℚ)) |>.mono
      (fun t ht => by simpa using ht)


/-- Binomial expansion `(1-t)^{2i}(1+t)^{d-2i} = ∑ₗ (i choose l) (-4)ˡ tˡ (1+t)^{d-2l}`,
using `(1-t)² = (1+t)² - 4t` (paper l. 751: "substitute `z² = 1 - u`"). -/
theorem expand_term (d i : ℕ) (hi : 2 * i ≤ d) :
    (1 - X : ℚ[X]) ^ (2 * i) * (1 + X) ^ (d - 2 * i) =
      ∑ l ∈ range (d / 2 + 1), C ((i.choose l : ℚ) * (-4) ^ l) * X ^ l * (1 + X) ^ (d - 2 * l) := by
  have hsq : (1 - X : ℚ[X]) ^ 2 = -4 * X + (1 + X) ^ 2 := by ring
  rw [pow_mul, hsq, add_pow, Finset.sum_mul]
  rw [← Finset.sum_subset (s₁ := range (i + 1)) (s₂ := range (d / 2 + 1))]
  · apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    have hexp : ((1 + X : ℚ[X]) ^ 2) ^ (i - l) * (1 + X) ^ (d - 2 * i) = (1 + X) ^ (d - 2 * l) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hC : C ((i.choose l : ℚ) * (-4) ^ l) = ((i.choose l : ℚ[X])) * (-4) ^ l := by
      have h4 : C (4 : ℚ) = 4 := map_ofNat C 4
      simp [map_mul, map_pow, map_neg, h4]
    rw [hC]
    calc (-4 * X : ℚ[X]) ^ l * ((1 + X) ^ 2) ^ (i - l) * (↑(i.choose l) : ℚ[X]) *
          (1 + X) ^ (d - 2 * i)
        = (↑(i.choose l) : ℚ[X]) * (-4) ^ l * X ^ l *
          (((1 + X) ^ 2) ^ (i - l) * (1 + X) ^ (d - 2 * i)) := by ring
      _ = _ := by rw [hexp]
  · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
  · intro l _ hl
    rw [Finset.mem_range, not_lt] at hl
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The γ-candidates produced by a pure resolution:
`γ'ₗ = N⁻¹ ∑ᵢ (-1)ⁱ bᵢ (i choose l) (-4)ˡ`. -/
noncomputable def PureResolutionOutput.gammaCand {d : ℕ} (R : K.PureResolutionOutput d)
    (l : ℕ) : ℚ :=
  R.N⁻¹ * ∑ i ∈ range (d / 2 + 1), (-1) ^ i * R.b i * ((i.choose l : ℚ) * (-4) ^ l)

/-- **The γ-expansion (1.1) of `h_X`, derived from (5.1).**  In particular the
expansion exists without a separate appeal to Dehn–Sommerville. -/
theorem hPoly_expansion {d : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ d)
    (hdn : d ≤ Fintype.card V) (R : K.PureResolutionOutput d) :
    K.hPoly d = ∑ l ∈ range (d / 2 + 1), C (R.gammaCand l) * X ^ l * (1 + X) ^ (d - 2 * l) := by
  have h1 := hPoly_eq_of_numerator hrank hdn R
  have h2 : ∑ i ∈ range (d / 2 + 1),
      C ((-1) ^ i * R.b i) * (1 - X) ^ (2 * i) * (1 + X) ^ (d - 2 * i) =
      C R.N * ∑ l ∈ range (d / 2 + 1), C (R.gammaCand l) * X ^ l * (1 + X) ^ (d - 2 * l) := by
    have e1 : ∀ i ∈ range (d / 2 + 1),
        C ((-1) ^ i * R.b i) * (1 - X) ^ (2 * i) * (1 + X) ^ (d - 2 * i) =
        ∑ l ∈ range (d / 2 + 1),
          C ((-1) ^ i * R.b i * ((i.choose l : ℚ) * (-4) ^ l)) * X ^ l * (1 + X) ^ (d - 2 * l) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mul_assoc, expand_term d i (by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [map_mul]; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, PureResolutionOutput.gammaCand]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel_left₀ R.N_pos.ne']
  rw [h2] at h1
  exact mul_left_cancel₀ (by simp [R.N_pos.ne']) h1

/-- **Paper l. 753–755**: `γₗ(X) = (4ˡ / N) ∑ᵢ (-1)^{i-l} (i choose l) bᵢ` for
`2l ≤ d`. -/
theorem gamma_formula {d : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ d)
    (hdn : d ≤ Fintype.card V) (R : K.PureResolutionOutput d) (l : ℕ) (hl : 2 * l ≤ d) :
    K.gamma d l = 4 ^ l / R.N *
      ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + l) * (i.choose l : ℚ) * R.b i := by
  rw [FinComplex.gamma, gamma_eq_of_expansion _ d R.gammaCand (hPoly_expansion hrank hdn R) l hl,
    PureResolutionOutput.gammaCand, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (-4 : ℚ) ^ l = (-1) ^ l * 4 ^ l by rw [← mul_pow]; norm_num, pow_add]
  field_simp

/-- The paper's two lemmas of §5, specialised to one complex: the numerical
outputs of Lemma 5.1 (pure resolution) and Lemma 5.2 (positivity). -/
structure GalSingerInputs (K : FinComplex V) (d : ℕ) where
  /-- output of Lemma 5.1 -/
  resolution : K.PureResolutionOutput d
  /-- output of Lemma 5.2 -/
  positivity : PositivityOutput d resolution.b

theorem le_card_of_hasRank {d : ℕ} (h : K.HasRank d) : d ≤ Fintype.card V := by
  obtain ⟨F, _, hF⟩ := h.2
  rw [← hF]; exact Finset.card_le_univ F

/-- **Theorem 1.1 from Lemmas 5.1 and 5.2** (paper ll. 750–762): every γ-coefficient
is nonnegative. -/
theorem gamma_nonneg_of_inputs {d : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ d)
    (hdn : d ≤ Fintype.card V) (I : K.GalSingerInputs d) (j : ℕ) : 0 ≤ K.gamma d j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [gamma_zero]; norm_num
  by_cases hjd : 2 * j ≤ d
  · rw [gamma_formula hrank hdn I.resolution j hjd]
    apply mul_nonneg
    · exact div_nonneg (by positivity) I.resolution.N_pos.le
    · simpa [mul_comm, mul_assoc, mul_left_comm] using I.positivity.nonneg j hj
  · rw [FinComplex.gamma, gammaOf_of_lt _ _ _ (by omega)]

/-- **Theorem 1.1 (Gal's conjecture for flag `𝔽₂`-homology spheres)**, conditional
on the paper's Lemmas 5.1 and 5.2 for `K` (passed explicitly as `paper`; see
`AUDIT.md` §5 for which steps behind them are machine-checked). -/
theorem gal_conjecture_flag_spheres {d : ℕ} (hK : K.IsFlagF2HomologySphere d)
    (paper : K.IsFlagF2HomologySphere d → K.GalSingerInputs d) (j : ℕ) :
    0 ≤ K.gamma d j :=
  gamma_nonneg_of_inputs hK.2.1.1 (le_card_of_hasRank hK.2.1) (paper hK) j

omit [Fintype V] in
/-- `h_X(-1) = 2^d F_X(-1/2)` (paper l. 606). -/
theorem hPoly_eval_neg_one {d : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ d) :
    (K.hPoly d).eval (-1) = 2 ^ d * K.fPoly.eval (-1 / 2) := by
  rw [hPoly, fPoly, eval_finset_sum, eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  have hd : d = (d - F.card) + F.card := by have := hrank F hF; omega
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  conv_rhs => rw [hd, pow_add]
  rw [div_pow]
  field_simp
  norm_num

/-- For `d = 2m`, `(-1)ᵐ h_X(-1) = γₘ` (paper ll. 77–78). -/
theorem charneyDavis_eq_gamma {m : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ 2 * m)
    (hdn : 2 * m ≤ Fintype.card V) (R : K.PureResolutionOutput (2 * m)) :
    (-1) ^ m * (K.hPoly (2 * m)).eval (-1) = K.gamma (2 * m) m := by
  rw [FinComplex.gamma,
    gamma_eq_of_expansion _ _ R.gammaCand (hPoly_expansion hrank hdn R) m le_rfl,
    hPoly_expansion hrank hdn R, eval_finset_sum]
  rw [show 2 * m / 2 + 1 = m + 1 by omega, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.sub_self, pow_zero, mul_one]
    rw [zero_add, mul_comm, mul_assoc, ← mul_pow]; norm_num
  · intro l hl
    rw [Finset.mem_range] at hl
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
    rw [show (1 : ℚ) + -1 = 0 by norm_num, zero_pow (by omega), mul_zero]

/-- **Charney–Davis inequality** for flag `𝔽₂`-homology spheres of rank `2m`
(paper ll. 77–78), conditional on Lemmas 5.1 and 5.2 for `K`. -/
theorem charney_davis_conjecture {m : ℕ} (hK : K.IsFlagF2HomologySphere (2 * m))
    (paper : K.IsFlagF2HomologySphere (2 * m) → K.GalSingerInputs (2 * m)) :
    0 ≤ (-1) ^ m * (K.hPoly (2 * m)).eval (-1) := by
  rw [charneyDavis_eq_gamma hK.2.1.1 (le_card_of_hasRank hK.2.1) (paper hK).resolution]
  exact gal_conjecture_flag_spheres hK paper m

/-- **Remark 4.3** (paper ll. 603–607): `γₘ = (-1)ᵐ 2^d F_X(-1/2)` for `d = 2m`. -/
theorem remark_4_3 {m : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ 2 * m)
    (hdn : 2 * m ≤ Fintype.card V) (R : K.PureResolutionOutput (2 * m)) :
    K.gamma (2 * m) m = (-1) ^ m * 2 ^ (2 * m) * K.fPoly.eval (-1 / 2) := by
  rw [← charneyDavis_eq_gamma hrank hdn R, hPoly_eval_neg_one hrank, mul_assoc]

end FinComplex

end GalSinger
