import GalSinger.PureGamma

/-!
# The link comparison `Γ_X ≥ Γ_L` (`gamma-positivity.tex`, Theorem 1.2)

Theorem `thm:link` of `gamma-positivity.tex` (ll. 103–108): for a flag
`k`-homology sphere `X` and the link `L` of a vertex, `Γ_X(u) ≥ Γ_L(u)`
coefficientwise.  The proof (ll. 2089–2115) has two parts.

* **Homological input** (paper steps, **not machine-checked**).  The
  following are packaged as the hypothesis structure `LinkInputs`:
  - pure resolutions for `X` (ranks `aᵢ + bᵢ`, normalisation `N₀`) and for `L`
    (ranks `bᵢ`, normalisation `N₀/2`), with their Hilbert-numerator identities
    (Lemma `lem:pure`);
  - the Betti relation (`eq:betti`, l. 1847) `o₀ = 0`,
    `aᵢ = eᵢ + oᵢ`, `eᵢ = bᵢ + oᵢ₊₁`, i.e. `aᵢ - bᵢ = oᵢ + oᵢ₊₁`;
  - the positivity `∑ᵢ (-1)^{i-h} C(i,h) oᵢ₊₁ ≥ 0` for all `h ≥ 0`, which is
    Lemma `lem:positive` (l. 769) applied to the pure resolution of
    Proposition `prop:pure` (l. 2011).
* **The algebra** (machine-checked here):
  `N₀ (γ_h(X) - γ_h(L)) / 4^h = ∑ᵢ (-1)^{i+h-1} C(i, h-1) oᵢ₊₁` for `h ≥ 1`,
  and both constant coefficients equal `1`.  Hence `γ_h(L) ≤ γ_h(X)` for all `h`.
-/

namespace GalSinger

open Polynomial Finset

namespace FinComplex

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **PAPER STEP (not machine-checked)**: the homological outputs used in the
proof of the link theorem (`gamma-positivity.tex` ll. 2089–2115).  `X` and `L`
are complexes on the same vertex set, `L` of rank `d - 1`. -/
structure LinkInputs (X L : FinComplex V) (d : ℕ) where
  /-- pure resolution for `X`: ranks `aᵢ + bᵢ` (l. 2099) -/
  RX : X.PureResolutionOutput d
  /-- pure resolution for `L` with coefficients `I_{A+v}`: ranks `bᵢ` (ll. 2091–2098) -/
  RL : L.PureResolutionOutput (d - 1)
  /-- the normalisations: `N₀` for `X` and `N₀/2` for `L` (l. 2094) -/
  hN : RL.N = RX.N / 2
  /-- the link resolution has length at most `(d-1)/2` -/
  RL_vanish : ∀ i, (d - 1) / 2 < i → RL.b i = 0
  /-- the dimensions `oᵢ` of Lemma `lem:betti` -/
  o : ℕ → ℚ
  /-- (`eq:betti`): `o₀ = 0` and `aᵢ - bᵢ = oᵢ + oᵢ₊₁`, where `aᵢ = RX.b i - RL.b i` -/
  o_zero : o 0 = 0
  betti : ∀ i, RX.b i - 2 * RL.b i = o i + o (i + 1)
  /-- `oᵢ = 0` beyond the length of the resolutions -/
  o_vanish : ∀ i, d / 2 < i → o i = 0
  /-- Lemma `lem:positive` for the pure resolution of Prop. `prop:pure` (ranks `oᵢ₊₁`) -/
  positive : ∀ h, 0 ≤ ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + h) * (i.choose h : ℚ) * o (i + 1)

variable {X L : FinComplex V} {d : ℕ}

/-- `γ` via the Betti numbers, for every index (also beyond `d/2`). -/
theorem gamma_formula' (K : FinComplex V) {d : ℕ} (hrank : ∀ F ∈ K.faces, F.card ≤ d)
    (hdn : d ≤ Fintype.card V) (R : K.PureResolutionOutput d) (l : ℕ) :
    K.gamma d l = 4 ^ l / R.N *
      ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + l) * (i.choose l : ℚ) * R.b i := by
  by_cases hl : 2 * l ≤ d
  · exact gamma_formula hrank hdn R l hl
  · rw [FinComplex.gamma, gammaOf_of_lt _ _ _ (by omega)]
    rw [Finset.sum_eq_zero, mul_zero]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

/-- The difference of γ-vectors in terms of the Betti differences. -/
theorem gamma_sub_eq (hXr : ∀ F ∈ X.faces, F.card ≤ d) (hLr : ∀ F ∈ L.faces, F.card ≤ d - 1)
    (hdn : d ≤ Fintype.card V) (I : LinkInputs X L d) (h : ℕ) :
    I.RX.N * (X.gamma d h - L.gamma (d - 1) h) / 4 ^ h =
      ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + h) * (i.choose h : ℚ) * (I.o i + I.o (i + 1)) := by
  have hNX := I.RX.N_pos
  rw [gamma_formula' X hXr hdn I.RX h, gamma_formula' L hLr (by omega) I.RL h, I.hN]
  -- extend the link sum to `range (d/2 + 1)`
  have hext : ∑ i ∈ range ((d - 1) / 2 + 1), (-1) ^ (i + h) * (i.choose h : ℚ) * I.RL.b i =
      ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + h) * (i.choose h : ℚ) * I.RL.b i := by
    apply Finset.sum_subset
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i _ hi
      rw [Finset.mem_range] at hi
      rw [I.RL_vanish i (by omega), mul_zero]
  rw [hext]
  simp only [← I.betti, mul_sub, Finset.sum_sub_distrib]
  field_simp
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **The link-difference formula** (ll. 2100–2110): for `h ≥ 1`,
`N₀ (γ_h(X) - γ_h(L)) / 4^h = ∑ᵢ (-1)^{i+h-1} C(i, h-1) oᵢ₊₁`. -/
theorem gamma_sub_eq_o (hXr : ∀ F ∈ X.faces, F.card ≤ d) (hLr : ∀ F ∈ L.faces, F.card ≤ d - 1)
    (hdn : d ≤ Fintype.card V) (I : LinkInputs X L d) (h : ℕ) :
    I.RX.N * (X.gamma d (h + 1) - L.gamma (d - 1) (h + 1)) / 4 ^ (h + 1) =
      ∑ i ∈ range (d / 2 + 1), (-1) ^ (i + h) * (i.choose h : ℚ) * I.o (i + 1) := by
  rw [gamma_sub_eq hXr hLr hdn I (h + 1)]
  set M := d / 2
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun i => (-1) ^ (i + (h + 1)) * (i.choose (h + 1) : ℚ) * I.o i),
    I.o_zero, mul_zero, add_zero]
  rw [Finset.sum_range_succ (fun i => (-1) ^ (i + (h + 1)) * (i.choose (h + 1) : ℚ) * I.o (i + 1)),
    I.o_vanish (M + 1) (by omega), mul_zero, add_zero]
  rw [Finset.sum_range_succ (fun i => (-1) ^ (i + h) * (i.choose h : ℚ) * I.o (i + 1)),
    I.o_vanish (M + 1) (by omega), mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.choose_succ_succ', Nat.cast_add]
  ring

/-- **Theorem `thm:link`** (`gamma-positivity.tex` ll. 103–108), from its
homological inputs: `γ_h(L) ≤ γ_h(X)` for every `h`, i.e. `Γ_X ≥ Γ_L`
coefficientwise. -/
theorem link_gamma_le (hXr : ∀ F ∈ X.faces, F.card ≤ d)
    (hLr : ∀ F ∈ L.faces, F.card ≤ d - 1) (hdn : d ≤ Fintype.card V) (I : LinkInputs X L d)
    (h : ℕ) : L.gamma (d - 1) h ≤ X.gamma d h := by
  cases h with
  | zero => rw [gamma_zero, gamma_zero]
  | succ h =>
    have hN := I.RX.N_pos
    have key := gamma_sub_eq_o hXr hLr hdn I h
    have hpos := I.positive h
    rw [← key] at hpos
    have : 0 ≤ X.gamma d (h + 1) - L.gamma (d - 1) (h + 1) := by
      have h4 : (0 : ℚ) < 4 ^ (h + 1) := by positivity
      rw [mul_div_assoc] at hpos
      have := (mul_nonneg_iff_of_pos_left hN).mp hpos
      exact (div_nonneg_iff.mp this).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.mpr h4))
    linarith

/-! ### Corollary `cor:equator`, second claim: theta polynomials of balls

`gamma-positivity.tex` ll. 110–124. Coning off the boundary `B = ∂C` of a flag
homology ball `C` of rank `d` by a new vertex `w` gives `X' = C ∪ (w * B)`, whose
link at `w` is `B`. Then `h_{X'} = h_C + t h_B`, so the theta polynomial
`h_C - h_B = h_{X'} - (1+t) h_B` has `γ`-coefficients `γ(X') - γ(B) ≥ 0`.

Machine-checked here: the cone construction, the identity `h_{X'} = h_C + t h_B`
and the transfer of γ-coefficients. That `X'` is again a flag `k`-homology
sphere with link `B` at `w` (l. 119) is a **paper step**; it enters through the
`LinkInputs` for `X'` and `B`. -/

/-- Coning off a subcomplex `B ⊆ C` by a vertex `w`: faces `C ∪ {w ∪ G : G ∈ B}`. -/
def coneOff (C B : FinComplex V) (w : V) (hBC : B.faces ⊆ C.faces) : FinComplex V where
  faces := C.faces ∪ B.faces.image (insert w)
  empty_mem := Finset.mem_union_left _ C.empty_mem
  down_closed := by
    intro F hF G hG
    rcases Finset.mem_union.mp hF with hF | hF
    · exact Finset.mem_union_left _ (C.down_closed F hF G hG)
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hF
      by_cases hw : w ∈ G
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨G.erase w, ?_, Finset.insert_erase hw⟩)
        refine B.down_closed H hH _ fun x hx => ?_
        have := hG (Finset.mem_of_mem_erase hx)
        rcases Finset.mem_insert.mp this with rfl | h
        · exact absurd rfl (Finset.ne_of_mem_erase hx)
        · exact h
      · refine Finset.mem_union_left _ (C.down_closed H (hBC hH) G fun x hx => ?_)
        rcases Finset.mem_insert.mp (hG hx) with rfl | h
        · exact absurd hx hw
        · exact h

omit [Fintype V] in
/-- `h_{X'} = h_C + t · h_B` for the cone-off (ranks `d` and `d - 1`). -/
theorem hPoly_coneOff (C B : FinComplex V) (w : V) (hBC : B.faces ⊆ C.faces)
    (hw : ∀ F ∈ C.faces, w ∉ F) (d : ℕ) :
    (coneOff C B w hBC).hPoly d = C.hPoly d + Polynomial.X * B.hPoly (d - 1) := by
  have hdisj : Disjoint C.faces (B.faces.image (insert w)) := by
    rw [Finset.disjoint_left]
    intro F hF hF'
    obtain ⟨G, -, rfl⟩ := Finset.mem_image.mp hF'
    exact hw _ hF (Finset.mem_insert_self w G)
  have hinj : Set.InjOn (insert w) (B.faces : Set (Finset V)) := by
    intro G hG G' hG' h
    have h1 := congrArg (fun F => Finset.erase F w) h
    simp only at h1
    rwa [Finset.erase_insert (hw G (hBC hG)), Finset.erase_insert (hw G' (hBC hG'))] at h1
  unfold hPoly coneOff
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro G hG
  rw [Finset.card_insert_of_notMem (hw G (hBC hG)), pow_succ,
    show d - (G.card + 1) = d - 1 - G.card by omega]
  ring

/-- `(1+t) h_B = ∑ₗ γₗ(B) tˡ (1+t)^{d-2l}` for `B` of rank `d - 1` with a pure
resolution output. -/
theorem oneAddX_mul_hPoly (B : FinComplex V) {d : ℕ} (hd : 1 ≤ d)
    (hBr : ∀ F ∈ B.faces, F.card ≤ d - 1) (hdn : d ≤ Fintype.card V)
    (R : B.PureResolutionOutput (d - 1)) :
    (1 + Polynomial.X) * B.hPoly (d - 1) = ∑ l ∈ range (d / 2 + 1),
      Polynomial.C (B.gamma (d - 1) l) * Polynomial.X ^ l * (1 + Polynomial.X) ^ (d - 2 * l) := by
  have hB := hPoly_expansion hBr (by omega) R
  have gB : ∀ l, 2 * l ≤ d - 1 → B.gamma (d - 1) l = R.gammaCand l := fun l hl =>
    gamma_eq_of_expansion _ (d - 1) _ hB l hl
  rw [hB, Finset.mul_sum]
  rw [← Finset.sum_subset (s₁ := range ((d - 1) / 2 + 1)) (s₂ := range (d / 2 + 1))
    (f := fun l => Polynomial.C (B.gamma (d - 1) l) * Polynomial.X ^ l *
      (1 + Polynomial.X) ^ (d - 2 * l))]
  · apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    rw [gB l (by omega), show d - 2 * l = (d - 1 - 2 * l) + 1 by omega, pow_succ]
    ring
  · intro l hl
    rw [Finset.mem_range] at hl ⊢
    omega
  · intro l _ hl
    rw [Finset.mem_range] at hl
    rw [FinComplex.gamma, gammaOf_of_lt _ _ _ (by omega), map_zero, zero_mul, zero_mul]

/-- The theta polynomial `h_C - h_B` expands with coefficients `γ(X') - γ(B)`. -/
theorem theta_eq (C B : FinComplex V) (w : V) (hBC : B.faces ⊆ C.faces)
    (hw : ∀ F ∈ C.faces, w ∉ F) {d : ℕ}
    (hXr : ∀ F ∈ (coneOff C B w hBC).faces, F.card ≤ d)
    (hBr : ∀ F ∈ B.faces, F.card ≤ d - 1) (hdn : d ≤ Fintype.card V)
    (I : LinkInputs (coneOff C B w hBC) B d) :
    C.hPoly d - B.hPoly (d - 1) = ∑ l ∈ range (d / 2 + 1),
      Polynomial.C ((coneOff C B w hBC).gamma d l - B.gamma (d - 1) l) * Polynomial.X ^ l *
        (1 + Polynomial.X) ^ (d - 2 * l) := by
  set Y := coneOff C B w hBC
  have hd : 1 ≤ d := by
    have hmem : ({w} : Finset V) ∈ Y.faces :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨∅, B.empty_mem, by simp⟩)
    simpa using hXr _ hmem
  have hY := hPoly_expansion hXr hdn I.RX
  have gY : ∀ l, 2 * l ≤ d → Y.gamma d l = I.RX.gammaCand l := fun l hl =>
    gamma_eq_of_expansion _ d _ hY l hl
  have htheta : C.hPoly d - B.hPoly (d - 1) =
      Y.hPoly d - (1 + Polynomial.X) * B.hPoly (d - 1) := by
    rw [hPoly_coneOff C B w hBC hw d]; ring
  rw [htheta, oneAddX_mul_hPoly B hd hBr hdn I.RL, hY, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hl
  rw [gY l (by omega), map_sub]
  ring

/-- **Theta polynomials are γ-nonnegative** (Cor. `cor:equator`, second claim,
ll. 113–116, 118–121): given the link-theorem inputs for the cone-off `X'` and its
link `B` at the cone vertex, `h_C - h_B = ∑ₗ aₗ tˡ (1+t)^{d-2l}` with every `aₗ ≥ 0`. -/
theorem theta_nonneg (C B : FinComplex V) (w : V) (hBC : B.faces ⊆ C.faces)
    (hw : ∀ F ∈ C.faces, w ∉ F) {d : ℕ}
    (hXr : ∀ F ∈ (coneOff C B w hBC).faces, F.card ≤ d)
    (hBr : ∀ F ∈ B.faces, F.card ≤ d - 1) (hdn : d ≤ Fintype.card V)
    (I : LinkInputs (coneOff C B w hBC) B d) :
    ∃ a : ℕ → ℚ, (∀ l, 0 ≤ a l) ∧
      C.hPoly d - B.hPoly (d - 1) = ∑ l ∈ range (d / 2 + 1),
        Polynomial.C (a l) * Polynomial.X ^ l * (1 + Polynomial.X) ^ (d - 2 * l) :=
  ⟨_, fun l => sub_nonneg.mpr (link_gamma_le hXr hBr hdn I l),
    theta_eq C B w hBC hw hXr hBr hdn I⟩

/-! ### Corollary `cor:equator`, first claim: equators

ll. 110–112, 121–123. An induced codimension-one homology sphere `E` splits `X`
into two homology balls `C₁, C₂` with `C₁ ∩ C₂ = E`; coning off each gives
`X₁, X₂`, and `Γ_X = Γ_{X₁} + Γ_{X₂} - Γ_E`. That the splitting exists and the
cone-offs are flag homology spheres with link `E` is a **paper step** (entering
through the hypotheses); the identity and the inequality are machine-checked. -/

/-- The union of two complexes. -/
def union (C₁ C₂ : FinComplex V) : FinComplex V where
  faces := C₁.faces ∪ C₂.faces
  empty_mem := Finset.mem_union_left _ C₁.empty_mem
  down_closed := by
    intro F hF G hG
    rcases Finset.mem_union.mp hF with h | h
    · exact Finset.mem_union_left _ (C₁.down_closed F h G hG)
    · exact Finset.mem_union_right _ (C₂.down_closed F h G hG)

omit [Fintype V] in
/-- Inclusion–exclusion for `h`: `h_{C₁ ∪ C₂} = h_{C₁} + h_{C₂} - (1-t) h_E` when
`E = C₁ ∩ C₂` has rank at most `d - 1`. -/
theorem hPoly_union (C₁ C₂ E : FinComplex V) (hE : E.faces = C₁.faces ∩ C₂.faces) {d : ℕ}
    (hd : 1 ≤ d) (hEr : ∀ F ∈ E.faces, F.card ≤ d - 1) :
    (union C₁ C₂).hPoly d = C₁.hPoly d + C₂.hPoly d - (1 - Polynomial.X) * E.hPoly (d - 1) := by
  have h1 := Finset.sum_union_inter (s₁ := C₁.faces) (s₂ := C₂.faces)
    (f := fun F => (Polynomial.X : ℚ[X]) ^ F.card * (1 - Polynomial.X) ^ (d - F.card))
  have h2 : (1 - Polynomial.X) * E.hPoly (d - 1) =
      ∑ F ∈ C₁.faces ∩ C₂.faces, (Polynomial.X : ℚ[X]) ^ F.card * (1 - Polynomial.X) ^ (d - F.card) := by
    rw [FinComplex.hPoly, ← hE, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    rw [show d - F.card = (d - 1 - F.card) + 1 by have := hEr F hF; omega, pow_succ]
    ring
  unfold hPoly union at *
  rw [h2, ← h1]
  ring

/-- **Equator inequality** (Cor. `cor:equator`, first claim): if `X = C₁ ∪ C₂` with
`C₁ ∩ C₂ = E` and both cone-offs satisfy the link-theorem inputs with link `E`,
then `γₗ(E) ≤ γₗ(X)` for all `l`, i.e. `Γ_X ≥ Γ_E`; indeed
`γ(X) = γ(X₁) + γ(X₂) - γ(E)`. -/
theorem equator_gamma_le (C₁ C₂ E : FinComplex V) (hE : E.faces = C₁.faces ∩ C₂.faces)
    (w₁ w₂ : V) (hE₁ : E.faces ⊆ C₁.faces) (hE₂ : E.faces ⊆ C₂.faces)
    (hw₁ : ∀ F ∈ C₁.faces, w₁ ∉ F) (hw₂ : ∀ F ∈ C₂.faces, w₂ ∉ F) {d : ℕ}
    (hX₁r : ∀ F ∈ (coneOff C₁ E w₁ hE₁).faces, F.card ≤ d)
    (hX₂r : ∀ F ∈ (coneOff C₂ E w₂ hE₂).faces, F.card ≤ d)
    (hEr : ∀ F ∈ E.faces, F.card ≤ d - 1) (hdn : d ≤ Fintype.card V)
    (I₁ : LinkInputs (coneOff C₁ E w₁ hE₁) E d) (I₂ : LinkInputs (coneOff C₂ E w₂ hE₂) E d)
    (l : ℕ) : E.gamma (d - 1) l ≤ (union C₁ C₂).gamma d l := by
  have hd : 1 ≤ d := by
    have hmem : ({w₁} : Finset V) ∈ (coneOff C₁ E w₁ hE₁).faces :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨∅, E.empty_mem, by simp⟩)
    simpa using hX₁r _ hmem
  set g₁ := (coneOff C₁ E w₁ hE₁).gamma d
  set g₂ := (coneOff C₂ E w₂ hE₂).gamma d
  set gE := E.gamma (d - 1)
  have hexp : (union C₁ C₂).hPoly d = ∑ l ∈ range (d / 2 + 1),
      Polynomial.C (g₁ l + g₂ l - gE l) * Polynomial.X ^ l * (1 + Polynomial.X) ^ (d - 2 * l) := by
    have e : (union C₁ C₂).hPoly d = (C₁.hPoly d - E.hPoly (d - 1)) +
        (C₂.hPoly d - E.hPoly (d - 1)) - (1 + Polynomial.X) * E.hPoly (d - 1) +
        2 * ((1 + Polynomial.X) * E.hPoly (d - 1)) := by
      rw [hPoly_union C₁ C₂ E hE hd hEr]; ring
    rw [e, theta_eq C₁ E w₁ hE₁ hw₁ hX₁r hEr hdn I₁, theta_eq C₂ E w₂ hE₂ hw₂ hX₂r hEr hdn I₂,
      oneAddX_mul_hPoly E hd hEr hdn I₁.RL, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [map_sub, map_add]
    ring
  by_cases hl : 2 * l ≤ d
  · rw [FinComplex.gamma, gamma_eq_of_expansion _ d _ hexp l hl]
    have h1 := link_gamma_le hX₁r hEr hdn I₁ l
    have h2 := link_gamma_le hX₂r hEr hdn I₂ l
    linarith
  · rw [show gE l = 0 from by
      simp only [gE, FinComplex.gamma]; exact gammaOf_of_lt _ _ _ (by omega),
      FinComplex.gamma, gammaOf_of_lt _ _ _ (by omega)]

end FinComplex

end GalSinger
