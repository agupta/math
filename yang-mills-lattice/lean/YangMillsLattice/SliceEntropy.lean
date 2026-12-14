import Mathlib

/-!
# Finite-alphabet entropy cores of `PlaneEntropy.tex`

`PlaneEntropy.tex` works with entropy *rates* of infinite-volume random fields. Those
rates are limits of finite-volume Shannon quantities. This file machine-checks the
finite-volume information-theoretic facts the paper relies on, together with the two
real-sequence lemmas that turn rate identities into its conclusions.

* `kl_nonneg`, `kl_eq_zero_iff`: Gibbs' inequality and its equality case for finitely
  supported laws.
* `kl_le_chiSq`: the χ² upper bound `D(p‖q) ≤ Σ (p − q)² / q`
  (`PlaneEntropy.tex` l.1303–1307).
* `condMI_nonneg`, `condMI_eq_zero_iff`: conditional mutual information is non-negative,
  and it vanishes exactly under conditional independence `P(x,y,z) P(z) = P(x,z) P(y,z)`.
  This is the finite form of the Markov property at a slice (Thm 1.1).
* `condEnt_nonneg`, `condEnt_eq_zero_iff`: zero conditional entropy is equivalent to
  almost-sure functional dependence. This is the finite core of the zero-entropy
  measurability statement (1.4).
* `antitone_cesaro_const`: Lemma 2.1 (`lem:loss`, l.482–512). A non-increasing sequence
  whose Cesàro means converge to `L`, and whose first term is `≤ L`, is constantly `L`.
* `telescoping_rate_bound`: the telescoping step of Lemma 5.1 (`lem:costplanes`,
  l.1043–1050). If `e` is non-increasing, non-negative, `e 1 ≤ C`, and
  `r ↦ e (r − m) − e r` is non-increasing, then `e (ℓ − m) − e ℓ ≤ 2 C m / ℓ` for
  `ℓ ≥ 2m`.
-/

open Real Finset Filter Topology

namespace YangMillsLattice.SliceEntropy

/-! ## Relative entropy on a finite alphabet -/

section KL

variable {ι : Type*} [Fintype ι]

/-- Relative entropy `D(p‖q) = Σ p log (p / q)` on a finite alphabet (natural log). -/
noncomputable def kl (p q : ι → ℝ) : ℝ := ∑ i, p i * log (p i / q i)

/-- The basic termwise bound `p log (p/q) ≥ p − q`. -/
theorem kl_term_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p - q ≤ p * log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · subst h; simpa using hq
  · have hq' : 0 < q := lt_of_le_of_ne hq fun h' => (h.ne' (hac h'.symm))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq' h)
    rw [Real.log_div hq'.ne' h.ne'] at hlog
    rw [Real.log_div h.ne' hq'.ne']
    have h1 : p * (log q - log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left hlog h.le
    have h2 : p * (q / p - 1) = q - p := by field_simp
    have h3 : p * (log p - log q) = -(p * (log q - log p)) := by ring
    linarith

/-- **Gibbs' inequality.** -/
theorem kl_nonneg {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) (hsum : ∑ i, p i = ∑ i, q i) : 0 ≤ kl p q := by
  have h : ∑ i, (p i - q i) ≤ kl p q :=
    Finset.sum_le_sum fun i _ => kl_term_ge (hp i) (hq i) (hac i)
  rw [Finset.sum_sub_distrib, hsum, sub_self] at h
  exact h

/-- **Equality case of Gibbs' inequality**: `D(p‖q) = 0 ↔ p = q`. -/
theorem kl_eq_zero_iff {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) (hsum : ∑ i, p i = ∑ i, q i) :
    kl p q = 0 ↔ p = q := by
  constructor
  · intro h0
    -- termwise slack `t i = p log(p/q) − (p − q) ≥ 0` sums to `kl p q − 0 = 0`
    have hsum' : ∑ i, (p i * log (p i / q i) - (p i - q i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, sub_self, sub_zero]
      exact h0
    have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ p i * log (p i / q i) - (p i - q i) :=
      fun i _ => sub_nonneg.mpr (kl_term_ge (hp i) (hq i) (hac i))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum'
    funext i
    have hi := hz i (mem_univ i)
    rcases (hp i).eq_or_lt with h | h
    · rw [← h] at hi ⊢; simp at hi; linarith
    · have hq' : 0 < q i := lt_of_le_of_ne (hq i) fun h' => (h.ne' (hac i h'.symm))
      by_contra hne
      have hx : q i / p i ≠ 1 := by
        intro h1; rw [div_eq_one_iff_eq h.ne'] at h1; exact hne h1.symm
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hq' h) hx
      rw [Real.log_div hq'.ne' h.ne'] at hlog
      rw [Real.log_div h.ne' hq'.ne'] at hi
      have h1 : p i * (log (q i) - log (p i)) < p i * (q i / p i - 1) :=
        mul_lt_mul_of_pos_left hlog h
      have h2 : p i * (q i / p i - 1) = q i - p i := by field_simp
      have h3 : p i * (log (p i) - log (q i)) = -(p i * (log (q i) - log (p i))) := by ring
      linarith
  · rintro rfl
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (hp i).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_self h.ne', Real.log_one, mul_zero]

/-- Termwise χ² bound: `p log (p/q) ≤ (p − q)²/q + (p − q)`. -/
theorem kl_term_le_chiSq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p * log (p / q) ≤ (p - q) ^ 2 / q + (p - q) := by
  rcases hp.eq_or_lt with h | h
  · subst h
    rcases hq.eq_or_lt with h' | h'
    · subst h'; simp
    · rw [show (0 - q) ^ 2 / q = q by field_simp; ring]; simp
  · have hq' : 0 < q := lt_of_le_of_ne hq fun h' => (h.ne' (hac h'.symm))
    have hlog := Real.log_le_sub_one_of_pos (div_pos h hq')
    have h1 : p * log (p / q) ≤ p * (p / q - 1) := mul_le_mul_of_nonneg_left hlog h.le
    have h2 : p * (p / q - 1) = (p - q) ^ 2 / q + (p - q) := by
      field_simp; ring
    linarith

/-- **χ² upper bound for relative entropy** (`PlaneEntropy.tex` l.1303–1307). -/
theorem kl_le_chiSq {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) (hsum : ∑ i, p i = ∑ i, q i) :
    kl p q ≤ ∑ i, (p i - q i) ^ 2 / q i := by
  have h : kl p q ≤ ∑ i, ((p i - q i) ^ 2 / q i + (p i - q i)) :=
    Finset.sum_le_sum fun i _ => kl_term_le_chiSq (hp i) (hq i) (hac i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, sub_self, add_zero] at h
  exact h

end KL

/-! ## Conditional mutual information and conditional independence -/

section CondMI

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Marginal of `Z`. -/
def margZ (P : α → β → γ → ℝ) (z : γ) : ℝ := ∑ x, ∑ y, P x y z
/-- Marginal of `(X, Z)`. -/
def margXZ (P : α → β → γ → ℝ) (x : α) (z : γ) : ℝ := ∑ y, P x y z
/-- Marginal of `(Y, Z)`. -/
def margYZ (P : α → β → γ → ℝ) (y : β) (z : γ) : ℝ := ∑ x, P x y z

/-- Conditional mutual information
`I(X;Y|Z) = Σ P(x,y,z) log (P(x,y,z) P(z) / (P(x,z) P(y,z)))`. -/
noncomputable def condMI (P : α → β → γ → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, P x y z * log (P x y z * margZ P z / (margXZ P x z * margYZ P y z))

/-- The conditionally independent law `Q(x,y,z) = P(x,z) P(y,z) / P(z)` with the same
`(X,Z)` and `(Y,Z)` marginals. -/
noncomputable def ciLaw (P : α → β → γ → ℝ) (i : α × β × γ) : ℝ :=
  margXZ P i.1 i.2.2 * margYZ P i.2.1 i.2.2 / margZ P i.2.2

/-- `P` as a function on the product alphabet. -/
def joint (P : α → β → γ → ℝ) (i : α × β × γ) : ℝ := P i.1 i.2.1 i.2.2

variable {P : α → β → γ → ℝ}

omit [Fintype α] [Fintype γ] in
theorem le_margXZ (hP : ∀ x y z, 0 ≤ P x y z) (x : α) (y : β) (z : γ) :
    P x y z ≤ margXZ P x z :=
  Finset.single_le_sum (f := fun y => P x y z) (fun y _ => hP x y z) (mem_univ y)

omit [Fintype β] [Fintype γ] in
theorem le_margYZ (hP : ∀ x y z, 0 ≤ P x y z) (x : α) (y : β) (z : γ) :
    P x y z ≤ margYZ P y z :=
  Finset.single_le_sum (f := fun x => P x y z) (fun x _ => hP x y z) (mem_univ x)

omit [Fintype γ] in
theorem margXZ_le_margZ (hP : ∀ x y z, 0 ≤ P x y z) (x : α) (z : γ) :
    margXZ P x z ≤ margZ P z :=
  Finset.single_le_sum (f := fun x => margXZ P x z)
    (fun x _ => Finset.sum_nonneg fun y _ => hP x y z) (mem_univ x)

omit [Fintype α] [Fintype γ] in
theorem margXZ_nonneg (hP : ∀ x y z, 0 ≤ P x y z) (x : α) (z : γ) : 0 ≤ margXZ P x z :=
  Finset.sum_nonneg fun y _ => hP x y z

omit [Fintype β] [Fintype γ] in
theorem margYZ_nonneg (hP : ∀ x y z, 0 ≤ P x y z) (y : β) (z : γ) : 0 ≤ margYZ P y z :=
  Finset.sum_nonneg fun x _ => hP x y z

omit [Fintype γ] in
theorem margZ_nonneg (hP : ∀ x y z, 0 ≤ P x y z) (z : γ) : 0 ≤ margZ P z :=
  Finset.sum_nonneg fun x _ => margXZ_nonneg hP x z

theorem condMI_eq_kl : condMI P = kl (joint P) (ciLaw P) := by
  unfold condMI kl
  simp only [Fintype.sum_prod_type, joint, ciLaw]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [div_div_eq_mul_div]

omit [Fintype γ] in
theorem ciLaw_nonneg (hP : ∀ x y z, 0 ≤ P x y z) (i : α × β × γ) : 0 ≤ ciLaw P i :=
  div_nonneg (mul_nonneg (margXZ_nonneg hP _ _) (margYZ_nonneg hP _ _)) (margZ_nonneg hP _)

omit [Fintype γ] in
theorem ciLaw_ac (hP : ∀ x y z, 0 ≤ P x y z) (i : α × β × γ) :
    ciLaw P i = 0 → joint P i = 0 := by
  obtain ⟨x, y, z⟩ := i
  simp only [ciLaw, joint, div_eq_zero_iff, mul_eq_zero]
  rintro ((h | h) | h)
  · exact le_antisymm (h ▸ le_margXZ hP x y z) (hP x y z)
  · exact le_antisymm (h ▸ le_margYZ hP x y z) (hP x y z)
  · exact le_antisymm (h ▸ (le_margXZ hP x y z).trans (margXZ_le_margZ hP x z)) (hP x y z)

theorem sum_ciLaw (hP : ∀ x y z, 0 ≤ P x y z) :
    ∑ i, joint P i = ∑ i, ciLaw P i := by
  simp only [Fintype.sum_prod_type, joint, ciLaw]
  have hL : ∑ x, ∑ y, ∑ z, P x y z = ∑ z, margZ P z := by
    unfold margZ
    calc _ = ∑ x, ∑ z, ∑ y, P x y z := Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hz : ∀ z, ∑ x, ∑ y, margXZ P x z * margYZ P y z / margZ P z = margZ P z := by
    intro z
    have hR : ∑ x, ∑ y, margXZ P x z * margYZ P y z / margZ P z =
        (∑ x, margXZ P x z) * (∑ y, margYZ P y z) / margZ P z := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    have hX : ∑ x, margXZ P x z = margZ P z := rfl
    have hY : ∑ y, margYZ P y z = margZ P z := by
      unfold margYZ margZ; rw [Finset.sum_comm]
    rw [hR, hX, hY]
    rcases (margZ_nonneg hP z).eq_or_lt with h | h
    · rw [← h]; simp
    · field_simp
  have hR : ∑ x, ∑ y, ∑ z, margXZ P x z * margYZ P y z / margZ P z = ∑ z, margZ P z := by
    calc _ = ∑ x, ∑ z, ∑ y, margXZ P x z * margYZ P y z / margZ P z :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z, ∑ x, ∑ y, margXZ P x z * margYZ P y z / margZ P z := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun z _ => hz z
  rw [hL, hR]

/-- **Conditional mutual information is non-negative.** -/
theorem condMI_nonneg (hP : ∀ x y z, 0 ≤ P x y z) : 0 ≤ condMI P := by
  rw [condMI_eq_kl]
  exact kl_nonneg (fun i => hP _ _ _) (ciLaw_nonneg hP) (ciLaw_ac hP) (sum_ciLaw hP)

/-- **`I(X;Y|Z) = 0` iff `X ⊥ Y | Z`**, in the form `P(x,y,z) P(z) = P(x,z) P(y,z)`. -/
theorem condMI_eq_zero_iff (hP : ∀ x y z, 0 ≤ P x y z) :
    condMI P = 0 ↔ ∀ x y z, P x y z * margZ P z = margXZ P x z * margYZ P y z := by
  rw [condMI_eq_kl,
    kl_eq_zero_iff (p := joint P) (fun i => hP _ _ _) (ciLaw_nonneg hP) (ciLaw_ac hP)
      (sum_ciLaw hP)]
  constructor
  · intro h x y z
    have hi := congrFun h (x, y, z)
    simp only [joint, ciLaw] at hi
    rcases (margZ_nonneg hP z).eq_or_lt with hz | hz
    · have h1 : margXZ P x z = 0 :=
        le_antisymm (hz ▸ margXZ_le_margZ hP x z) (margXZ_nonneg hP x z)
      rw [← hz, h1]; ring
    · rw [hi]; field_simp
  · intro h
    funext i
    obtain ⟨x, y, z⟩ := i
    simp only [joint, ciLaw]
    rcases (margZ_nonneg hP z).eq_or_lt with hz | hz
    · have h1 : margXZ P x z = 0 :=
        le_antisymm (hz ▸ margXZ_le_margZ hP x z) (margXZ_nonneg hP x z)
      have h2 : P x y z = 0 := le_antisymm (h1 ▸ le_margXZ hP x y z) (hP x y z)
      rw [h2, h1]; simp
    · rw [eq_div_iff hz.ne']; exact h x y z

end CondMI

/-! ## Zero conditional entropy and functional dependence -/

section CondEnt

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Marginal of `X`. -/
def margX (P : α → β → ℝ) (x : α) : ℝ := ∑ y, P x y

/-- Conditional entropy `H(Y|X) = Σ_x P(x) H(Y | X = x)`, written with
`negMulLog t = −t log t`. -/
noncomputable def condEnt (P : α → β → ℝ) : ℝ :=
  ∑ x, ∑ y, margX P x * negMulLog (P x y / margX P x)

variable {P : α → β → ℝ}

omit [Fintype α] in
theorem le_margX (hP : ∀ x y, 0 ≤ P x y) (x : α) (y : β) : P x y ≤ margX P x :=
  Finset.single_le_sum (f := fun y => P x y) (fun y _ => hP x y) (mem_univ y)

omit [Fintype α] in
theorem margX_nonneg (hP : ∀ x y, 0 ≤ P x y) (x : α) : 0 ≤ margX P x :=
  Finset.sum_nonneg fun y _ => hP x y

omit [Fintype α] in
theorem condEnt_term_nonneg (hP : ∀ x y, 0 ≤ P x y) (x : α) (y : β) :
    0 ≤ margX P x * negMulLog (P x y / margX P x) := by
  refine mul_nonneg (margX_nonneg hP x) (Real.negMulLog_nonneg ?_ ?_)
  · exact div_nonneg (hP x y) (margX_nonneg hP x)
  · rcases (margX_nonneg hP x).eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).mpr (le_margX hP x y)

/-- **Conditional entropy is non-negative.** -/
theorem condEnt_nonneg (hP : ∀ x y, 0 ≤ P x y) : 0 ≤ condEnt P :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => condEnt_term_nonneg hP x y

/-- `negMulLog t = 0` on `[0,1]` only at the endpoints. -/
theorem negMulLog_eq_zero_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : negMulLog t = 0) :
    t = 0 ∨ t = 1 := by
  rcases h0.eq_or_lt with h0' | h0'
  · exact Or.inl h0'.symm
  rcases h1.eq_or_lt with h1' | h1'
  · exact Or.inr h1'
  exfalso
  have hlog := Real.log_neg h0' h1'
  have : 0 < negMulLog t := by
    rw [Real.negMulLog]; nlinarith
  linarith

/-- **Zero conditional entropy ⟺ `Y` is a.s. a function of `X`**: for each `x`, at
most one `y` has positive joint mass. -/
theorem condEnt_eq_zero_iff (hP : ∀ x y, 0 ≤ P x y) :
    condEnt P = 0 ↔ ∀ x y y', P x y ≠ 0 → P x y' ≠ 0 → y = y' := by
  classical
  constructor
  · intro h x y y' hy hy'
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => condEnt_term_nonneg hP x y).mp h x (mem_univ x)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      condEnt_term_nonneg hP x y).mp hx
    have hpos : 0 < margX P x :=
      lt_of_lt_of_le (lt_of_le_of_ne (hP x y) (Ne.symm hy)) (le_margX hP x y)
    -- each conditional probability is `0` or `1`
    have h01 : ∀ w, P x w ≠ 0 → P x w = margX P x := by
      intro w hw
      have hw0 := hterm w (mem_univ w)
      rcases mul_eq_zero.mp hw0 with h' | h'
      · exact absurd h' hpos.ne'
      · rcases negMulLog_eq_zero_of_mem (div_nonneg (hP x w) hpos.le)
          ((div_le_one hpos).mpr (le_margX hP x w)) h' with h'' | h''
        · exact absurd ((div_eq_zero_iff.mp h'').resolve_right hpos.ne') hw
        · exact (div_eq_one_iff_eq hpos.ne').mp h''
    by_contra hne
    have hsub : ({y, y'} : Finset β) ⊆ univ := subset_univ _
    have hle : ∑ w ∈ ({y, y'} : Finset β), P x w ≤ margX P x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hP x w
    rw [Finset.sum_pair hne, h01 y hy, h01 y' hy'] at hle
    linarith
  · intro h
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : P x y = 0
    · rw [hy, zero_div, Real.negMulLog_zero, mul_zero]
    · have hm : margX P x = P x y := by
        unfold margX
        rw [Finset.sum_eq_single y (fun w _ hw => by
          by_contra hw'; exact hw (h x w y hw' hy)) (fun h' => absurd (mem_univ y) h')]
      rw [hm, div_self hy, Real.negMulLog_one, mul_zero]

/-- Functional form: `H(Y|X) = 0` iff there is `f` with `P(x,y) = 0` for `y ≠ f x`. -/
theorem condEnt_eq_zero_iff_exists_fun [Nonempty β] (hP : ∀ x y, 0 ≤ P x y) :
    condEnt P = 0 ↔ ∃ f : α → β, ∀ x y, y ≠ f x → P x y = 0 := by
  classical
  rw [condEnt_eq_zero_iff hP]
  constructor
  · intro h
    refine ⟨fun x => if hx : ∃ y, P x y ≠ 0 then hx.choose else Classical.arbitrary β,
      fun x y hy => ?_⟩
    by_contra hne
    have hx : ∃ y, P x y ≠ 0 := ⟨y, hne⟩
    simp only [hx, dite_true] at hy
    exact hy (h x y _ hne hx.choose_spec)
  · rintro ⟨f, hf⟩ x y y' hy hy'
    have e1 : y = f x := by by_contra h'; exact hy (hf x y h')
    have e2 : y' = f x := by by_contra h'; exact hy' (hf x y' h')
    rw [e1, e2]

end CondEnt

/-! ## Lemma 2.1: antitone increments with Cesàro limit are constant -/

/-- **`PlaneEntropy.tex` Lemma 2.1 (equality part).** Let `d` be non-increasing (the
entropy increments `h(W_{0:j}) − h(W_{0:j−1})`), with Cesàro means tending to `L`
(`= P − Eφ`) and `d 0 ≤ L` (from `L₁ ≥ 0`). Then `d j = L` for every `j`. -/
theorem antitone_cesaro_const {d : ℕ → ℝ} {L : ℝ} (hd : Antitone d)
    (hlim : Tendsto (fun n : ℕ => (∑ k ∈ range n, d k) / n) atTop (𝓝 L))
    (h0 : d 0 ≤ L) (j : ℕ) : d j = L := by
  have hle : ∀ k, d k ≤ L := fun k => (hd (Nat.zero_le k)).trans h0
  refine le_antisymm (hle j) ?_
  by_contra hlt
  push_neg at hlt
  set δ := L - d j with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  -- for `n ≥ 2j + 1` the mean is at most `L − δ/2`
  have hev : ∀ᶠ n : ℕ in atTop, (∑ k ∈ range n, d k) / n ≤ L - δ / 2 := by
    refine eventually_atTop.mpr ⟨2 * j + 1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsplit : ∑ k ∈ range n, (L - d k) ≥ ∑ k ∈ Ico j n, (L - d k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        simp only [mem_Ico] at hk; simp only [mem_range]; omega)
        (fun k _ _ => sub_nonneg.mpr (hle k))
    have htail : ∑ k ∈ Ico j n, (L - d k) ≥ ∑ _k ∈ Ico j n, δ :=
      Finset.sum_le_sum fun k hk => by
        simp only [mem_Ico] at hk
        rw [hδ]; linarith [hd hk.1]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at htail
    have hcast : ((n - j : ℕ) : ℝ) ≥ n / 2 := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * j + 1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hsum : ∑ k ∈ range n, d k ≤ n * L - n / 2 * δ := by
      have h1 : ∑ k ∈ range n, (L - d k) = n * L - ∑ k ∈ range n, d k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
      have h2 : (n : ℝ) / 2 * δ ≤ ((n - j : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hcast hδpos.le
      linarith
    rw [div_le_iff₀ hnpos]
    linarith
  have hL := le_of_tendsto hlim hev
  linarith

/-! ## Lemma 5.1: the telescoping bound -/

/-- **`PlaneEntropy.tex` Lemma 5.1, telescoping step (l.1043–1050).** Let `e r` be the
information between `X_{≤0}` and `X_{≥r}` given the grid. Assume `e` is non-negative,
non-increasing from `1` on, `e 1 ≤ C`, and the increment `r ↦ e (r − m) − e r`
(information of `X_{1:m}` with the distant cut) is non-increasing for `r ≥ m`. Then for
`m ≥ 1` and `ℓ ≥ 2m`, `e (ℓ − m) − e ℓ ≤ 2 C m / ℓ`. -/
theorem telescoping_rate_bound {e : ℕ → ℝ} {C : ℝ} {m ℓ : ℕ} (hm : 1 ≤ m)
    (hℓ : 2 * m ≤ ℓ) (he0 : ∀ r, 0 ≤ e r) (hanti : ∀ r s, 1 ≤ r → r ≤ s → e s ≤ e r)
    (he1 : e 1 ≤ C)
    (hinc : ∀ r s, m ≤ r → r ≤ s → e (s - m) - e s ≤ e (r - m) - e r) :
    e (ℓ - m) - e ℓ ≤ 2 * C * m / ℓ := by
  set R := (ℓ - 1) / m with hR
  have hRm : R * m ≤ ℓ - 1 := Nat.div_mul_le_self _ _
  have hRm' : ℓ ≤ (R + 1) * m := by
    have h' : ℓ - 1 < R * m + m := Nat.lt_div_mul_add (by omega)
    rw [Nat.succ_mul]; omega
  -- telescoping: `Σ_{i<R} [e(ℓ − (i+1)m) − e(ℓ − im)] = e(ℓ − Rm) − e(ℓ)`
  have htel : ∀ K, K ≤ R →
      (K : ℝ) * (e (ℓ - m) - e ℓ) ≤ e (ℓ - K * m) - e ℓ := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have hK' : K ≤ R := Nat.le_of_succ_le hK
      have hstep : e (ℓ - m) - e ℓ ≤ e (ℓ - K * m - m) - e (ℓ - K * m) := by
        have h1 : m ≤ ℓ - K * m := by
          have : (K + 1) * m ≤ ℓ - 1 := (Nat.mul_le_mul_right m hK).trans hRm
          rw [Nat.succ_mul] at this; omega
        exact hinc (ℓ - K * m) ℓ h1 (Nat.sub_le _ _)
      have heq : ℓ - K * m - m = ℓ - (K + 1) * m := by
        rw [Nat.succ_mul, Nat.sub_sub]
      rw [heq] at hstep
      push_cast
      have := ih hK'
      linarith
  have hfin := htel R le_rfl
  have hupper : e (ℓ - R * m) - e ℓ ≤ C := by
    have h1 : 1 ≤ ℓ - R * m := by omega
    linarith [hanti 1 (ℓ - R * m) le_rfl h1, he0 ℓ]
  have hRpos : (ℓ : ℝ) / (2 * m) ≤ R := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity)]
    have h1 : (ℓ : ℝ) ≤ (R + 1) * m := by exact_mod_cast hRm'
    have h2 : (2 * m : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    nlinarith
  have hℓpos : (0 : ℝ) < ℓ := by
    have : 0 < ℓ := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : 0 ≤ C := (he0 1).trans he1
  rcases le_or_gt (e (ℓ - m) - e ℓ) 0 with hneg | hpos
  · exact hneg.trans (by positivity)
  · rw [le_div_iff₀ hℓpos]
    have h1 : (ℓ : ℝ) / (2 * m) * (e (ℓ - m) - e ℓ) ≤ R * (e (ℓ - m) - e ℓ) :=
      mul_le_mul_of_nonneg_right hRpos hpos.le
    have h2 : (ℓ : ℝ) / (2 * m) * (e (ℓ - m) - e ℓ) ≤ C := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    linarith

end YangMillsLattice.SliceEntropy
