import GalSinger.TateComplex

/-!
# Lemma 2.1(4) and Theorem 2.2 of `tate-gal-cochains.tex`

Paper reference: `papers/tate-gal-cochains.tex`, ll. 155–162, 183–191 (Lemma 2.1(4))
and ll. 194–253 (Theorem 2.2).

* `GradedComplex.tensorSquare A` : the complex `A ⊗ₖ A` with total grading,
  differential `d ⊗ 1 + 1 ⊗ d` and the swap involution (signs are irrelevant
  since `2 = 0`).
* Lemma 2.1(4), unconditional parts: the square `z ⊗ z` of a degree-`p`
  cocycle is a `δ`-cycle in filtration `2p` (`sq_mem_Fil`, `sq_cycle`); the
  square map is additive (`sq_add`) and independent of the representative
  (`sq_coboundary`) modulo `δ`-boundaries; and, over a field, it is
  **injective** on `⊕ₚ Hᵖ(A)` (`sq_injective`).  Injectivity uses a dual
  functional `φ ⊗ φ` killing `im δ` instead of a basis of `H*(A)`.
* Theorem 2.2: `DiagonalModel` packages the three cochain-level maps of the
  proof (subdivision quasi-isomorphism, restriction to the diagonal with
  `k[C₂]`-free kernel, subdivision quasi-isomorphism on the diagonal).  From
  such a model we prove, unconditionally, that the square detects every
  nonzero class in filtration `2p` of `Ĥ(C*(P; M ⊗ M))`
  (`DiagonalModel.square_detects`) and the degree bound (2.2)
  (`DiagonalModel.degree_bound`).  The *existence* of a `DiagonalModel` for a
  finite simplicial complex with a local system is classical simplicial
  topology and is recorded as the explicit interface
  `GalSinger.Interfaces.SteenrodDiagonal` in `GalSinger/Interfaces.lean`.
-/

namespace GalSinger

open Finset TensorProduct

/-- Reindexing / support helper: two finite sums of `g` agree if `g` vanishes
outside a common subset `U`. -/
theorem sum_congr_support {M : Type*} [AddCommMonoid M] {g : ℤ → M} {S S' U : Finset ℤ}
    (hU : U ⊆ S) (hU' : U ⊆ S') (hg : ∀ m, m ∉ U → g m = 0) :
    ∑ m ∈ S, g m = ∑ m ∈ S', g m := by
  rw [← Finset.sum_subset hU (fun m _ hm => hg m hm),
    ← Finset.sum_subset hU' (fun m _ hm => hg m hm)]

/-- Reflection `l ↦ n - l` of a sum over `Icc`. -/
theorem sum_Icc_reflect {M : Type*} [AddCommMonoid M] (g : ℤ → M) (lo hi n : ℤ)
    (hg : ∀ l, (l < lo ∨ hi < l) → g l = 0) (hg' : ∀ l, (n - l < lo ∨ hi < n - l) → g l = 0) :
    ∑ l ∈ Icc lo hi, g (n - l) = ∑ l ∈ Icc lo hi, g l := by
  classical
  rw [← Finset.sum_image (f := g) (s := Icc lo hi) (g := fun l => n - l)
    (fun a _ b _ h => by simpa using h)]
  apply sum_congr_support (U := (Icc lo hi).filter (fun l => lo ≤ n - l ∧ n - l ≤ hi))
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨n - l, ⟨hl.2.1, hl.2.2⟩, by ring⟩
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    simp only [Finset.mem_Icc]
    exact hl.1
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc, not_and_or, not_le] at hl
    rcases hl with (h | h) | (h | h)
    · exact hg l (Or.inl h)
    · exact hg l (Or.inr h)
    · exact hg' l (Or.inl h)
    · exact hg' l (Or.inr h)

/-- Shift `l ↦ l + c` of a sum. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] (g : ℤ → M) (S : Finset ℤ) (c : ℤ) :
    ∑ l ∈ S, g (l + c) = ∑ m ∈ S.map (addRightEmbedding c), g m := by
  rw [Finset.sum_map]; rfl

namespace GradedComplex

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable (A : GradedComplex k V)

/-- Degree-`n` projection on `A ⊗ A`: `∑ₗ π l ⊗ π (n - l)`. -/
noncomputable def tπ (n : ℤ) : V ⊗[k] V →ₗ[k] V ⊗[k] V :=
  ∑ l ∈ Icc A.lo A.hi, TensorProduct.map (A.π l) (A.π (n - l))

theorem tπ_tmul (n : ℤ) (a b : V) :
    A.tπ n (a ⊗ₜ b) = ∑ l ∈ Icc A.lo A.hi, A.π l a ⊗ₜ A.π (n - l) b := by
  simp [tπ, LinearMap.sum_apply, TensorProduct.map_tmul]

/-- Differential `d ⊗ 1 + 1 ⊗ d` on `A ⊗ A`. -/
noncomputable def td : V ⊗[k] V →ₗ[k] V ⊗[k] V :=
  LinearMap.rTensor V A.d + LinearMap.lTensor V A.d

theorem td_tmul (a b : V) : A.td (a ⊗ₜ b) = A.d a ⊗ₜ b + a ⊗ₜ A.d b := by
  simp [td]

theorem π_eq_zero_of_out {i : ℤ} (h : i < A.lo ∨ A.hi < i) (x : V) : A.π i x = 0 :=
  A.π_out i h x

theorem d_π_hi (x : V) : A.d (A.π A.hi x) = 0 := by
  rw [← A.π_d, A.π_out _ (Or.inr (by omega))]

variable [CharP k 2]

/-- The tensor square `A ⊗ₖ A` with the swap involution (paper l. 155,
"a bounded `k`-complex `A` with the swap on `A ⊗ₖ A`"). -/
noncomputable def tensorSquare : TateComplex k (V ⊗[k] V) where
  lo := 2 * A.lo
  hi := 2 * A.hi
  π := A.tπ
  d := A.td
  π_π := by
    intro i j x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp
    | tmul a b =>
      by_cases hij : i = j
      · subst hij
        simp only [if_true, tπ_tmul, map_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.sum_eq_single l]
        · rw [A.π_self, A.π_self]
        · intro m _ hml
          rw [A.π_ne hml, TensorProduct.zero_tmul]
        · intro hl'; exact absurd hl hl'
      · simp only [hij, if_false, tπ_tmul, map_sum]
        apply Finset.sum_eq_zero
        intro l _
        apply Finset.sum_eq_zero
        intro m _
        by_cases hml : m = l
        · subst hml
          rw [A.π_ne (show i - m ≠ j - m by omega), TensorProduct.tmul_zero]
        · rw [A.π_ne hml, TensorProduct.zero_tmul]
  π_out := by
    intro n hn x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a b =>
      rw [tπ_tmul]
      apply Finset.sum_eq_zero
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [A.π_out (n - l) (by omega) b, TensorProduct.tmul_zero]
  sum_π := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    | tmul a b =>
      simp only [tπ_tmul]
      rw [Finset.sum_comm]
      have hb : ∀ l ∈ Icc A.lo A.hi,
          ∑ n ∈ Icc (2 * A.lo) (2 * A.hi), A.π l a ⊗ₜ[k] A.π (n - l) b = A.π l a ⊗ₜ b := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [← TensorProduct.tmul_sum]
        congr 1
        have := sum_shift (fun m => A.π m b) (Icc (2 * A.lo) (2 * A.hi)) (-l)
        simp only [← sub_eq_add_neg] at this
        rw [this]
        apply A.sum_π_of_out
        intro m hm
        rw [Finset.map_add_right_Icc, Finset.mem_Icc, not_and_or, not_le, not_le] at hm
        apply A.π_out
        omega
      rw [Finset.sum_congr rfl hb, ← TensorProduct.sum_tmul, A.sum_π]
  d_d := by
    intro x
    have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V ⊗[k] V)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a b =>
      simp only [td_tmul, map_add, A.d_d, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        zero_add, add_zero]
      exact h2 _
  π_d := by
    intro n x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [td_tmul, map_add, tπ_tmul, map_sum, Finset.sum_add_distrib]
      congr 1
      · -- first parts: reindex `l ↦ l - 1`
        have e1 : ∀ l, A.π l (A.d a) ⊗ₜ[k] A.π (n + 1 - l) b =
            (fun m => A.d (A.π m a) ⊗ₜ[k] A.π (n - m) b) (l + -1) := by
          intro l
          simp only [A.π_d', ← sub_eq_add_neg]
          congr 2; ring_nf
        simp only [e1]
        rw [sum_shift (fun m => A.d (A.π m a) ⊗ₜ[k] A.π (n - m) b) _ (-1),
          Finset.map_add_right_Icc]
        apply sum_congr_support (U := Icc A.lo (A.hi - 1))
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro m hm
          simp only [Finset.mem_Icc, not_and_or, not_le] at hm
          rcases hm with h | h
          · rw [A.π_out m (Or.inl h), map_zero, TensorProduct.zero_tmul]
          · rcases (show m = A.hi ∨ A.hi < m by omega) with rfl | h'
            · rw [A.d_π_hi, TensorProduct.zero_tmul]
            · rw [A.π_out m (Or.inr h'), map_zero, TensorProduct.zero_tmul]
      · apply Finset.sum_congr rfl
        intro l _
        rw [A.π_d', show n + 1 - l - 1 = n - l by ring]
  T := (TensorProduct.comm k V V).toLinearMap
  T_T := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  π_T := by
    intro n x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, tπ_tmul, map_sum]
      rw [← sum_Icc_reflect (fun l => A.π (n - l) b ⊗ₜ[k] A.π l a) A.lo A.hi n]
      · apply Finset.sum_congr rfl
        intro l _
        simp only [sub_sub_cancel]
      · intro l hl
        rw [A.π_out l hl, TensorProduct.tmul_zero]
      · intro l hl
        rw [A.π_out (n - l) hl, TensorProduct.zero_tmul]
  d_T := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, td_tmul, map_add]
      abel

theorem tensorSquare_π (n : ℤ) (x : V ⊗[k] V) : A.tensorSquare.π n x = A.tπ n x := rfl

theorem tensorSquare_δ_tmul (a b : V) :
    A.tensorSquare.δ (a ⊗ₜ b) = A.d a ⊗ₜ b + a ⊗ₜ A.d b + (a ⊗ₜ b + b ⊗ₜ a) := by
  rw [TateComplex.δ_apply]
  change A.td (a ⊗ₜ b) + (a ⊗ₜ b + (TensorProduct.comm k V V) (a ⊗ₜ b)) = _
  rw [td_tmul, TensorProduct.comm_tmul]

/-! ### Lemma 2.1(4): the Tate square -/

/-- The square of a degree-`p` element lies in filtration `2p`. -/
theorem sq_mem_Fil {p : ℤ} {z : V} (hz : A.π p z = z) :
    z ⊗ₜ[k] z ∈ A.tensorSquare.Fil (2 * p) := by
  intro n hn
  rw [tensorSquare_π, tπ_tmul]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l = p
  · subst hl
    rw [A.π_of_eq hz (show n - l ≠ l by omega), TensorProduct.tmul_zero]
  · rw [A.π_of_eq hz hl, TensorProduct.zero_tmul]

/-- The square of a cocycle is a `δ`-cycle. -/
theorem sq_cycle {z : V} (hz : A.d z = 0) : A.tensorSquare.δ (z ⊗ₜ[k] z) = 0 := by
  rw [tensorSquare_δ_tmul, hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add,
    zero_add]
  exact add_self_eq_zero_of_charTwo (k := k) _

/-- Additivity modulo `δ`-boundaries (paper l. 189: "The square map is additive
modulo `im N`"). -/
theorem sq_add {z z' : V} (hz : A.d z = 0) (hz' : A.d z' = 0) :
    (z + z') ⊗ₜ[k] (z + z') = z ⊗ₜ z + z' ⊗ₜ z' + A.tensorSquare.δ (z ⊗ₜ[k] z') := by
  rw [tensorSquare_δ_tmul, hz, hz', TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    zero_add, zero_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_add]
  abel

/-- Independence of the representative (paper ll. 189–190). -/
theorem sq_coboundary {z : V} (hz : A.d z = 0) (y : V) :
    (z + A.d y) ⊗ₜ[k] (z + A.d y) =
      z ⊗ₜ z + A.tensorSquare.δ (z ⊗ₜ[k] A.d y + y ⊗ₜ[k] A.d y + y ⊗ₜ[k] y) := by
  have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V ⊗[k] V)
  have key : (z + A.d y) ⊗ₜ[k] (z + A.d y) + ((y ⊗ₜ[k] A.d y + y ⊗ₜ[k] A.d y) +
      (A.d y ⊗ₜ[k] y + A.d y ⊗ₜ[k] y) + (y ⊗ₜ[k] y + y ⊗ₜ[k] y)) =
      z ⊗ₜ z + A.tensorSquare.δ (z ⊗ₜ[k] A.d y + y ⊗ₜ[k] A.d y + y ⊗ₜ[k] y) := by
    simp only [map_add, tensorSquare_δ_tmul, hz, A.d_d, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, zero_add, add_zero, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  simp only [h2, add_zero] at key
  exact key

end GradedComplex

section Injective

variable {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
variable (A : GradedComplex k V)

omit [CharP k 2] in
/-- A degree-`p` cocycle that is not a coboundary is detected by a functional
`φ` vanishing on all coboundaries and on all other degrees. -/
theorem GradedComplex.exists_detecting_functional {p : ℤ} {z : V} (hz : A.π p z = z)
    (hnot : ¬ ∃ y, A.π (p - 1) y = y ∧ A.d y = z) :
    ∃ φ : Module.Dual k V, φ z ≠ 0 ∧ (∀ y, φ (A.d y) = 0) ∧ (∀ x, φ x = φ (A.π p x)) := by
  set W : Submodule k V := LinearMap.range A.d ⊔ LinearMap.ker (A.π p) with hW
  have hzW : z ∉ W := by
    intro hmem
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hu
    apply hnot
    refine ⟨A.π (p - 1) y, A.π_self _ _, ?_⟩
    have := congrArg (A.π p) huv
    rw [map_add, LinearMap.mem_ker.mp hv, add_zero, hz, A.π_d'] at this
    exact this
  obtain ⟨φ, hφz, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzW inferInstance
  have hvan : ∀ w ∈ W, φ w = 0 := by
    intro w hw
    have : φ w ∈ W.map φ := Submodule.mem_map_of_mem hw
    rw [hφW] at this
    simpa using this
  refine ⟨φ, hφz, fun y => hvan _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ y)), ?_⟩
  intro x
  have hk : x - A.π p x ∈ W := by
    apply Submodule.mem_sup_right
    rw [LinearMap.mem_ker, map_sub, A.π_self, sub_self]
  have := hvan _ hk
  rwa [map_sub, sub_eq_zero] at this

/-- The functional `Φ(a ⊗ b) = φ(a) φ(b)` kills `δ`-boundaries when `φ` kills
coboundaries (in characteristic two). -/
theorem GradedComplex.square_functional_kills_δ (φ : Module.Dual k V)
    (hφd : ∀ y, φ (A.d y) = 0) (w : V ⊗[k] V) :
    (LinearMap.mul' k k ∘ₗ TensorProduct.map φ φ) (A.tensorSquare.δ w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul a b =>
    rw [GradedComplex.tensorSquare_δ_tmul]
    simp only [map_add, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply, hφd, zero_mul, mul_zero, zero_add]
    rw [mul_comm (φ b), ← two_mul, CharTwo.two_eq_zero, zero_mul]

/-- **Lemma 2.1(4), injectivity** (paper ll. 156–162): over a field of
characteristic two, if `∑ₚ zₚ ⊗ zₚ` is a `δ`-boundary in `A ⊗ A`, where `zₚ`
is a degree-`p` cocycle, then every `zₚ` is a coboundary.  Hence
`⊕ₚ Hᵖ(A) → Ĥ(A ⊗ A)`, `[z] ↦ [z ⊗ z]`, is injective. -/
theorem GradedComplex.sq_injective (P : Finset ℤ) (z : ℤ → V)
    (hz : ∀ p ∈ P, A.π p (z p) = z p) (_hdz : ∀ p ∈ P, A.d (z p) = 0)
    (hbd : ∃ w, A.tensorSquare.δ w = ∑ p ∈ P, z p ⊗ₜ[k] z p) :
    ∀ p ∈ P, ∃ y, A.π (p - 1) y = y ∧ A.d y = z p := by
  intro p hp
  by_contra hnot
  obtain ⟨φ, hφz, hφd, hφπ⟩ := A.exists_detecting_functional (hz p hp) hnot
  obtain ⟨w, hw⟩ := hbd
  have h0 := A.square_functional_kills_δ φ hφd w
  rw [hw, map_sum, Finset.sum_eq_single p] at h0
  · simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply] at h0
    exact hφz (mul_self_eq_zero.mp h0)
  · intro q hq hqp
    have : φ (z q) = 0 := by
      rw [hφπ, ← hz q hq, A.π_ne (Ne.symm hqp)]; simp
    simp [this]
  · intro h; exact absurd hp h

/-- Single-degree form of `sq_injective`. -/
theorem GradedComplex.sq_injective_single {p : ℤ} {z : V} (hz : A.π p z = z)
    (hdz : A.d z = 0) (hbd : ∃ w, A.tensorSquare.δ w = z ⊗ₜ[k] z) :
    ∃ y, A.π (p - 1) y = y ∧ A.d y = z := by
  have := A.sq_injective {p} (fun _ => z) (by simpa using hz) (by simpa using hdz)
    (by simpa using hbd) p (Finset.mem_singleton_self p)
  simpa using this

end Injective

/-! ### Theorem 2.2: the diagonal model -/

/-- The cochain-level data in the proof of Theorem 2.2 (paper ll. 215–245),
for `A = C*(P; M)` and `B = C*(P; M ⊗ M)` with the coefficient swap:

* `sdiv : C → A ⊗ A` — the subdivision map from cochains on the barycentric
  subdivision of the product cells of `P × P`; an equivariant
  quasi-isomorphism (ll. 220–227);
* `restr : C → CΔ` — restriction to the diagonal copy of `sd P`; surjective, with
  kernel free over `k[C₂]` in each degree because the remaining simplices
  occur in free pairs (ll. 229–236);
* `sdivΔ : CΔ → B` — the subdivision quasi-isomorphism for `sd P → P` with
  coefficients `M ⊗ M` (ll. 242–243). -/
structure DiagonalModel {k V VC VΔ VB : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [AddCommGroup VC] [Module k VC]
    [AddCommGroup VΔ] [Module k VΔ] [AddCommGroup VB] [Module k VB]
    (A : GradedComplex k V) (C : TateComplex k VC) (CΔ : TateComplex k VΔ)
    (B : TateComplex k VB) where
  /-- subdivision map onto the product-cell cochains `A ⊗ A` -/
  sdiv : TateHom C A.tensorSquare
  sdiv_qi : sdiv.IsQuasiIso
  /-- restriction to the diagonal -/
  restr : TateHom C CΔ
  restr_surj : ∀ y, ∃ x, restr.f x = y
  /-- the kernel of restriction is a sum of free pairs in each degree -/
  restr_free : ∀ i, ∃ W : Submodule k VC, (∀ w ∈ W, restr.f w = 0 ∧ C.π i w = w) ∧
    (∀ x, restr.f x = 0 → C.π i x = x → ∃ w ∈ W, ∃ w' ∈ W, x = w + C.T w') ∧
    (∀ w ∈ W, ∀ w' ∈ W, w + C.T w' = 0 → w = 0)
  /-- subdivision of the diagonal back to `P` -/
  sdivΔ : TateHom CΔ B
  sdivΔ_qi : sdivΔ.IsQuasiIso

namespace DiagonalModel

variable {k V VC VΔ VB : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [AddCommGroup VC] [Module k VC]
  [AddCommGroup VΔ] [Module k VΔ] [AddCommGroup VB] [Module k VB]
  {A : GradedComplex k V} {C : TateComplex k VC} {CΔ : TateComplex k VΔ}
  {B : TateComplex k VB} (M : DiagonalModel A C CΔ B)

/-- Restriction to the diagonal is injective on `Ĥ` (paper ll. 235–237, via
Lemma 2.1(3) on the kernel). -/
theorem restrict_injective (u : VC) (hu : C.δ u = 0) (v : VΔ) (hv : CΔ.δ v = M.restr.f u) :
    ∃ w, C.δ w = u := by
  obtain ⟨v', rfl⟩ := M.restr_surj v
  set K := LinearMap.ker M.restr.f
  have hmem : u - C.δ v' ∈ K := by
    rw [LinearMap.mem_ker, map_sub, ← M.restr.δ_f, hv, sub_self]
  have hcyc : C.δ (u - C.δ v') = 0 := by rw [map_sub, hu, C.δ_δ, sub_zero]
  obtain ⟨w, _, hw⟩ := C.exact_of_free K
    (fun i x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [← M.restr.π_f, hx, map_zero])
    (fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [← M.restr.d_f, hx, map_zero])
    (fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [← M.restr.T_f, hx, map_zero])
    (by
      intro i x hxK hx hNx
      obtain ⟨W, hW, hspan, huniq⟩ := M.restr_free i
      exact C.exact_N_of_free_pairs K W i (fun w hw => ⟨(hW w hw).1, (hW w hw).2⟩)
        (fun x hxK hx => hspan x hxK hx) huniq x hxK hx hNx)
    _ hmem hcyc
  exact ⟨w + v', by rw [map_add, hw, sub_add_cancel]⟩

/-- Restriction to the diagonal is surjective on `Ĥ`. -/
theorem restrict_surjective (v : VΔ) (hv : CΔ.δ v = 0) :
    ∃ u, C.δ u = 0 ∧ M.restr.f u = v := by
  obtain ⟨v', rfl⟩ := M.restr_surj v
  set K := LinearMap.ker M.restr.f
  have hmem : C.δ v' ∈ K := by rw [LinearMap.mem_ker, ← M.restr.δ_f, hv]
  obtain ⟨w, hwK, hw⟩ := C.exact_of_free K
    (fun i x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [← M.restr.π_f, hx, map_zero])
    (fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [← M.restr.d_f, hx, map_zero])
    (fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [← M.restr.T_f, hx, map_zero])
    (by
      intro i x hxK hx hNx
      obtain ⟨W, hW, hspan, huniq⟩ := M.restr_free i
      exact C.exact_N_of_free_pairs K W i (fun w hw => ⟨(hW w hw).1, (hW w hw).2⟩)
        (fun x hxK hx => hspan x hxK hx) huniq x hxK hx hNx)
    _ hmem (C.δ_δ v')
  refine ⟨v' - w, by rw [map_sub, hw, sub_self], ?_⟩
  rw [map_sub, LinearMap.mem_ker.mp hwK, sub_zero]

include M in
/-- Transfer of a filtered Tate class from `A ⊗ A` to `B`, reflecting
exactness (composite of the inverse subdivision isomorphism, restriction to
the diagonal and subdivision of the diagonal; paper ll. 239–245). -/
theorem transfer (s : ℤ) (q : V ⊗[k] V) (hq : q ∈ A.tensorSquare.Fil s)
    (hδq : A.tensorSquare.δ q = 0) :
    ∃ b ∈ B.Fil s, B.δ b = 0 ∧ ((∃ w, B.δ w = b) → ∃ w, A.tensorSquare.δ w = q) := by
  obtain ⟨c, hc, hδc, h, _, hsplit⟩ := M.sdiv.surjective_fil_of_quasiIso M.sdiv_qi s q hq hδq
  refine ⟨M.sdivΔ.f (M.restr.f c), M.sdivΔ.f_mem_Fil (M.restr.f_mem_Fil hc), ?_, ?_⟩
  · rw [M.sdivΔ.δ_f, M.restr.δ_f, hδc, map_zero, map_zero]
  · rintro ⟨w, hw⟩
    obtain ⟨w1, hw1⟩ := M.sdivΔ.injective_of_quasiIso M.sdivΔ_qi (M.restr.f c)
      (by rw [M.restr.δ_f, hδc, map_zero]) w hw
    obtain ⟨w2, hw2⟩ := M.restrict_injective c hδc w1 hw1
    refine ⟨h + M.sdiv.f w2, ?_⟩
    rw [map_add, M.sdiv.δ_f, hw2, hsplit]

include M in
/-- **Theorem 2.2, injectivity of (2.1)**: the classes `zₚ` (degree `p`
cocycles), squared, transported to `B`, give a `δ`-cycle in filtration `s`
(whenever `2p ≤ s` for all `p`), and if that cycle is exact then every `zₚ`
is a coboundary. -/
theorem square_detects (P : Finset ℤ) (s : ℤ) (hs : ∀ p ∈ P, 2 * p ≤ s) (z : ℤ → V)
    (hz : ∀ p ∈ P, A.π p (z p) = z p) (hdz : ∀ p ∈ P, A.d (z p) = 0) :
    ∃ b ∈ B.Fil s, B.δ b = 0 ∧
      ((∃ w, B.δ w = b) → ∀ p ∈ P, ∃ y, A.π (p - 1) y = y ∧ A.d y = z p) := by
  have hq : ∑ p ∈ P, z p ⊗ₜ[k] z p ∈ A.tensorSquare.Fil s := by
    apply Submodule.sum_mem
    intro p hp
    exact A.tensorSquare.Fil_mono (hs p hp) (A.sq_mem_Fil (hz p hp))
  have hδq : A.tensorSquare.δ (∑ p ∈ P, z p ⊗ₜ[k] z p) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero (fun p hp => A.sq_cycle (hdz p hp))
  obtain ⟨b, hb, hδb, hrefl⟩ := M.transfer s _ hq hδq
  refine ⟨b, hb, hδb, fun hex => ?_⟩
  obtain ⟨w, hw⟩ := hrefl hex
  exact A.sq_injective P z hz hdz ⟨w, hw⟩

include M in
/-- **Theorem 2.2, degree bound (2.2)** (paper ll. 208–211):
if `H^q(P; M ⊗ M) = 0` for all `q ≤ 2p`, then `H^p(P; M) = 0`. -/
theorem degree_bound (p : ℤ) (hB : ∀ q ≤ 2 * p, B.CohomVanishes q) :
    A.CohomVanishes p := by
  intro z hz hdz
  obtain ⟨b, hb, hδb, hrefl⟩ :=
    M.square_detects {p} (2 * p) (by simp) (fun _ => z) (by simpa using hz) (by simpa using hdz)
  obtain ⟨w, _, hw⟩ := B.fil_exact (2 * p) hB b hb hδb
  have := hrefl ⟨w, hw⟩ p (Finset.mem_singleton_self p)
  simpa using this

end DiagonalModel

end GalSinger
