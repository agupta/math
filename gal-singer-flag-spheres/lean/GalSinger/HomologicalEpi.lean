import GalSinger.Interfaces

/-!
# §3: division closures and free quotients (Lemma 3.1, Theorem 3.2)

Machine-checked here, unconditionally:

* **Poly-free groups are locally indicable** (paper ll. 381–383):
  `PolyFreeSeries.locallyIndicable`.  The proof uses the Nielsen–Schreier
  theorem from Mathlib (`subgroupIsFreeOfIsFree`).  As the paper notes (l. 379),
  no finiteness of bases is needed, and the argument does not even use that the
  subgroup is finitely generated.
* **The involution** (paper ll. 384–390).  The square of an anti-endomorphism of
  a division ring that fixes a generating set is the identity
  (`antiHom_involutive`).  With Hughes' uniqueness theorem and the Malcev–Neumann
  inputs (interfaces), this gives an anti-involution of `D_G` extending
  `g ↦ g⁻¹` (`exists_involution`), with no assumption that termwise inversion
  preserves well-ordered supports.
* **Theorem 3.2, induction skeleton** (ll. 442–465): `thm_3_2`, by induction
  along the poly-free series, from the explicitly labelled paper step
  `HomEpiStep`.

**Not machine-checked:** Lemma 3.1 and the base-change computation inside the
induction step.  Mathlib has no balanced tensor products or `Tor` over
noncommutative rings, no crossed products, no universal localisation and no
Malcev–Neumann series.  They are packaged in `HomEpiStep`, documented as a paper
step and listed in `AUDIT.md` §5.
-/

namespace GalSinger

open Function GalSinger.Interfaces

universe u w

/-! ### Poly-free groups -/

/-- A **poly-free series** for `G`: `1 = S₀ ≤ S₁ ≤ ⋯ ≤ Sₙ = G` in which each
`Sᵢ` is the kernel of a surjection from `Sᵢ₊₁` onto a free group (of arbitrary
rank). -/
structure PolyFreeSeries (G : Type u) [Group G] where
  n : ℕ
  S : ℕ → Subgroup G
  S_zero : S 0 = ⊥
  S_top : S n = ⊤
  /-- the free quotient `Sᵢ₊₁ / Sᵢ`, presented by its basis -/
  X : ℕ → Type u
  q : ∀ i, S (i + 1) →* FreeGroup (X i)
  q_surj : ∀ i < n, Surjective (q i)
  q_ker : ∀ i < n, (q i).ker = (S i).subgroupOf (S (i + 1))

/-- A nontrivial free group maps onto `ℤ`. -/
theorem IsFreeGroup.exists_surjective_int {F : Type*} [Group F] [IsFreeGroup F]
    (h : ∃ x : F, x ≠ 1) : ∃ f : F →* Multiplicative ℤ, Surjective f := by
  obtain ⟨x, hx⟩ := h
  have hne : Nonempty (IsFreeGroup.Generators F) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : MonoidHom.id F = 1 := IsFreeGroup.ext_hom fun a => isEmptyElim a
    exact hx (by simpa using DFunLike.congr_fun this x)
  obtain ⟨a⟩ := hne
  refine ⟨IsFreeGroup.lift (fun _ => Multiplicative.ofAdd 1),
    fun m => ⟨(IsFreeGroup.of a) ^ (Multiplicative.toAdd m), ?_⟩⟩
  rw [map_zpow, IsFreeGroup.lift_of, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- **Poly-free groups are locally indicable** (paper ll. 381–383).  Every
nontrivial subgroup `H` has a nontrivial image in the free quotient
`S_{j+1}/S_j`, where `S_{j+1}` is the first term of the series containing `H`.
That image is free by Nielsen–Schreier, hence maps onto `ℤ`. -/
theorem PolyFreeSeries.locallyIndicable {G : Type u} [Group G] (P : PolyFreeSeries G) :
    LocallyIndicable G := by
  classical
  intro H _ hH
  have hex : ∃ i, H ≤ P.S i := ⟨P.n, by rw [P.S_top]; exact le_top⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, H ≤ P.S i ∧ ∀ m < i, ¬ H ≤ P.S m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  cases i with
  | zero => exact absurd (le_bot_iff.mp (P.S_zero ▸ hi)) hH
  | succ j =>
    have hjn : j < P.n := by
      by_contra hjn
      exact hmin P.n (by omega) (by rw [P.S_top]; exact le_top)
    obtain ⟨h, hhH, hhS⟩ := SetLike.not_le_iff_exists.mp (hmin j (Nat.lt_succ_self j))
    let φ : H →* FreeGroup (P.X j) := (P.q j).comp (Subgroup.inclusion hi)
    have hφ : φ ⟨h, hhH⟩ ≠ 1 := by
      intro h1
      have hker : (Subgroup.inclusion hi ⟨h, hhH⟩ : P.S (j + 1)) ∈ (P.q j).ker := h1
      rw [P.q_ker j hjn, Subgroup.mem_subgroupOf] at hker
      exact hhS hker
    obtain ⟨f, hf⟩ := IsFreeGroup.exists_surjective_int (F := φ.range)
      ⟨⟨φ ⟨h, hhH⟩, ⟨_, rfl⟩⟩, fun h1 => hφ (congrArg Subtype.val h1)⟩
    exact ⟨f.comp φ.rangeRestrict, hf.comp (MonoidHom.rangeRestrict_surjective φ)⟩

/-! ### The involution -/

/-- An additive, anti-multiplicative, unital self-map of a division ring whose
square fixes a generating set is an involution. -/
theorem antiHom_involutive {D : Type*} [DivisionRing D] (τ : D → D) (h1 : τ 1 = 1)
    (hadd : ∀ a b, τ (a + b) = τ a + τ b) (hmul : ∀ a b, τ (a * b) = τ b * τ a)
    (s : Set D) (hgen : Subfield.closure s = ⊤) (hs : ∀ x ∈ s, τ (τ x) = x) (x : D) :
    τ (τ x) = x := by
  have h0 : τ 0 = 0 := by simpa using hadd 0 0
  let σ : D →+* D :=
    { toFun := fun x => τ (τ x)
      map_one' := by simp only [h1]
      map_mul' := fun a b => by simp only [hmul]
      map_zero' := by simp only [h0]
      map_add' := fun a b => by simp only [hadd] }
  have := RingHom.eqOn_field_closure (f := σ) (g := RingHom.id D) (s := s) hs
  exact this (by rw [hgen]; trivial)

/-- **The anti-involution of `D_G`** (paper ll. 384–390).  Suppose `G` has a
poly-free series and `D_G` is a Malcev–Neumann division closure.  Given Hughes'
uniqueness theorem, there is an additive, anti-multiplicative map `τ` of `D_G`
with `τ(g) = g⁻¹` on `G`, fixing `k`, and `τ ∘ τ = id`. -/
theorem exists_involution {k : Type*} [Field k] {G : Type u} [Group G]
    (P : PolyFreeSeries G) (HU : HughesUniqueness.{w} k G) (M : MalcevNeumannClosure.{w} k G) :
    letI := M.divRing; letI := M.alg
    ∃ τ : M.D → M.D, τ 1 = 1 ∧ (∀ a b, τ (a + b) = τ a + τ b) ∧
      (∀ a b, τ (a * b) = τ b * τ a) ∧ (∀ g, τ (M.ι g) = M.ι g⁻¹) ∧
      (∀ c, τ (algebraMap k M.D c) = algebraMap k M.D c) ∧ ∀ x, τ (τ x) = x := by
  letI := M.divRing; letI := M.alg
  obtain ⟨Φ, hΦι, hΦk⟩ := HU.unique P.locallyIndicable M.D M.Dᵐᵒᵖ M.ι (opInv M.ι)
    M.hughesFree M.hughesFree_op
  let τ : M.D → M.D := fun x => MulOpposite.unop (Φ x)
  have h1 : τ 1 = 1 := by simp [τ]
  have hadd : ∀ a b, τ (a + b) = τ a + τ b := fun a b => by simp [τ]
  have hmul : ∀ a b, τ (a * b) = τ b * τ a := fun a b => by simp [τ]
  have hι : ∀ g, τ (M.ι g) = M.ι g⁻¹ := fun g => by simp [τ, hΦι, opInv]
  have hk : ∀ c, τ (algebraMap k M.D c) = algebraMap k M.D c := fun c => by
    simp [τ, hΦk, MulOpposite.algebraMap_apply]
  refine ⟨τ, h1, hadd, hmul, hι, hk, ?_⟩
  refine antiHom_involutive τ h1 hadd hmul
    (M.ι '' ((⊤ : Subgroup G) : Set G) ∪ Set.range (algebraMap k M.D)) ?_ ?_
  · have := M.hughesFree.generates
    simpa [divClosure] using this
  · rintro x (⟨g, -, rfl⟩ | ⟨c, rfl⟩)
    · rw [hι, hι, inv_inv]
    · rw [hk, hk]

/-! ### Theorem 3.2 -/

/-- **PAPER STEP (not machine-checked)** — the inductive step of Theorem 3.2
(paper ll. 406–466), for a predicate `HE N` read as "`kN → D_N` is a homological
epimorphism", i.e. `D_N ⊗_{kN} D_N ≅ D_N` and `Tor_i^{kN}(D_N, D_N) = 0` for
`i > 0`.

* `base`: the trivial group (no localisation, l. 377).
* `step`: if `N = ker(H ↠ F)` with `F` free and `HE N`, then `HE H`.  In the
  paper this combines
  - **Lemma 3.1** (the crossed product `S = D_N * F → D_H` is a homological
    epimorphism);
  - the base change `S ⊗^L_{kH} S ≃ S ⊗^L_{kN} D_N ≃ S` (ll. 453–463);
  - composition of homological epimorphisms (ll. 397–404).

  Lemma 3.1 relies on the classical inputs: free ideal rings and universal
  localisation (Cohn, *Free Ideal Rings and Localization in General Rings*,
  CUP 2006, Ch. 7); Henneke–López-Álvarez, arXiv:2006.08454, Prop. 1.16 and
  Thm. 4.2; Hughes' uniqueness (see `HughesUniqueness`).

Mathlib lacks the objects needed to state these (balanced tensor products and
`Tor` over noncommutative rings, crossed products, universal localisation). -/
structure HomEpiStep {G : Type u} [Group G] (HE : Subgroup G → Prop) : Prop where
  base : HE ⊥
  step : ∀ (N H : Subgroup G) (X : Type u) (q : H →* FreeGroup X), Surjective q →
    q.ker = N.subgroupOf H → HE N → HE H

/-- **Theorem 3.2** (paper ll. 437–466), induction on the length of the
poly-free series. -/
theorem thm_3_2 {G : Type u} [Group G] (P : PolyFreeSeries G) {HE : Subgroup G → Prop}
    (St : HomEpiStep HE) : HE ⊤ := by
  have key : ∀ i ≤ P.n, HE (P.S i) := by
    intro i
    induction i with
    | zero => intro _; rw [P.S_zero]; exact St.base
    | succ j ih =>
      intro hj
      exact St.step (P.S j) (P.S (j + 1)) (P.X j) (P.q j) (P.q_surj j (by omega))
        (P.q_ker j (by omega)) (ih (by omega))
  rw [← P.S_top]; exact key P.n le_rfl

end GalSinger
