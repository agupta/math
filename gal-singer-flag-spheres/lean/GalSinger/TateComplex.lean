import Mathlib

/-!
# Lemma 2.1 of `tate-gal-cochains.tex`: total Tate cohomology of an involution

Paper reference: `papers/tate-gal-cochains.tex`, §2.1, ll. 131–192.

Let `C` be a bounded cochain complex of `k`-modules with an involution `T`
commuting with `d`, where `2 = 0` in `k`.  Put `N = 1 + T` and `δ = d + N` on
`⊕ᵢ Cⁱ`.  We model the graded module *internally*: one `k`-module `V` with a
family of degree projections `π i : V → V` (orthogonal idempotents summing to
the identity over a finite window `[lo, hi]`), so that `x ∈ Cⁱ` means
`π i x = x`.  This avoids dependent-type casts for `C^(i+1)` and makes cones
and tensor squares straightforward.

Main results (all unconditional):
* `TateComplex.δ_δ` : `δ² = 0` in characteristic two;
* `TateComplex.fil_exact` : **Lemma 2.1(1)**;
* `TateComplex.exact_of_free` : **Lemma 2.1(3)** (relative to an invariant submodule);
* `TateHom.injective_of_quasiIso`, `TateHom.surjective_fil_of_quasiIso` :
  **Lemma 2.1(2)** (isomorphism on `Ĥ`, filtration preserved in both directions),
  via the mapping cone `TateHom.cone`.

Lemma 2.1(4) (Tate squares) is in `GalSinger/TateSquare.lean`.
-/

namespace GalSinger

open Finset

section CharTwo

variable {k V : Type*} [CommRing k] [CharP k 2] [AddCommGroup V] [Module k V]

include k in
/-- In a module over a ring of characteristic two, `v + v = 0`. -/
theorem add_self_eq_zero_of_charTwo (v : V) : v + v = 0 := by
  rw [← two_smul k v, CharTwo.two_eq_zero, zero_smul]

include k in
theorem neg_eq_self_of_charTwo (v : V) : -v = v := by
  rw [neg_eq_iff_add_eq_zero]; exact add_self_eq_zero_of_charTwo (k := k) v

include k in
theorem sub_eq_add_of_charTwo (v w : V) : v - w = v + w := by
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo (k := k)]

end CharTwo

/-- A bounded `ℤ`-graded cochain complex of `k`-modules, presented internally:
`π i` is the projection onto the degree-`i` summand. -/
structure GradedComplex (k : Type*) (V : Type*) [CommRing k] [AddCommGroup V]
    [Module k V] where
  /-- lower bound of the degree window -/
  lo : ℤ
  /-- upper bound of the degree window -/
  hi : ℤ
  /-- projection onto degree `i` -/
  π : ℤ → V →ₗ[k] V
  /-- the differential, of degree `+1` -/
  d : V →ₗ[k] V
  π_π : ∀ i j x, π i (π j x) = if i = j then π i x else 0
  π_out : ∀ i, (i < lo ∨ hi < i) → ∀ x, π i x = 0
  sum_π : ∀ x, ∑ i ∈ Icc lo hi, π i x = x
  d_d : ∀ x, d (d x) = 0
  π_d : ∀ i x, π (i + 1) (d x) = d (π i x)

/-- A bounded cochain complex with an involution `T` commuting with the grading
and with `d` (paper §2.1, ll. 133–134). -/
structure TateComplex (k : Type*) (V : Type*) [CommRing k] [AddCommGroup V]
    [Module k V] extends GradedComplex k V where
  /-- the involution -/
  T : V →ₗ[k] V
  T_T : ∀ x, T (T x) = x
  π_T : ∀ i x, π i (T x) = T (π i x)
  d_T : ∀ x, d (T x) = T (d x)

namespace GradedComplex

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable (C : GradedComplex k V)

theorem π_self (i : ℤ) (x : V) : C.π i (C.π i x) = C.π i x := by
  simp [C.π_π]

theorem π_ne {i j : ℤ} (h : i ≠ j) (x : V) : C.π i (C.π j x) = 0 := by
  simp [C.π_π, h]

theorem π_of_eq {i j : ℤ} {x : V} (hx : C.π j x = x) (h : i ≠ j) : C.π i x = 0 := by
  rw [← hx, C.π_ne h]

theorem π_d' (i : ℤ) (x : V) : C.π i (C.d x) = C.d (C.π (i - 1) x) := by
  have := C.π_d (i - 1) x
  rwa [sub_add_cancel] at this

/-- Summing the projections over any finite set outside of which they vanish. -/
theorem sum_π_of_out (S : Finset ℤ) (x : V) (h : ∀ i ∉ S, C.π i x = 0) :
    ∑ i ∈ S, C.π i x = x := by
  classical
  have h1 : ∑ i ∈ S, C.π i x = ∑ i ∈ S ∪ Icc C.lo C.hi, C.π i x := by
    apply Finset.sum_subset Finset.subset_union_left
    intro i hi hiS
    exact h i hiS
  have h2 : ∑ i ∈ Icc C.lo C.hi, C.π i x = ∑ i ∈ S ∪ Icc C.lo C.hi, C.π i x := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    apply C.π_out
    simp only [Finset.mem_Icc, not_and_or, not_le] at hi
    exact hi
  rw [h1, ← h2, C.sum_π]

/-- The ordinary cohomology `Hⁱ(C)` vanishes. -/
def CohomVanishes (i : ℤ) : Prop :=
  ∀ x, C.π i x = x → C.d x = 0 → ∃ y, C.π (i - 1) y = y ∧ C.d y = x

/-- The subspace of elements with components only in degrees `≤ s`. -/
def Fil (s : ℤ) : Submodule k V where
  carrier := {x | ∀ i, s < i → C.π i x = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by intro i _; simp
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

theorem mem_Fil {s : ℤ} {x : V} : x ∈ C.Fil s ↔ ∀ i, s < i → C.π i x = 0 := Iff.rfl

theorem Fil_mono {s t : ℤ} (h : s ≤ t) : C.Fil s ≤ C.Fil t := by
  intro x hx i hi
  exact hx i (lt_of_le_of_lt h hi)

theorem mem_Fil_of_π_eq {s : ℤ} {x : V} (hx : C.π s x = x) : x ∈ C.Fil s := by
  intro i hi
  exact C.π_of_eq hx (ne_of_gt hi)

theorem mem_Fil_hi (x : V) : x ∈ C.Fil C.hi := by
  intro i hi
  exact C.π_out i (Or.inr hi) x

theorem eq_zero_of_mem_Fil_lt {s : ℤ} {x : V} (hx : x ∈ C.Fil s) (hs : s < C.lo) : x = 0 := by
  rw [← C.sum_π x]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact hx i (by omega)

end GradedComplex

namespace TateComplex

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable (C : TateComplex k V)

/-- The norm `N = 1 + T`. -/
def N : V →ₗ[k] V := LinearMap.id + C.T

/-- The total Tate differential `δ = d + N` (paper l. 137). -/
def δ : V →ₗ[k] V := C.d + C.N

theorem N_apply (x : V) : C.N x = x + C.T x := rfl

theorem δ_apply (x : V) : C.δ x = C.d x + (x + C.T x) := rfl

theorem π_N (i : ℤ) (x : V) : C.π i (C.N x) = C.N (C.π i x) := by
  simp [N_apply, C.π_T]

theorem π_δ (i : ℤ) (x : V) :
    C.π i (C.δ x) = C.d (C.π (i - 1) x) + C.N (C.π i x) := by
  rw [δ_apply, map_add, C.π_d', ← N_apply, C.π_N]

variable [CharP k 2]

/-- `δ² = 0`, using `d² = 0`, `T² = 1`, `dT = Td` and `2 = 0`. -/
theorem δ_δ (x : V) : C.δ (C.δ x) = 0 := by
  have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V)
  have e : C.δ (C.δ x) = (C.d x + C.d x) + (C.T (C.d x) + C.T (C.d x)) + (x + x) +
      (C.T x + C.T x) := by
    simp only [δ_apply, map_add, C.d_d, C.T_T, C.d_T]
    abel
  rw [e]; simp [h2]

/-- The `N`-norm of an `N`-norm vanishes. -/
theorem N_N (x : V) : C.N (C.N x) = 0 := by
  simp only [N_apply, map_add, C.T_T]
  have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V)
  have e : x + C.T x + (C.T x + x) = (x + x) + (C.T x + C.T x) := by abel
  rw [e, h2, h2, add_zero]

/-- **Lemma 2.1(1)** (paper ll. 151, 166–170).  If `Hⁱ(C) = 0` for all
`i ≤ s`, then every `δ`-cycle with components in degrees `≤ s` is the
`δ`-boundary of an element with components in degrees `≤ s - 1`.  In
particular `F_s Ĥ(C) = 0`. -/
theorem fil_exact (s : ℤ) (hH : ∀ i ≤ s, C.CohomVanishes i) :
    ∀ u ∈ C.Fil s, C.δ u = 0 → ∃ w ∈ C.Fil (s - 1), C.δ w = u := by
  have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V)
  have key : ∀ t, C.lo - 1 ≤ t → t ≤ s →
      ∀ u ∈ C.Fil t, C.δ u = 0 → ∃ w ∈ C.Fil (t - 1), C.δ w = u := by
    intro t ht
    induction t, ht using Int.le_induction with
    | base =>
      intro _ u hu _
      have : u = 0 := C.eq_zero_of_mem_Fil_lt hu (by omega)
      exact ⟨0, zero_mem _, by simp [this]⟩
    | succ t ht ih =>
      intro hts u hu hδ
      set a := C.π (t + 1) u with ha_def
      -- the top component is an ordinary cocycle
      have hda : C.d a = 0 := by
        have h0 : C.π (t + 1 + 1) (C.δ u) = 0 := by rw [hδ, map_zero]
        rw [C.π_δ, add_sub_cancel_right] at h0
        have hz : C.π (t + 1 + 1) u = 0 := hu _ (by omega)
        rwa [hz, map_zero, add_zero] at h0
      obtain ⟨y, hy, hdy⟩ := hH (t + 1) hts a (C.π_self _ _) hda
      rw [add_sub_cancel_right] at hy
      set u' := u - C.δ y with hu'_def
      have hu' : u' ∈ C.Fil t := by
        intro i hi
        have hyi : ∀ j, j ≠ t → C.π j y = 0 := fun j hj => C.π_of_eq hy hj
        rcases (show i = t + 1 ∨ t + 1 < i by omega) with rfl | hlt
        · rw [hu'_def, map_sub, C.π_δ, add_sub_cancel_right, hy, hdy,
            hyi (t + 1) (by omega), map_zero, add_zero, sub_self]
        · rw [hu'_def, map_sub, C.π_δ, hu i (by omega), hyi i (by omega),
            hyi (i - 1) (by omega), map_zero, map_zero, add_zero, sub_self]
      have hδu' : C.δ u' = 0 := by
        rw [hu'_def, map_sub, hδ, C.δ_δ, sub_zero]
      obtain ⟨w', hw', hδw'⟩ := ih (by omega) u' hu' hδu'
      refine ⟨w' + y, ?_, ?_⟩
      · rw [add_sub_cancel_right]
        exact add_mem (C.Fil_mono (by omega) hw') (C.mem_Fil_of_π_eq hy)
      · rw [map_add, hδw', hu'_def, sub_add_cancel]
  intro u hu hδ
  by_cases hs : C.lo - 1 ≤ s
  · exact key s hs le_rfl u hu hδ
  · have : u = 0 := C.eq_zero_of_mem_Fil_lt hu (by omega)
    exact ⟨0, zero_mem _, by simp [this]⟩

/-- **Lemma 2.1(3)** (paper ll. 154, 181–182), relative form.  Let `K` be a
submodule stable under `π`, `d`, `T`, such that in each degree `ker N = im N`
inside `K` (e.g. `K` is free over `k[C₂]` in each degree, see
`exact_N_of_free_pairs`).  Then every `δ`-cycle in `K` is a `δ`-boundary of an
element of `K`.  Taking `K = ⊤` gives `Ĥ(C) = 0`. -/
theorem exact_of_free (K : Submodule k V)
    (hπK : ∀ i x, x ∈ K → C.π i x ∈ K) (hdK : ∀ x, x ∈ K → C.d x ∈ K)
    (hTK : ∀ x, x ∈ K → C.T x ∈ K)
    (hfree : ∀ i x, x ∈ K → C.π i x = x → C.N x = 0 →
      ∃ y ∈ K, C.π i y = y ∧ C.N y = x) :
    ∀ u ∈ K, C.δ u = 0 → ∃ w ∈ K, C.δ w = u := by
  have hδK : ∀ x, x ∈ K → C.δ x ∈ K := by
    intro x hx
    rw [δ_apply]
    exact add_mem (hdK x hx) (add_mem hx (hTK x hx))
  have key : ∀ t, t ≤ C.hi + 1 → ∀ u ∈ K, (∀ i, i < t → C.π i u = 0) → C.δ u = 0 →
      ∃ w ∈ K, C.δ w = u := by
    intro t ht
    induction t, ht using Int.le_induction_down with
    | base =>
      intro u _ hu _
      have : u = 0 := by
        rw [← C.sum_π u]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact hu i (by omega)
      exact ⟨0, zero_mem _, by simp [this]⟩
    | pred t ht ih =>
      intro u huK hu hδ
      set a := C.π (t - 1) u with ha_def
      have hNa : C.N a = 0 := by
        have h0 : C.π (t - 1) (C.δ u) = 0 := by rw [hδ, map_zero]
        rw [C.π_δ, hu (t - 1 - 1) (by omega), map_zero, zero_add] at h0
        exact h0
      obtain ⟨y, hyK, hy, hNy⟩ := hfree (t - 1) a (hπK _ _ huK) (C.π_self _ _) hNa
      set u' := u - C.δ y with hu'_def
      have hyi : ∀ j, j ≠ t - 1 → C.π j y = 0 := fun j hj => C.π_of_eq hy hj
      have hu' : ∀ i, i < t → C.π i u' = 0 := by
        intro i hi
        rcases (show i = t - 1 ∨ i < t - 1 by omega) with rfl | hlt
        · rw [hu'_def, map_sub, C.π_δ, hy, hNy, hyi (t - 1 - 1) (by omega), map_zero,
            zero_add, sub_self]
        · rw [hu'_def, map_sub, C.π_δ, hu i (by omega), hyi i (by omega),
            hyi (i - 1) (by omega), map_zero, map_zero, add_zero, sub_self]
      have hδu' : C.δ u' = 0 := by rw [hu'_def, map_sub, hδ, C.δ_δ, sub_zero]
      obtain ⟨w', hw'K, hδw'⟩ :=
        ih u' (sub_mem huK (hδK y hyK)) hu' hδu'
      exact ⟨w' + y, add_mem hw'K hyK, by rw [map_add, hδw', hu'_def, sub_add_cancel]⟩
  intro u huK hδ
  exact key (min C.lo (C.hi + 1)) (min_le_right _ _) u huK
    (fun i hi => C.π_out i (Or.inl (lt_of_lt_of_le hi (min_le_left _ _))) u) hδ

/-- Free `k[C₂]`-modules satisfy `ker N = im N`.  Model: inside the degree-`i`
part of `K`, a submodule `W` such that every element is uniquely `w + T w'`
with `w, w' ∈ W` ("simplices occur in free pairs", paper ll. 233–235). -/
theorem exact_N_of_free_pairs (K W : Submodule k V) (i : ℤ)
    (hW : ∀ w ∈ W, w ∈ K ∧ C.π i w = w)
    (hspan : ∀ x, x ∈ K → C.π i x = x → ∃ w ∈ W, ∃ w' ∈ W, x = w + C.T w')
    (huniq : ∀ w ∈ W, ∀ w' ∈ W, w + C.T w' = 0 → w = 0) :
    ∀ x, x ∈ K → C.π i x = x → C.N x = 0 → ∃ y ∈ K, C.π i y = y ∧ C.N y = x := by
  have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V)
  intro x hxK hx hNx
  obtain ⟨w, hw, w', hw', rfl⟩ := hspan x hxK hx
  -- `N (w + T w') = (w + w') + T (w + w')`
  have hsum : (w + w') + C.T (w + w') = 0 := by
    have : C.N (w + C.T w') = (w + w') + C.T (w + w') := by
      simp only [N_apply, map_add, C.T_T]; abel
    rw [← this, hNx]
  have hww : w + w' = 0 := huniq _ (add_mem hw hw') _ (add_mem hw hw') hsum
  have hw'eq : w' = w := by
    have := congrArg (fun v => v + w) hww
    simp only [zero_add] at this
    rw [← this]
    calc w' = w' + (w + w) := by rw [h2, add_zero]
      _ = w + w' + w := by abel
  refine ⟨w, (hW w hw).1, (hW w hw).2, ?_⟩
  rw [N_apply, hw'eq]

end TateComplex

/-- An equivariant graded cochain map between Tate complexes. -/
structure TateHom {k V V' : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] (C : TateComplex k V) (C' : TateComplex k V') where
  /-- the underlying linear map -/
  f : V →ₗ[k] V'
  π_f : ∀ i x, C'.π i (f x) = f (C.π i x)
  d_f : ∀ x, C'.d (f x) = f (C.d x)
  T_f : ∀ x, C'.T (f x) = f (C.T x)

namespace TateHom

variable {k V V' : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']
variable {C : TateComplex k V} {C' : TateComplex k V'} (φ : TateHom C C')

/-- `φ` is an ordinary quasi-isomorphism: it induces injections and surjections
`Hⁱ(C) → Hⁱ(C')` in every degree. -/
def IsQuasiIso : Prop :=
  (∀ i x, C.π i x = x → C.d x = 0 → ∀ y', C'.π (i - 1) y' = y' → C'.d y' = φ.f x →
      ∃ y, C.π (i - 1) y = y ∧ C.d y = x) ∧
  (∀ i x', C'.π i x' = x' → C'.d x' = 0 →
      ∃ x y', C.π i x = x ∧ C.d x = 0 ∧ C'.π (i - 1) y' = y' ∧ x' = φ.f x + C'.d y')

theorem δ_f (x : V) : C'.δ (φ.f x) = φ.f (C.δ x) := by
  simp [TateComplex.δ_apply, φ.d_f, φ.T_f]

theorem f_mem_Fil {s : ℤ} {x : V} (hx : x ∈ C.Fil s) : φ.f x ∈ C'.Fil s := by
  intro i hi
  rw [φ.π_f, hx i hi, map_zero]

variable [CharP k 2]

/-- The mapping cone of `φ`: degree `i` is `C'ⁱ ⊕ Cⁱ⁺¹`, with
`d(a, b) = (d a + φ b, d b)` (signs are irrelevant in characteristic two). -/
def cone : TateComplex k (V' × V) where
  lo := min C'.lo (C.lo - 1)
  hi := max C'.hi (C.hi - 1)
  π i := LinearMap.prodMap (C'.π i) (C.π (i + 1))
  d := LinearMap.prod (C'.d ∘ₗ LinearMap.fst k V' V + φ.f ∘ₗ LinearMap.snd k V' V)
    (C.d ∘ₗ LinearMap.snd k V' V)
  T := LinearMap.prodMap C'.T C.T
  π_π := by
    intro i j x
    by_cases h : i = j
    · subst h; ext <;> simp [GradedComplex.π_self]
    · have h' : i + 1 ≠ j + 1 := by omega
      ext <;> simp [C'.π_ne h, C.π_ne h', h]
  π_out := by
    intro i hi x
    ext
    · exact C'.π_out i (by rcases hi with h | h <;> [left; right] <;> omega) _
    · exact C.π_out (i + 1) (by rcases hi with h | h <;> [left; right] <;> omega) _
  sum_π := by
    intro x
    ext
    · simp only [Prod.fst_sum, LinearMap.prodMap_apply]
      apply C'.sum_π_of_out
      intro i hi
      apply C'.π_out
      simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      omega
    · simp only [Prod.snd_sum, LinearMap.prodMap_apply]
      have hmap := Finset.sum_map (Icc (min C'.lo (C.lo - 1)) (max C'.hi (C.hi - 1)))
        (addRightEmbedding 1) (fun j => C.π j x.2)
      simp only [addRightEmbedding_apply] at hmap
      rw [← hmap]
      apply C.sum_π_of_out
      intro j hj
      rw [Finset.map_add_right_Icc] at hj
      apply C.π_out
      simp only [Finset.mem_Icc, not_and_or, not_le] at hj
      omega
  d_d := by
    intro x
    have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V')
    ext
    · simp [C'.d_d, φ.d_f, h2]
    · simp [C.d_d]
  π_d := by
    intro i x
    ext
    · simp [C'.π_d, φ.π_f]
    · simp [C.π_d]
  T_T := by intro x; ext <;> simp [C'.T_T, C.T_T]
  π_T := by intro i x; ext <;> simp [C'.π_T, C.π_T]
  d_T := by intro x; ext <;> simp [C'.d_T, C.d_T, φ.T_f]

theorem cone_π (i : ℤ) (a : V') (b : V) : φ.cone.π i (a, b) = (C'.π i a, C.π (i + 1) b) := rfl

theorem cone_d (a : V') (b : V) : φ.cone.d (a, b) = (C'.d a + φ.f b, C.d b) := rfl

theorem cone_T (a : V') (b : V) : φ.cone.T (a, b) = (C'.T a, C.T b) := rfl

theorem cone_δ (a : V') (b : V) : φ.cone.δ (a, b) = (C'.δ a + φ.f b, C.δ b) := by
  rw [TateComplex.δ_apply, cone_d, cone_T]
  ext
  · simp only [Prod.fst_add, TateComplex.δ_apply]; abel
  · simp only [Prod.snd_add, TateComplex.δ_apply]

/-- The cone of a quasi-isomorphism is acyclic in every degree. -/
theorem cone_acyclic (hqi : φ.IsQuasiIso) (i : ℤ) : φ.cone.CohomVanishes i := by
  have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V')
  rintro ⟨a, b⟩ hπ hd
  simp only [cone_π, cone_d, Prod.mk.injEq, Prod.mk_eq_zero] at hπ hd
  obtain ⟨ha, hb⟩ := hπ
  obtain ⟨hda, hdb⟩ := hd
  -- `b` is a cocycle in degree `i + 1` whose image is the coboundary of `a`
  have hfb : C'.d a = φ.f b := by
    have := congrArg (· + φ.f b) hda
    simpa [add_assoc, h2] using this
  obtain ⟨c, hc, hdc⟩ := hqi.1 (i + 1) b hb hdb a (by rw [add_sub_cancel_right]; exact ha) hfb
  rw [add_sub_cancel_right] at hc
  have hcyc : C'.d (a + φ.f c) = 0 := by
    rw [map_add, φ.d_f, hdc]; exact hda
  obtain ⟨e, h, he, hde, hh, hsplit⟩ :=
    hqi.2 i (a + φ.f c) (by rw [map_add, ha, φ.π_f, hc]) hcyc
  refine ⟨(h, c + e), ?_, ?_⟩
  · rw [cone_π, sub_add_cancel, map_add, hc, he, hh]
  · rw [cone_d]
    have hd2 : C.d (c + e) = b := by rw [map_add, hdc, hde, add_zero]
    have hd1 : C'.d h + φ.f (c + e) = a := by
      have := congrArg (· + φ.f c) hsplit
      simp only at this
      rw [add_assoc, h2, add_zero] at this
      rw [map_add, this]; abel
    rw [hd1, hd2]

/-- **Lemma 2.1(2), injectivity** (paper ll. 172–175): an equivariant
quasi-isomorphism is injective on total Tate cohomology. -/
theorem injective_of_quasiIso (hqi : φ.IsQuasiIso) (u : V) (hu : C.δ u = 0)
    (h : V') (hh : C'.δ h = φ.f u) : ∃ w, C.δ w = u := by
  have h2 := add_self_eq_zero_of_charTwo (k := k) (V := V')
  have hcyc : φ.cone.δ (h, u) = 0 := by
    rw [cone_δ, hh, h2, hu]; rfl
  obtain ⟨⟨x, y⟩, _, hxy⟩ :=
    φ.cone.fil_exact _ (fun i _ => φ.cone_acyclic hqi i) (h, u) (φ.cone.mem_Fil_hi _) hcyc
  rw [cone_δ, Prod.mk.injEq] at hxy
  exact ⟨y, hxy.2⟩

/-- **Lemma 2.1(2), surjectivity with filtrations** (paper ll. 175–179): every
`δ`-cycle of `C'` in degrees `≤ s` is cohomologous, via a primitive in degrees
`≤ s - 1`, to the image of a `δ`-cycle of `C` in degrees `≤ s`. -/
theorem surjective_fil_of_quasiIso (hqi : φ.IsQuasiIso) (s : ℤ) (a : V')
    (ha : a ∈ C'.Fil s) (hδa : C'.δ a = 0) :
    ∃ b ∈ C.Fil s, C.δ b = 0 ∧ ∃ h ∈ C'.Fil (s - 1), a = C'.δ h + φ.f b := by
  have hmem : ((a, 0) : V' × V) ∈ φ.cone.Fil s := by
    intro i hi
    rw [cone_π, ha i hi, map_zero]; rfl
  have hcyc : φ.cone.δ (a, 0) = 0 := by
    rw [cone_δ, hδa, map_zero, map_zero, add_zero]; rfl
  obtain ⟨⟨h, b⟩, hmem', hhb⟩ :=
    φ.cone.fil_exact s (fun i _ => φ.cone_acyclic hqi i) (a, 0) hmem hcyc
  rw [cone_δ, Prod.mk.injEq] at hhb
  refine ⟨b, ?_, hhb.2, h, ?_, hhb.1.symm⟩
  · intro i hi
    have := hmem' (i - 1) (by omega)
    rw [cone_π, sub_add_cancel, Prod.mk.injEq] at this
    exact this.2
  · intro i hi
    have := hmem' i hi
    rw [cone_π, Prod.mk.injEq] at this
    exact this.1

end TateHom

end GalSinger
