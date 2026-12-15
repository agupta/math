module
public import GrowthGap.LayerShift
public import GrowthGap.DigitCount

/-! Iterated differences using only a finite generating set. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Submodule Module LinearLength Digits
open scoped Pointwise

variable {G A : Type} [Group G] [AddCommGroup A] {m n i p d : ℕ}
  {ρ : Representation ℤ G A} {E : Set A} {T : Set G} {g : G}

def steps (ρ : Representation ℤ G A) (T : Set G) (E : Set A) : ℕ → Set A
  | 0 => E
  | k+1 => Set.image2 (fun t x => ρ t x - x) T (steps ρ T E k)

def chain (ρ : Representation ℤ G A) (T : Set G) (E : Set A) (k : ℕ) :=
  span ℤ (steps ρ T E k)

theorem steps_fin (ρ : Representation ℤ G A) (ft : T.Finite) (fe : E.Finite) (k : ℕ) :
    (steps ρ T E k).Finite := by
  induction k with
  | zero => exact fe
  | succ k ih => exact ft.image2 _ ih

theorem on_chain (ρ : Representation ℤ G A) (E : Set A) (hg : g ∈ T) :
    Shift ρ (chain ρ T E) 1 g := by
  intro k x hx
  let f := ρ g - 1
  have le : chain ρ T E k ≤ (chain ρ T E (k+1)).comap f :=
    span_le.mpr (fun z hz => subset_span (Set.mem_image2_of_mem hg hz))
  exact le hx

theorem chain_down (ρ : Representation ℤ G A) (T : Set G)
    (full : span ℤ E = ⊤) : Antitone (chain ρ T E) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero => rw [show chain ρ T E 0 = ⊤ from full]; exact le_top
  | succ k ih =>
    apply span_le.mpr
    rintro _ ⟨t,ht,x,hx,rfl⟩
    exact on_chain ρ E ht k _ (ih (subset_span hx))

theorem chain_scale (ρ : Representation ℤ G A) (full : span ℤ E = ⊤)
    {r : ℤ} (scale : ∀ t ∈ T, ∀ x, ρ t x - x ∈ r • (⊤ : Submodule ℤ A)) (k : ℕ) :
    chain ρ T E (k+1) ≤ r • chain ρ T E k := by
  induction k with
  | zero =>
    rw [show chain ρ T E 0 = ⊤ from full]
    apply span_le.mpr
    rintro _ ⟨t,ht,x,_,rfl⟩
    exact scale t ht x
  | succ k ih =>
    apply span_le.mpr
    rintro _ ⟨t,ht,x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (ih (subset_span hx))
    dsimp only
    rw [map_smul,← smul_sub]
    exact smul_mem_pointwise_smul _ _ _ (on_chain ρ E ht k _ hy)

theorem box_steps {F : Fin n → A} (box : ∀ j ≤ m, ∀ g ∈ T^j, ∀ x ∈ E, Box F 1 (ρ g x))
    (k : ℕ) : ∀ j, j+k ≤ m → ∀ g ∈ T^j, ∀ x ∈ steps ρ T E k, Box F (2^k) (ρ g x) := by
  induction k with
  | zero => exact box
  | succ k ih =>
    intro j le g hg
    rintro _ ⟨t,ht,x,hx,rfl⟩
    rw [map_sub,← mul_apply_eq_comp,← map_mul,pow_succ,mul_two]
    have gt : g*t ∈ T^(j+1) := by rw [pow_succ]; exact Set.mul_mem_mul hg ht
    exact (ih (j+1) (by omega) _ gt x hx).sub (ih j (by omega) g hg x hx)

def pool (ρ : Representation ℤ G A) (T : Set G) (E : Set A) (m : ℕ) : Set A :=
  {y | ∃ j ≤ m, ∃ g ∈ T^j, ∃ x ∈ E, ρ g x = y}

theorem pool_contains (ρ : Representation ℤ G A) (T : Set G) (E : Set A) (m : ℕ) :
    E ⊆ pool ρ T E m := by
  intro x hx
  exact ⟨0,Nat.zero_le _,1,by simp,x,hx,by rw [map_one,one_apply_eq_self]⟩

theorem chain_trivial {b : ℕ} (ft : T.Finite) (fe : E.Finite)
    (full : span ℤ E = ⊤) (small : Blocked (pool ρ T E m) m)
    (scale : ∀ p : ℕ, p.Prime → ∀ t ∈ T, ∀ x, ρ t x - x ∈ powers A p (b+1))
    (big : m*(m+3) < b+1) : chain ρ T E (m+1) = ⊥ := by
  obtain ⟨k,lt,F,h⟩ := small.basis
  have box (j : ℕ) (le : j ≤ m) (g : G) (hg : g ∈ T^j) (x : A) (hx : x ∈ E) :
      Box F 1 (ρ g x) := h _ ⟨j,le,g,hg,x,hx,rfl⟩
  apply chain_ends (F := F) (steps_fin ρ ft fe) (chain_down ρ T full)
    (fun p hp => chain_scale ρ full (scale p hp)) _ lt.le big
  intro i hi x hx
  simpa only [map_one,one_apply_eq_self] using
    box_steps box i 0 (by omega) 1 (by simp) x hx

end BGT.Layers
