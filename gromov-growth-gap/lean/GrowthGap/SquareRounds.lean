module
public import GrowthGap.SquareEntry

/-! Accounting for all alphabet changes at one scale. A successful
fixed-alphabet argument returns an alphabet whose long ball fits
inside a shorter ambient ball. Prefixing a separated word then
pays for one change, with no accumulation of radii. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T X : Finset G} {n D j : ℕ}

set_option maxRecDepth 16384
set_option exponentiation.threshold 1000000000

def Contained (S X : Finset G) (D : ℕ) : Prop := X^(hide D) ⊆ S^(4*high D)

/-- The output of a run of mixed walks. -/
def Restart (S T X : Finset G) (D : ℕ) : Prop :=
  Alphabet X ∧ X ⊆ (spin S T D)^D ∧ Contained S X D ∧
  (ShortChain (S^(width D)) (gen X) → ShortChain (S^(width D)) (gen T))

def Runs (n D : ℕ) : Prop :=
  ∀ {G : Type} [Group G] [DecidableEq G] {S T : Finset G}, Ready S n D → Entry S T n D →
    ∃ X : Finset G, Restart S T X D

namespace Scale
variable (h : Scale n D)
include h

theorem suffix_size : D*code D ≤ (restart D)^28 := by
  rw [code,← pow_succ',restart,← pow_mul]
  exact Nat.pow_le_pow_right h.dp (by decide)

theorem code_size : (restart D)^24 + 4*high D ≤ code D := by
  rw [restart,← pow_mul,high,code]
  have b := Nat.pow_le_pow_right h.dp (by decide : 200001 ≤ 16000*24)
  apply le_trans (b := 5*D^(16000*24)) (by omega)
  refine (Nat.mul_le_mul_right _ (by have := h.dlarge; omega : 5 ≤ D)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right h.dp (by decide)

theorem short_spin : 2*D+seed n^3 ≤ restart D := by
  have b := h.sd (by decide : 3 ≤ 1000)
  exact (show 2*D+seed n^3 ≤ D*3 by omega).trans
    ((Nat.mul_le_mul_left _ (by have := h.dlarge; omega : 3 ≤ D)).trans
      ((sq _).symm.le.trans (Nat.pow_le_pow_right h.dp (by decide))))

end Scale

theorem Entry.pack (e : Entry S T n D) (v : Small S n D) (r : Restart S T X D) :
    D*(X^(code D)).card ≤ (S^(code D)).card := by
  obtain ⟨ta,sh,cont,_⟩ := r
  have h := v.h
  obtain ⟨q,⟨f,len,sep⟩,quiet⟩ := e.sep
  let L := restart D
  let B := spin S T D
  have sub : B ⊆ S^L := (spin_sub v.s e.sub D).trans
    (pow_subset_pow_right v.s.unit h.short_spin)
  have tail : X^(code D) ⊆ B^(L^28) :=
    flatten_le (spin_alpha v.s e.alpha _).unit sh h.suffix_size
  let A := (univ : Finset (Fin L)) ×ˢ (X^(code D))
  let F := fun w : Fin L × G => f w.1 * w.2
  have inj : Set.InjOn F A := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    change f i*x = f j*y at eq
    obtain rfl := sep B sub quiet i j x (tail (mem_product.mp hx).2) y
      (tail (mem_product.mp hy).2) eq
    exact Prod.ext rfl (mul_left_cancel eq)
  have inc : A.image F ⊆ S^(code D) := by
    intro w hw
    obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp hw
    have a : x ∈ X^(hide D) := ta.pad (mem_product.mp hx).2 (Nat.pow_le_pow_right h.dp
      (by decide))
    exact mem_power_le v.s.unit (len i) (cont a) h.code_size
  have cap := card_le_card inc
  rw [card_image_of_injOn inj] at cap
  simp only [A,card_product,card_univ,Fintype.card_fin] at cap
  exact (Nat.mul_le_mul_right _ h.restart_le).trans cap

theorem chain_or_code (ih : Safe (child n)) (runs : Runs n D) (j : ℕ) (v : Small S n D) :
    ShortChain (S^(width D)) (gen S) ∨ D^j ≤ (S^(code D)).card := by
  induction j generalizing S with
  | zero =>
    right
    rw [pow_zero]
    exact card_pos.mpr ⟨_,one_mem_pow v.s.unit⟩
  | succ j rec =>
    obtain ⟨A,sub,eq,a⟩ := v.trimmed
    have up (c : ShortChain (A^(width D)) (gen A)) : ShortChain (S^(width D)) (gen S) := by
      rw [← eq]
      exact c.mono (pow_subset_pow_left sub)
    obtain c|⟨T,e⟩ := a.enter ih
    · exact Or.inl (up c)
    obtain ⟨X,r⟩ := runs a e
    have ⟨ta,_,cont,li⟩ := r
    have next := a.reset le_rfl cont ta
    rcases rec next with c|b
    · exact Or.inl (up (e.lift (li (a.reset_chain le_rfl cont c))))
    right
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ b).trans ((e.pack a.toSmall r).trans
      (card_le_card (pow_subset_pow_left sub)))

theorem Small.chain (v : Small S n D) (ih : Safe (child n)) (runs : Runs n D) :
    ShortChain (S^(width D)) (gen S) :=
  (chain_or_code ih runs n v).resolve_right (fun b =>
    (v.at_power (by decide : 400000 ≤ 1000000000)).not_ge (v.enough.trans b))

/-- The recursive order estimate has no group restrictions, so it
can be applied to quotient groups and to their subgroup metrics. -/
theorem safe_of_runs (runs : ∀ n D, Scale n D → Safe (child n) → Runs n D) (n : ℕ) : Safe n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 10^40
    · exact safe_small small
    have h : Scale n (base n) := ⟨le_of_not_gt small,rfl⟩
    have prev : Safe (child n) := @ih _ h.child_lt
    intro s cap orders
    have v : Small _ n (base n) := ⟨h,s,cap⟩
    exact (v.chain prev (runs _ _ h prev)).diameter s orders (by positivity) h.budget cap

end BGT.Gap.Squared
