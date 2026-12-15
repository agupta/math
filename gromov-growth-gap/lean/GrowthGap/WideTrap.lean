module
public import GrowthGap.WidePad

/-! A contained run of conjugate products gives one almost invariant
averaging set. The additive step in each radius pays for all the
boundary tests within a single good dilation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
  {D n b p m j k : ℕ}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

theorem pad_moves (s : Alphabet S) (t : Alphabet T) (h : Scale n D)
    (lo : beginPad D ≤ p) (cap : p+60 ≤ strip D)
    (hold : Holds S (spin S T (b+p+60)) D) :
    ∀ g ∈ T, ∀ m ≤ slabRate n^1200, g^m ∈ padSet S T b p ∧
      ∀ x ∈ (padSet S T b p)^60, ∀ y ∈ padSet S T b p,
        x⁻¹*g^m*x*y ∈ padSet S T b (p+stride D) := by
  intro g hg m hm
  have step : slabRate n^1200 ≤ D := (Nat.pow_le_pow_right (by have := h.rate_two; omega : 0 < slabRate n) (by decide : 1200 ≤ 1201)).trans h.rate_bound
  have r : m ≤ p := hm.trans (step.trans ((h.pow (by decide : 0 < 110004)).trans
    (lo)))
  constructor
  · have a : g^m ∈ (spin S T (b+p))^m := by
      simpa only [one_mul] using repeated (show g ∈ (spin S T (b+p))^1 by
        rw [pow_one]; exact spin_base s hg) m
    apply slab_base s t le_rfl r
    exact mem_mul.mpr ⟨_,a,1,one_mem_pow s.unit,mul_one _⟩
  intro x hx y hy
  have lim := h.stride_room
  have md : m ≤ D := hm.trans step
  rw [show padSet S T b (p+stride D) = slab S T (b+p+stride D) 1 (p+stride D) by
    unfold padSet; rw [add_assoc b]]
  exact slab_move s t hold
    (h.hide_pad (by omega : p ≤ strip D)) (by omega : m+2*(4*wideHigh D+60) ≤ stride D)
    (by omega) hg hx hy

theorem local_trap (t : Alphabet T) (two : 2 ≤ k)
    (A : ℕ → Finset G) (alpha : ∀ i, Alphabet (A i)) (chain : Monotone A)
    (ub : ∀ i ≤ k^1201, ((A i)^200).card ≤ k*(A 0).card)
    (move : ∀ i < k^1201, ∀ g ∈ T, ∀ m ≤ k^1200, g^m ∈ A i ∧
      ∀ x ∈ (A i)^60, ∀ y ∈ A i, x⁻¹*g^m*x*y ∈ A (i+1)) :
    FiniteDown (gen T) := by
  have kp : 0 < k := by omega
  have start : 0 < (A 0).card := card_pos.mpr ⟨_,(alpha 0).unit⟩
  have last : (A (k^1201)).card ≤ k*(A 0).card :=
    (card_le_card (subset_pow (alpha _).unit (by decide : 200 ≠ 0))).trans (ub _ le_rfl)
  obtain ⟨i,hi',bd⟩ := boundary_step chain start kp last
  have vol := (ub i hi'.le).trans (Nat.mul_le_mul_left _ (card_le_card (chain (Nat.zero_le i))))
  apply Small.finite_by_nil two t (alpha i) vol bd
  exact move i hi'

theorem stepped_trap (t : Alphabet T) (two : 2 ≤ k) (p j : ℕ)
    (A : ℕ → Finset G) (alpha : ∀ i, Alphabet (A i)) (chain : Monotone A)
    (cost : k^1201*j ≤ p)
    (ub : ∀ i ≤ 2*p, ((A i)^200).card ≤ k*(A p).card)
    (move : ∀ i, p ≤ i → i ≤ 2*p → ∀ g ∈ T, ∀ m ≤ k^1200, g^m ∈ A i ∧
      ∀ x ∈ (A i)^60, ∀ y ∈ A i, x⁻¹*g^m*x*y ∈ A (i+j)) :
    FiniteDown (gen T) := by
  let f := fun i : ℕ => p+i*j
  have up (i : ℕ) (hi : i ≤ k^1201) : f i ≤ 2*p := by
    have := (Nat.mul_le_mul_right j hi).trans cost
    unfold f; omega
  have mono : Monotone f := fun _ _ haj => Nat.add_le_add_left (Nat.mul_le_mul_right _ haj) _
  apply local_trap t two (fun i => A (f i)) (fun _ => alpha _) (chain.comp mono)
  · intro i hi
    have e : f 0 = p := by simp [f]
    rw [e]
    exact ub _ (up _ hi)
  intro i hi
  rw [show f (i+1) = f i+j by unfold f; rw [Nat.succ_mul,add_assoc]]
  exact move _ (Nat.le_add_right p _) (up _ hi.le)

theorem Bounded.trap (v : Bounded S n D) (t : Alphabet T) (inc : T ⊆ S^D)
    (le : b ≤ D^110012)
    (hold : ∀ i, b ≤ i → i ≤ b+strip D → Holds S (spin S T i) D) :
    FiniteDown (gen T) := by
  let h := v.h
  let s := v.s
  obtain ⟨p,lo,hi,db⟩ := v.spread_step t inc le
  have pos : 1 ≤ p := (pow_pos h.dp _).trans_le lo
  have mono : Monotone (padSet S T b) := fun _ _ pq =>
    slab_widen s t (Nat.add_le_add_left pq _) pq
  apply stepped_trap t h.rate_two p (stride D) (padSet S T b)
    (fun _ => slab_alpha s t _ _ _) mono ((h.micro le_rfl).trans lo)
    (fun _ le => v.pad_growth t pos db le)
  intro i li ui
  have cap : i+60 ≤ strip D := (Nat.add_le_add_right ui _).trans (h.strip_pad hi)
  exact pad_moves s t h (lo.trans li) cap (hold (b+i+60) (by omega) (by omega))

theorem Bounded.escape (v : Bounded S n D) (t : Alphabet T) (inc : T ⊆ S^D)
    (le : b ≤ D^110012) (bad : ¬FiniteDown (gen T)) :
    ∃ i, b ≤ i ∧ i ≤ b+strip D ∧ ¬Holds S (spin S T i) D := by
  by_contra! h
  exact bad (v.trap t inc le h)

end BGT.Gap.Squared
