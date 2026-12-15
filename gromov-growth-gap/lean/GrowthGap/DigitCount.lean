module
public import GrowthGap.DigitBasis
public import Mathlib.Tactic.Linarith

/-! Compare the count from the first different digit to the number
of available coordinate vectors, without using long words in G. -/

@[expose] public noncomputable section
namespace BGT.Digits
open Submodule Finset Classical
open scoped Pointwise

variable {A : Type} [AddCommGroup A] {n m k l b : ℕ} {F : Fin n → A} {x y : A}

theorem Box.add (h : Box F k x) (t : Box F l y) : Box F (k+l) (x+y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := t
  exact ⟨fun i => a i + b i,
    fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha i) (hb i)),
    by simp only [combo,add_smul,sum_add_distrib]⟩

theorem Box.smul (h : Box F k x) {a : ℤ} (ha : a.natAbs ≤ l) : Box F (l*k) (a • x) := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨fun i => a*c i,fun i => ?_,by simp only [combo,mul_smul,smul_sum]⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ha (hc i)

theorem Box.sum {ι : Type} {s : Finset ι} {X : ι → A} {b : ι → ℕ}
    (h : ∀ i, Box F (b i) (X i)) : Box F (∑ i ∈ s, b i) (∑ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => by simp,by simp [combo]⟩
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem two_sum (m : ℕ) : ∑ i : Fin m, 2^i.val ≤ 2^m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^i)]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem box_encode {X : Fin m → A} (h : ∀ i, Box F (2^i.val) (X i))
    (u : Fin m → Fin (2^b)) : Box F (2^(b+m)) (encode X (2^b) u) := by
  have t := Box.sum (s := univ) (fun i => (h i).smul
    (a := ((u i).val : ℤ)) (l := 2^b) (by omega))
  obtain ⟨a,ha,eq⟩ := t
  refine ⟨a,fun i => (ha i).trans ?_,eq⟩
  rw [← mul_sum,pow_add]
  exact Nat.mul_le_mul_left _ (two_sum m)

theorem box_bound {ι : Type} [Finite ι] {X : ι → A} (inj : Function.Injective X)
    (h : ∀ i, Box F (2^k) (X i)) : Nat.card ι ≤ (2^(k+2))^n := by
  unfold Box at h
  choose a size eq using h
  let f : ι → Fin n → Fin (2^(k+2)) := fun i j =>
    ⟨(a i j + ((2^k : ℕ) : ℤ)).toNat,by
      have := size i j
      rw [pow_add]
      have : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
      omega⟩
  have good : Function.Injective f := by
    intro i j e
    apply inj
    rw [← eq,← eq j]
    congr 1
    funext l
    have le := size i l
    have le' := size j l
    have same := congrArg Fin.val (congrFun e l)
    change (a i l + ((2^k : ℕ) : ℤ)).toNat = (a j l + ((2^k : ℕ) : ℤ)).toNat at same
    omega
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective f good

theorem no_code {X : Fin (m+1) → A} (h : ∀ i, Box F (2^i.val) (X i))
    (le : n ≤ m) (large : m*(m+3) < b) : ¬ Function.Injective (encode X (2^b)) := by
  intro inj
  have a := box_bound inj (box_encode h)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,← pow_mul,← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at a
  have high := a.trans (Nat.mul_le_mul_left _ le)
  nlinarith

theorem chain_ends {S : ℕ → Set A} (fin : ∀ k, (S k).Finite)
    (down : Antitone fun k => span ℤ (S k))
    (step : ∀ p : ℕ, p.Prime → ∀ k, span ℤ (S (k+1)) ≤ (p : ℤ)^(b+1) • span ℤ (S k))
    (box : ∀ i ≤ m, ∀ x ∈ S i, Box F (2^i) x) (le : n ≤ m)
    (large : m*(m+3) < b+1) : span ℤ (S (m+1)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  rw [Submodule.mem_bot]
  by_contra ne
  obtain ⟨p,hp,d⟩ := order_prime ne
  obtain ⟨X,mem,inj⟩ := chain_code fin down hp (step p hp) hy d
  exact no_code (fun i => box i.val (Nat.le_of_lt_succ i.isLt) _ (mem i)) le large inj

end BGT.Digits
