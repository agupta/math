module
public import GrowthGap.SignalReverse

/-! Markov type estimates for finite windows, including fourth moments. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {N n : ℕ} {S : Finset G} {P : Law G}

omit [DecidableEq ι] in
theorem double_second {b v w x y : ι → ℝ} (eq : b+b = (v-w)+(x-y)) :
    len b^2 ≤ len v^2+len w^2+(len x^2+len y^2) := by
  have a := len_second_add (v-w) (x-y)
  rw [← eq,← two_smul ℝ,len_scale _ (by norm_num)] at a
  have e := len_second_add v (-w)
  have f := len_second_add x (-y)
  rw [← sub_eq_add_neg,len_neg] at e f
  linarith only [a,e,f]

omit [DecidableEq ι] in
theorem double_fourth {b v w x y : ι → ℝ} (eq : b+b = (v-w)+(x-y)) :
    len b^4 ≤ 4*(len v^4+len w^4+(len x^4+len y^4)) := by
  have a := len_fourth_add (v-w) (x-y)
  rw [← eq,← two_smul ℝ,len_scale _ (by norm_num)] at a
  have e := len_fourth_add v (-w)
  have f := len_fourth_add x (-y)
  rw [← sub_eq_add_neg,len_neg] at e f
  linarith only [a,e,f]

omit [DecidableEq ι] in
theorem Law.mean_fourth {X : Type} (R : Law X) (f : X → ι → ℝ) :
    len (R.meanVec f)^4 ≤ R.avg (fun s => len (f s)^4) := by
  simpa only [← pow_mul] using
    (pow_le_pow_left₀ (sq_nonneg _) (R.mean_len_sq f) 2).trans (R.sq_le (fun s => len (f s)^2))

namespace Motion
variable (F : Motion S ι N) (sym : P.Symm) (sub : P.dom ⊆ S)
include sub

theorem rev_path (hn : 2*n ≤ N) {w : List G} (hw : w ∈ (P.words n).dom) :
    let m := P.meanVec F.b
    let Z := F.sum (F.centered P)
    F.b w.prod + F.b w.prod =
      (Z w - F.U w.prod *ᵥ Z (flipWord w)) + (m - F.U w.prod *ᵥ m) := by
  obtain ⟨len,mem⟩ := P.words_dom.mp hw
  exact F.reversal sub (fun s hs => sub (mem s hs)) (by omega)

include sym

theorem walk_second (hn : 2*n ≤ N) :
    (P.walk n).avg (fun x => F.q x ^ 2) ≤ 4*n*P.avg (fun x => F.q x ^ 2) := by
  by_cases a : n = 0
  · simp [a,q,F.zero]


  have b := (P.words n).mono fun w hw => double_second (F.rev_path sub hn hw)
  simp only [F.isometry,Law.add,Law.const] at b
  rw [P.words_flip sym n (fun w => len (F.sum (F.centered P) w)^2),
    F.sum_second (F.center_zero P)] at b
  rw [← P.words_prod]
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero a
  have e := (P.mean_len_sq F.b).trans (le_mul_of_one_le_left
    (P.ge (fun _ _ => sq_nonneg _)) np)
  have g := F.center_second P
  unfold q at g ⊢
  exact b.trans (by
    linarith only [e,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg n)])

theorem walk_fourth (hn : 2*n ≤ N) :
    (P.walk n).avg (fun x => F.q x ^ 4) ≤ 40*(n:ℝ)^2*P.avg (fun x => F.q x ^ 2)^2 +
      264*n*P.avg (fun x => F.q x ^ 4) := by
  by_cases a : n = 0
  · simp [a,q,F.zero]
  have b := (P.words n).mono fun w hw => double_fourth (F.rev_path sub hn hw)
  simp only [F.isometry,Law.mul,Law.add,Law.const] at b
  rw [P.words_flip sym n (fun w => len (F.sum (F.centered P) w)^4)] at b
  rw [← P.words_prod]
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero a
  have four : ∀ x : ι → ℝ, 0 ≤ len x^4 := fun _ => by positivity
  have e := (P.mean_fourth F.b).trans (le_mul_of_one_le_left (P.ge (fun _ _ => four _)) np)
  have c := F.sum_fourth (F.center_zero P) n
  have t := pow_le_pow_left₀ (P.ge fun _ _ => sq_nonneg _) (F.center_second P) 2
  have s := F.center_fourth P
  unfold q at t s ⊢
  linarith only [b,c,e,mul_le_mul_of_nonneg_left t (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left s (Nat.cast_nonneg n)]

end Motion
end BGT.Walks
