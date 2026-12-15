module
public import GrowthGap.SignalMartingale

/-! A forward and reverse martingale decomposition for the displacement
under an arbitrary symmetric subwalk of the original walk. -/

@[expose] public noncomputable section
namespace BGT.Walks.Motion
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {N n : ℕ} {S : Finset G} {P : Law G}
  (F : Motion S ι N)

def centered (P : Law G) (s : G) := F.b s - P.meanVec F.b

theorem center_zero (P : Law G) : P.meanVec (F.centered P) = 0 := by
  unfold centered
  rw [Law.mean_sub,Law.mean_const,sub_self]

theorem center_second (P : Law G) : P.avg (fun s => len (F.centered P s)^2) ≤
    P.avg (fun s => F.q s^2) := (P.variance F.b).le.trans (sub_le_self _ (sq_nonneg _))

theorem center_project (P : Law G) (Q : Matrix ι ι ℝ) :
    P.avg (fun s => len (Q *ᵥ F.centered P s)^2) ≤ P.avg (fun s => len (Q *ᵥ F.b s)^2) := by
  simp only [centered,mulVec_sub,← Law.mean_mulVec]
  exact (P.variance _).le.trans (sub_le_self _ (sq_nonneg _))

theorem center_fourth (P : Law G) : P.avg (fun s => len (F.centered P s)^4) ≤
    16*P.avg (fun s => F.q s^4) := by
  have b : len (P.meanVec F.b)^4 ≤ P.avg (fun s => F.q s^4) := by
    simpa only [q,← pow_mul] using
      (pow_le_pow_left₀ (sq_nonneg _) (P.mean_len_sq F.b) 2).trans
        (P.sq_le (fun s => len (F.b s)^2))
  have a := P.mono fun s _ => len_fourth_add (F.b s) (-P.meanVec F.b)
  rw [P.mul,P.add,P.const,len_neg] at a
  unfold centered q
  simp only [sub_eq_add_neg]
  unfold q at b
  linarith only [a,b]

theorem prod_mem {w : List G} (h : ∀ s ∈ w, s ∈ S) : w.prod ∈ S^w.length := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact mul_mem_mul h.1 (ih h.2)

include F in
theorem prod_pad {w : List G} (h : ∀ s ∈ w, s ∈ S) (hn : w.length ≤ N) : w.prod ∈ S^N :=
  pow_subset_pow_right F.unit hn (prod_mem h)

theorem mean_one (sub : P.dom ⊆ S) : F.U 1 *ᵥ P.meanVec F.b = P.meanVec F.b := by
  rw [← Law.mean_mulVec]
  apply Law.mean_congr
  intro s hs
  have a := F.change (one_mem_pow F.unit) (in_power F.unit (sub hs) F.pos)
  rwa [one_mul,F.zero,sub_zero,eq_comm] at a

theorem mean_comp (sub : P.dom ⊆ S) {x y : G} {i j : ℕ}
    (hx : x ∈ S^i) (hy : y ∈ S^j) (lim : i+j ≤ N) (room : j+1 ≤ N) :
    F.U x *ᵥ F.U y *ᵥ P.meanVec F.b = F.U (x*y) *ᵥ P.meanVec F.b := by
  rw [← Law.mean_mulVec,← Law.mean_mulVec,← Law.mean_mulVec]
  apply Law.mean_congr
  intro s hs
  have xN : x ∈ S^N := pow_subset_pow_right F.unit (by omega : i ≤ N) hx
  have yN : y ∈ S^N := pow_subset_pow_right F.unit (by omega : j ≤ N) hy
  have sN := in_power F.unit (sub hs) F.pos
  have e := F.add (mem_power_le F.unit hx hy lim) sN
  rw [mul_assoc,F.add xN (mem_power_le F.unit hy (in_power F.unit (sub hs)
    (le_refl 1)) room),F.add xN yN,F.add yN sN,mulVec_add,← add_assoc] at e
  exact add_left_cancel e

theorem mean_acc (sub : P.dom ⊆ S) {x y : G} {i j : ℕ}
    (hx : x ∈ S^i) (hy : y ∈ S^j)
    {w : List G} (hw : ∀ s ∈ w, s ∈ S) (lim : i+j+w.length ≤ N) :
    F.U x *ᵥ F.accumulate (fun _ => P.meanVec F.b) y w =
      F.accumulate (fun _ => P.meanVec F.b) (x*y) w := by
  induction w generalizing j y with
  | nil => simp [accumulate]
  | cons s w ih =>
    rw [List.length_cons] at lim
    rw [List.forall_mem_cons] at hw
    rw [accumulate,accumulate,mulVec_add,F.mean_comp sub hx hy (by omega) (by omega),
      ih (mem_power hy (in_power F.unit hw.1 (le_refl 1))) hw.2 (by omega),mul_assoc]

theorem center_sum (P : Law G) {w : List G} (hw : ∀ s ∈ w, s ∈ S) (lim : w.length ≤ N) :
    F.sum (F.centered P) w = F.b w.prod - F.sum (fun _ => P.meanVec F.b) w := by
  induction w using List.reverseRecOn with
  | nil => simp [F.zero]
  | append_singleton w s ih =>
    simp only [List.length_append,List.length_singleton] at lim
    rw [List.forall_mem_append] at hw
    have hs := hw.2 s (by simp)
    rw [F.sum_last,F.sum_last,List.prod_append,List.prod_singleton,
      F.add (F.prod_pad hw.1 (by omega)) (in_power F.unit hs F.pos),
      ih hw.1 (by omega),centered,mulVec_sub]
    abel

theorem reverse_acc (sub : P.dom ⊆ S) {w : List G} (hw : ∀ s ∈ w, s ∈ S)
    (lim : 2*w.length ≤ N) :
    let m := P.meanVec F.b
    F.U w.prod *ᵥ F.sum (fun _ => m) (flipWord w) =
      F.sum (fun _ => m) w + F.U w.prod *ᵥ m - m := by
  intro m
  induction w using List.reverseRecOn with
  | nil => simp [flipWord,m,F.mean_one sub]
  | append_singleton w s ih =>
    simp only [List.length_append,List.length_singleton] at lim
    rw [List.forall_mem_append] at hw
    have hs := hw.2 s (by simp)
    have rev : ∀ t ∈ flipWord w, t ∈ S := by
      intro t ht
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
      exact F.inv _ (hw.1 _ (List.mem_reverse.mp hy))
    have r : w.prod*s ∈ S^(w.length+1) :=
      mem_power (prod_mem hw.1) (in_power F.unit hs (le_refl 1))
    have e := F.mean_acc sub r (in_power F.unit (F.inv _ hs) (le_refl 1)) rev
      (by simp only [flipWord,List.length_map,List.length_reverse]; omega)
    rw [mul_inv_cancel_right] at e
    have a : F.U (w.prod*s) *ᵥ F.accumulate (fun _ => m) s⁻¹ (flipWord w) =
        F.U w.prod *ᵥ F.sum (fun _ => m) (flipWord w) := by
      rw [e,sum,F.mean_acc sub (prod_mem hw.1) (one_mem_pow F.unit (n := 0)) rev
        (by simp only [flipWord,List.length_map,List.length_reverse]; omega),mul_one]
    rw [show flipWord (w++[s]) = s⁻¹ :: flipWord w by simp [flipWord],List.prod_append,
      List.prod_singleton,sum,accumulate,one_mul,mulVec_add,F.mean_one sub,
      a,ih hw.1 (by omega),F.sum_last]
    abel

theorem reversal (sub : P.dom ⊆ S) {w : List G} (hw : ∀ s ∈ w, s ∈ S)
    (lim : 2*w.length ≤ N) :
    let m := P.meanVec F.b
    let Z := F.sum (F.centered P)
    F.b w.prod + F.b w.prod =
      (Z w - F.U w.prod *ᵥ Z (flipWord w)) + (m - F.U w.prod *ᵥ m) := by
  have rev : ∀ t ∈ flipWord w, t ∈ S := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    exact F.inv _ (hw _ (List.mem_reverse.mp hy))
  have e := F.change (F.prod_pad hw (by omega)) (inv_power F.inv (F.prod_pad hw (by omega)))
  rw [mul_inv_cancel,F.zero,zero_sub] at e
  dsimp only
  rw [F.center_sum P hw (by omega),F.center_sum P rev
    (by simp only [flipWord,List.length_map,List.length_reverse]; omega),
    flip_prod,mulVec_sub,← e,F.reverse_acc sub hw lim]
  abel

end BGT.Walks.Motion
