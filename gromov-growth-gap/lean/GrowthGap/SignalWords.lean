module
public import GrowthGap.SignalPair

/-! Path laws, reversal and the forward martingale transform. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {N n : ℕ} {S : Finset G}

namespace Law
variable (P : Law G)

/-- Written in multiplication order. -/
def words : ℕ → Law (List G)
  | 0 => point []
  | n+1 => P.bind fun s => (words n).push (List.cons s)

omit [Group G] in
@[simp] theorem words_zero (f : List G → ℝ) : (P.words 0).avg f = f [] := rfl

omit [Group G] in
theorem words_head (n : ℕ) (f : List G → ℝ) :
    (P.words (n+1)).avg f = P.avg (fun s => (P.words n).avg (fun w => f (s::w))) := rfl

omit [Group G] in
theorem words_last (n : ℕ) (f : List G → ℝ) :
    (P.words (n+1)).avg f = (P.words n).avg (fun w => P.avg (fun s => f (w++[s]))) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [P.words_head,P.words_head]
    exact P.congr fun s _ => ih (fun w => f (s::w))

omit [Group G] in
theorem words_dom {w : List G} :
    w ∈ (P.words n).dom ↔ w.length = n ∧ ∀ s ∈ w, s ∈ P.dom := by
  induction n generalizing w with
  | zero => simp [words,point]; rintro rfl; simp
  | succ n ih =>
    simp only [words,bind,push,point,mem_biUnion,mem_singleton]
    constructor
    · rintro ⟨s,hs,u,hu,rfl⟩
      have ⟨l,h⟩ := ih.mp hu
      simpa [l,hs] using h
    intro h
    cases w with
    | nil => simp at h
    | cons s u =>
      simp only [List.length_cons,Nat.succ.injEq,List.forall_mem_cons] at h
      exact ⟨s,h.2.1,u,ih.mpr ⟨h.1,h.2.2⟩,rfl⟩

theorem words_prod (n : ℕ) (f : G → ℝ) :
    (P.words n).avg (fun w => f w.prod) = (P.walk n).avg f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [P.words_head,P.walk_succ]
    exact P.congr fun s _ => ih (fun x => f (s*x))

theorem prod_mem {w : List G} (h : w ∈ (P.words n).dom) : w.prod ∈ P.dom^n := by
  induction n generalizing w with
  | zero =>
    have e : w = [] := by simpa [words,point] using h
    simp [e]
  | succ n ih =>
    cases w with
    | nil => simp [words_dom] at h
    | cons s w =>
      rw [P.words_dom,List.length_cons,Nat.succ.injEq,List.forall_mem_cons] at h
      rw [List.prod_cons,pow_succ']
      exact mul_mem_mul h.2.1 (ih (P.words_dom.mpr ⟨h.1,h.2.2⟩))

def flipWord (w : List G) : List G := w.reverse.map Inv.inv

omit [DecidableEq G] in
theorem flip_cons (s : G) (w : List G) : flipWord (s::w) = flipWord w ++ [s⁻¹] := by
  simp [flipWord]

omit [DecidableEq G] in
theorem flip_prod (w : List G) : (flipWord w).prod = w.prod⁻¹ := by
  induction w with
  | nil => simp [flipWord]
  | cons s w ih =>
    rw [flip_cons,List.prod_append,ih,List.prod_singleton,List.prod_cons,_root_.mul_inv_rev]

theorem words_flip (sym : P.Symm) (n : ℕ) (f : List G → ℝ) :
    (P.words n).avg (fun w => f (flipWord w)) = (P.words n).avg f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [P.words_head,P.words_last n f,(P.words n).interchange P]
    simp only [flip_cons]
    rw [← sym (fun s => (P.words n).avg fun w => f (w++[s]))]
    exact P.congr fun s _ => ih (fun w => f (w++[s⁻¹]))

end Law

namespace Motion
variable (F : Motion S ι N) (B : G → ι → ℝ)

/-- The prefix is retained so that no composition hypothesis is used in
the estimates for general transformed increments. -/
def accumulate : G → List G → ι → ℝ
  | _, [] => 0
  | x, s::w => F.U x *ᵥ B s + accumulate (x*s) w

def sum (w : List G) := F.accumulate B 1 w

theorem accumulate_append (x : G) (w v : List G) :
    F.accumulate B x (w++v) =
      F.accumulate B x w + F.accumulate B (x*w.prod) v := by
  induction w generalizing x with
  | nil => simp [accumulate]
  | cons s w ih =>
    rw [List.cons_append,accumulate,accumulate,ih,List.prod_cons,mul_assoc,add_assoc]

theorem sum_append (w v : List G) :
    F.sum B (w++v) = F.sum B w + F.accumulate B w.prod v := by
  rw [sum,F.accumulate_append,one_mul,sum]

@[simp] theorem sum_nil : F.sum B [] = 0 := rfl

theorem sum_last (w : List G) (s : G) :
    F.sum B (w++[s]) = F.sum B w + F.U w.prod *ᵥ B s := by
  rw [F.sum_append,accumulate,accumulate,add_zero]

end Motion
end BGT.Walks
