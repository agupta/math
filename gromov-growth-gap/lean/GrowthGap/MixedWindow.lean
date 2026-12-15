module
public import GrowthGap.MixedSolver

/-! Continuity and finite propagation for the regularized solution. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {X G ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Law G}

namespace Moves
variable (U : Moves P ι)

def withLaw (Q : Law G) : Moves Q ι := ⟨U.act⟩

theorem solve_cont [TopologicalSpace X] {L : X → Law G} (p : Law.Family L)
    (v : ι → ℝ) (c : ℝ) (n : ℕ) :
    Continuous (fun x => (U.withLaw (L x)).solve v c n) := by
  induction n with
  | zero => simp only [solve]; exact continuous_const
  | succ n ih =>
    simp only [solve]
    exact Continuous.const_smul (continuous_const.add (Continuous.const_smul
      (p.mean fun s => shift_cont ih (U.act s)) (2*c))) (1+2*c)⁻¹

theorem jump_cont [TopologicalSpace X] {f : X → ι → ℝ} (p : Continuous f) (s : G) :
    Continuous (fun x => U.jump (f x) s) := (shift_cont p (U.act s)).sub p

theorem energy_cont [TopologicalSpace X] {L : X → Law G} (p : Law.Family L)
    {f : X → ι → ℝ} (q : Continuous f) :
    Continuous (fun x => (U.withLaw (L x)).en (f x)) :=
  p _ fun s => (len_cont (U.jump_cont q s)).pow 2

end Moves

variable [Group G] [DecidableEq G] {r : ℕ}
namespace Window
variable (W : Window P ι r)

def reweight (Q : Law G) (eq : Q.dom = P.dom) : Window Q ι r where
  toMoves := W.toMoves.withLaw Q
  pos := W.pos
  unit := eq.symm ▸ W.unit
  inv := by rw [eq]; exact W.inv
  loc := W.loc
  inj := W.inj
  center := W.center
  center_eq := W.center_eq
  exact_move := by rw [eq]; exact W.exact_move

theorem transfer_support {n : ℕ} (hn : n ≤ r) {f : ι → ℝ} (h : W.Supported n f) :
    W.Supported (n+1) (W.transfer f) := by
  intro i hi
  by_contra out
  apply hi
  change P.avg (fun s => W.move s f i) = 0
  rw [← P.const 0]
  apply P.congr
  intro s hs
  rw [Moves.move,Local.Paths.shift_apply]
  by_contra a
  have b := h _ a
  have p := W.pos
  have e := W.exact_move s (W.letter hs (by omega)) _ (W.larger h (by omega) _ a)
  rw [Equiv.apply_symm_apply] at e
  apply out
  rw [e,pow_succ']
  exact mul_mem_mul hs b

theorem solve_support {n k : ℕ} {v : ι → ℝ} (h : W.Supported k v)
    (c : ℝ) (hn : k+n ≤ r) : W.Supported (k+n) (W.solve v c n) := by
  induction n with
  | zero => simp [Moves.solve,Supported]
  | succ n ih =>
    rw [Moves.solve]
    intro i hi
    by_cases b : v i = 0
    · exact W.transfer_support (by omega) (ih (by omega)) i
        (fun e => hi (by simp [e,b]))
    exact W.larger h (by omega) i b

theorem solve_on {n k : ℕ} {v : ι → ℝ} (h : W.Supported k v)
    (eq : Q.dom = P.dom) (c : ℝ) (hn : k+n ≤ r) :
    W.Supported r ((W.toMoves.withLaw Q).solve v c n) := by
  let W' := W.reweight Q eq
  have h' : W'.Supported k v := by
    intro i ne
    rw [eq]
    exact h i ne
  intro i hi
  rw [← eq]
  exact W'.larger (W'.solve_support h' c hn) hn i hi

theorem word_bound {n : ℕ} (hn : n ≤ 4*r) {v : ι → ℝ} (h : W.Supported r v)
    {T : Finset G} (sub : T ⊆ P.dom) {a : ℝ}
    (t : ∀ s ∈ T, len (W.jump v s) ≤ a) {x : G} (hx : x ∈ T^n) :
    len (W.jump v x) ≤ (n:ℝ)*a := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at hx
    simp [Moves.jump,hx,W.on_center h]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,s,hs,rfl⟩ := mem_mul.mp hx
    have e : W.jump v (y*s) = W.jump v y + W.move y (W.jump v s) := by
      have py : y ∈ P.dom^(4*r) := pow_subset_pow_right W.unit (by omega : n ≤ 4*r)
        (pow_subset_pow_left sub hy)
      rw [Moves.jump,W.compose h py (W.letter (sub hs) (by omega)),Moves.jump,Moves.jump,
        Moves.move,Moves.move,Moves.move,Moves.move,mulVec_sub]
      abel
    rw [e,Nat.cast_succ,add_mul,one_mul]
    exact (len_add _ _).trans (add_le_add (ih (by omega) hy)
      ((W.move_len _ _).le.trans (t _ hs)))

end Window
end BGT.Walks
