module
public import GrowthGap.ForestLift

/-! A balanced tree of kernels. Only the leaf case uses Schreier
generators. At a fork we pass commutators to both recursive calls. -/

@[expose] public noncomputable section
namespace BGT.Forest
open Finset Subgroup Gap
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {m W D r a h : ℕ} {A B P J K N H : Subgroup G} {p : Subgroup G → Prop}

theorem Tree.short_of (t : Tree G p h K) (v : Room S m W) (mr : m ≤ r)
    (leaf : ∀ {K}, p K → Node S r K) (le : r*8^h ≤ W) : Node S (r*8^h) K := by
  induction t with
  | leaf q _ => rw [pow_zero,mul_one]; exact leaf q
  | @fork h J K _ _ left right =>
    have size : r*8^(h+1) = r*8^h*8 := by rw [pow_succ,mul_assoc]
    have b : r*8^h ≤ W := by omega
    have l := mr.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 8)) :
      r ≤ r*8^h)
    exact v.bracket (left b) (right b) (by omega) le

theorem Tree.short (t : Tree G (fun K => Admissible K D) h K) (v : Room S m W)
    (mr : m ≤ r) (lo : 2*D+1 ≤ r) (le : r*8^h ≤ W) : Node S (r*8^h) K :=
  t.short_of v mr (fun q => v.leaf q lo) le

def Fits (W D a h : ℕ) := 8*a*8^h*(2*D+1) ≤ W

theorem Fits.room (b : Fits W D a h) : 8*a ≤ W :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 8)) : 8*a ≤ 8*a*8^h).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 2*D+1)).trans b)

theorem Fits.right (b : Fits W D a (h+1)) : Fits W D (8*a) h := by
  unfold Fits at *
  rw [pow_succ] at b
  convert b using 1
  ring

theorem Fits.left (b : Fits W D a (h+1)) : Fits W D a h := by
  apply le_trans _ b.right
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

variable {f : Subgroup G → Prop}

theorem Tree.lift (t : Tree G p h N) (v : Room S m W) (mr : m ≤ r)
    (leaf : ∀ {K}, p K → Node S r K) (inside : A ≤ H)
    (cross : ∀ {A P K a}, p K → A ≤ H → r ≤ a → Fits W D a 0 → Node S a A → Node S W P →
      f (⁅A,K⁆ ⊔ P) → f (A ⊔ P))
    (large : r*8^h ≤ a) (fit : Fits W D a h)
    (u : Node S a A) (z : Node S W P)
    (d : Builder S W f) (built : f (⁅A,N⁆ ⊔ P)) : f (A ⊔ P) := by
  induction t generalizing a A P with
  | leaf q _ =>
    rw [pow_zero,mul_one] at large
    exact cross q inside large fit u z built
  | @fork h J K l t left right =>
    letI := l.normal
    letI := t.normal
    letI := u.norm
    have w := fit.room
    have sm : r*8^h ≤ a := by rw [pow_succ,← mul_assoc] at large; omega
    have ma : m ≤ a := (mr.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans sm
    have leftNode := l.short_of v mr leaf (sm.trans (by omega))
    have rightNode := t.short_of v mr leaf (sm.trans (by omega))
    have root := (Tree.fork l t).short_of v mr leaf (large.trans (by omega))
    have e : Node S W ⁅A,⁅J,K⁆⁆ := v.bracket u root (by omega) le_rfl
    have b : Node S (8*a) ⁅A,J⁆ := v.bracket u leftNode (by omega) w
    have bigger := fit.right.room
    have c : Node S W ⁅⁅A,J⁆,K⁆ := v.bracket b rightNode (by omega) le_rfl
    have sub : ⁅⁅A,J⁆,K⁆ ≤ A :=
      (commutator_le_left _ _).trans (commutator_le_left _ _)
    have sub' : ⁅⁅A,J⁆,K⁆ ≤ ⁅J,K⁆ := commutator_mono (commutator_le_right _ _) le_rfl
    have mid := (e.join z).enlarge c d ((commutator_mono sub sub').trans le_sup_left) built
    have up := right ((commutator_le_left _ _).trans inside) (by omega) fit.right b (e.join z) mid
    have incl : ⁅A,⁅J,K⁆⁆ ≤ ⁅A,J⁆ := commutator_mono le_rfl (commutator_le_left _ _)
    rw [← sup_assoc,sup_eq_left.mpr incl] at up
    exact left inside sm fit.left u z up

theorem Tree.complete (t : Tree G p h N) (v : Room S m W) (mr : m ≤ r)
    (leaf : ∀ {K}, p K → Node S r K)
    (cross : ∀ {A P K a}, p K → r ≤ a → Fits W D a 0 → Node S a A → Node S W P →
      f (⁅A,K⁆ ⊔ P) → f (A ⊔ P))
    (fit : Fits W D (r*8^h) h)
    (d : Builder S W f) (built : f N) : f (⊤ : Subgroup G) := by
  letI := t.normal
  have room := fit.room
  have n := t.short_of v mr leaf (by omega)
  have hp := v.pos.trans (mr.trans (Nat.le_mul_of_pos_right _ (by positivity) : r ≤ r*8^h))
  have start : f (⁅(⊤ : Subgroup G),N⁆ ⊔ N) := by
    rwa [sup_eq_right.mpr (commutator_le_right _ _)]
  simpa only [top_sup_eq] using t.lift v mr leaf (le_refl ⊤)
    (fun q _ => cross q) le_rfl fit (v.base hp)
    (n.mono v.s (by omega)) d start

theorem Tree.finish (t : Tree G (fun K => Admissible K D) h N) (v : Room S m W)
    (mr : m ≤ r) (lo : 2*D+1 ≤ r) (fit : Fits W D (r*8^h) h)
    (d : Builder S W f) (built : f N) : f (⊤ : Subgroup G) := by
  apply t.complete v mr (fun q => v.leaf q lo) _ fit d built
  intro A P K a q large fits u z b
  have w := fits.room
  apply v.cross_leaf u z q (by omega) _ d b
  unfold Fits at fits
  rw [pow_zero,mul_one] at fits
  exact (Nat.mul_le_mul_right _ (by omega : a ≤ 8*a)).trans fits

end BGT.Forest
