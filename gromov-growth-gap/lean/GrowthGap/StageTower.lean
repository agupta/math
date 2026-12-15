module
public import GrowthGap.StageSubgroup

/-! A bounded tower of derived subgroups. The conjugators needed
for the algebraic generation lemma are charged to the active alphabet.
The outer conjugators in `spin` are already included in that alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise commutatorElement

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S T U : Finset G}
  {u D n i : ℕ}

def layers (U : Finset G) (u : ℕ) : ℕ → Finset G
  | 0 => U
  | i+1 => brackets (layers U u i) (height u)

theorem layers_alpha (a : Alphabet U) (u i : ℕ) : Alphabet (layers U u i) := by
  induction i with
  | zero => exact a
  | succ i ih => exact brackets_alpha ih _

theorem layers_sub (a : Alphabet U) (sub : U ⊆ T^(2*colors u)) (i : ℕ) :
    layers U u i ⊆ T^(depthCost u i) := by
  induction i with
  | zero => simpa [layers,depthCost]
  | succ i ih =>
    rw [layers,depthCost,pow_succ,← mul_assoc]
    exact (brackets_subset (layers_alpha a _ _) _).trans (flatten ih)

theorem layers_local (h : Frame u D) (t : Alphabet T) (a : Alphabet U)
    (sub : U ⊆ T^(2*colors u)) (hi : i ≤ u+1) :
    layers U u i ⊆ T^(stageCost u) :=
  (layers_sub a sub i).trans (pow_subset_pow_right t.unit (h.depth_le hi))

theorem layers_room (h : Frame u D) (s : Alphabet S) (t : Alphabet T) (a : Alphabet U)
    (sub : U ⊆ T^(2*colors u)) (ts : T ⊆ S^D) (hi : i ≤ u+1) :
    layers U u i ⊆ S^(D^4) :=
  (layers_local h t a sub hi).trans (flatten_le s.unit ts
    ((Nat.mul_le_mul_left _ h.stage_le).trans
      ((sq _).symm.le.trans (Nat.pow_le_pow_right h.dp (by decide)))))

theorem Frame.stage_vol (h : Frame u D) (v : Ready S u D) :
    (S^(D^4*derivedCost (height u)*height u)).card < 2^(height u) :=
  (card_le_card (pow_subset_pow_right v.alpha.unit h.abs_budget)).trans_lt v.absolute

theorem layers_lift (h : Frame u D) (v : Ready S u D) (t : Alphabet T) (a : Alphabet U)
    (sub : U ⊆ T^(2*colors u)) (ts : T ⊆ S^D) (hi : i ≤ u+1)
    (prev : Series (S^(D^4)) n (gen (layers U u i))) :
    Series (S^(D^4)) (n+i) (gen U) := by
  induction i generalizing n with
  | zero => exact prev
  | succ i ih =>
    have inc := layers_room h v.alpha t a sub ts (show i ≤ u+1 by omega)
    have eq : gen (layers U u (i+1)) = ⁅gen (layers U u i),gen (layers U u i)⁆ :=
      brackets_complete (layers_alpha a _ _)
        ((card_le_card (flatten_le v.alpha.unit inc
          (mul_assoc (D^4) (derivedCost (height u)) (height u)).symm.le)).trans_lt
            (h.stage_vol v))
    rw [show n+(i+1) = n+1+i by omega]
    exact ih (by omega) (Series.abelian prev inc (layers_room h v.alpha t a sub ts hi) eq)

namespace MixedDetector
variable (M : MixedDetector S (relativePlan u) D)

theorem layers_active (eq : M.B = spin S T (span u)) (a : Alphabet U)
    (sub : U ⊆ T^(2*colors u)) (hi : i ≤ u) :
    spin S (layers U u i) (span u) ⊆ M.B^D ∧
    (spin S (layers U u i) (span u))^(height u) ⊆ M.B^D := by
  have b : spin S (layers U u i) (span u) ⊆ M.B^(depthCost u i) := by
    rw [eq]
    exact spin_product M.s (layers_sub a sub _)
  have e := M.frame.depth_room (show i+1 ≤ u+1 by omega)
  rw [depthCost,pow_succ,← mul_assoc] at e
  exact ⟨b.trans (pow_subset_pow_right M.alpha.unit (M.frame.depth_room (by omega))),
    flatten_le M.alpha.unit b ((Nat.mul_le_mul_left _ (by unfold derivedCost; omega :
      height u ≤ derivedCost (height u))).trans e)⟩

theorem layers_shrink (eq : M.B = spin S T (span u)) (a : Alphabet U)
    (sub : U ⊆ T^(2*colors u)) (near : ∀ w ∈ spin S U (span u), M.Z.Near w (1/100)) :
    ∀ w ∈ spin S (layers U u (u+1)) (span u),
      M.Z.Near w (M.eta 7000) ∧ M.Z.d w ≤ M.eta 6900 := by
  have rot (i : ℕ) (hi : i ≤ u) :
      ∀ w ∈ spin S (layers U u i) (span u), M.Z.Near w (M.rotationBound i) := by
    induction i with
    | zero => exact fun x hx => M.Z.near_mono (near x hx) M.rotation_start
    | succ i ih =>
      intro w hw
      obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := mem_brackets.mp (spin_brackets M.s hw)
      obtain ⟨b,c⟩ := M.layers_active eq a sub (show i ≤ u by omega)
      exact M.Z.near_mono (M.twist_angle (b hx) (b hy) (c hz)
        (ih (by omega) _ hx) (ih (by omega) _ hy) (M.rotation_pos i).le) (M.rotation_step i)
  intro w hw
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := mem_brackets.mp (spin_brackets M.s hw)
  obtain ⟨b,c⟩ := M.layers_active eq a sub (le_refl u)
  exact M.twist_small (b hx) (b hy) (c hz) (M.Z.near_mono (rot _ le_rfl _ hx) (M.rotation_end M.frame.angle_budget))
    (M.Z.near_mono (rot _ le_rfl _ hy) (M.rotation_end M.frame.angle_budget))

end MixedDetector
end BGT.Gap
