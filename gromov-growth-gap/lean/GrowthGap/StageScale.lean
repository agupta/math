module
public import GrowthGap.StageProduct

/-! Accounting for the coloring, derived steps and number of stages. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

def colors (u : ℕ) := 2^(u^1700)
def stageCost (u : ℕ) := 2^(u^1800)
def stages (u : ℕ) := u^30
def depthCost (u i : ℕ) := 2*colors u * (derivedCost (height u))^i

namespace Frame
variable {u D n i j : ℕ} (h : Frame u D)
include h

theorem reach_pow (le : n ≤ 1000000) : D^n ≤ reach u D := by
  have b := h.big
  exact Nat.pow_le_pow_right h.dp ((by omega : n ≤ u).trans (h.u_pow (by decide)))

theorem radius_pow (le : n ≤ 1000000) : D^n ≤ walkRadius u D :=
  (h.max_pow le).trans h.max_window

theorem count_le : stages u ≤ D := h.small (by decide)

theorem palette :
    (2*1*(1000*(u^400)^2)+1)^((u^400)^2*(u^400)^2) ≤ colors u := by
  have a : 1 ≤ u^800 := Nat.one_le_pow _ _ h.up
  have b := h.big
  have t : 2*1*(1000*(u^400)^2)+1 ≤ 2^u := by
    rw [← pow_mul]
    exact ((show 2*1*(1000*u^800)+1 ≤ 2001*u^800 by omega).trans
      ((Nat.mul_le_mul_right _ (by omega : 2001 ≤ u)).trans
        ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right h.up
          (by decide : 801 ≤ 100000))))).trans h.dominates
  apply (Nat.pow_le_pow_left t _).trans
  rw [← pow_mul u,← pow_add,← pow_mul,← pow_succ',colors]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right h.up (by decide))

theorem colors_le : colors u ≤ D := h.inner_le (by decide)
theorem stage_le : stageCost u ≤ D := h.inner_le (by decide)

theorem derived_le : derivedCost (height u) ≤ 2^(u^19) := by
  have p : 0 < height u := by unfold height; positivity
  have e : u^18+u^18 ≤ u^19 := h.add_pow 18
  have b := h.big.trans (h.u_pow (by decide : 0 < 18))
  calc
    _ ≤ 8*height u := by unfold derivedCost; omega
    _ = 2^(3+u^18) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem derived_power (le : n ≤ u^13) : (derivedCost (height u))^n ≤ 2^(u^32) := by
  apply (Nat.pow_le_pow_left h.derived_le _).trans
  rw [← pow_mul,show u^32 = u^19*u^13 from pow_add _ 19 13]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)

theorem depth_le (le : i ≤ u+1) : depthCost u i ≤ stageCost u := by
  have b := h.big
  have t : i ≤ u^13 := (by nlinarith : i ≤ u^2).trans (Nat.pow_le_pow_right h.up (by decide))
  have p : 1 ≤ u^1700 := Nat.one_le_pow _ _ h.up
  have q : u^32 ≤ u^1700 := Nat.pow_le_pow_right h.up (by decide)
  have e : 1+u^1700+u^32 ≤ u^1800 := by
    have r : 3*u^1700 ≤ u^1800 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ u)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right h.up (by decide)))
    omega
  unfold depthCost colors stageCost
  refine (Nat.mul_le_mul_left _ (h.derived_power t)).trans ?_
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem depth_room (le : i ≤ u+1) : depthCost u i ≤ D := (h.depth_le le).trans h.stage_le

theorem total_cost (le : n ≤ stages u) : (stageCost u)^n ≤ D := by
  apply (Nat.pow_le_pow_right (show 0 < stageCost u by unfold stageCost; positivity) le).trans
  rw [stageCost,stages,← pow_mul,← pow_add]
  exact h.inner_le (by decide)

theorem stage_bound (le : i ≤ stages u) (jlim : j ≤ u^12+1) :
    j+i*(u+1) ≤ u^50 := by
  have b := h.big
  have e : u^12 ≤ u^31 := Nat.pow_le_pow_right h.up (by decide)
  have t := Nat.one_le_pow 12 u h.up
  have r : 4*u^31 ≤ u^50 := (Nat.mul_le_mul_right _ (by omega : 4 ≤ u)).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right h.up (by decide)))
  have a : i*(u+1) ≤ u^31*2 := by
    exact (Nat.mul_le_mul le (by omega : u+1 ≤ u*2)).trans (by
      rw [stages,← mul_assoc,← pow_succ])
  omega

theorem angle_budget : maxSpeed u D * D^7500 ≤ 2^(2^u) := by
  have a := h.up
  have b := h.big.trans (h.u_pow (by decide : 0 < 8))
  rw [maxSpeed,← pow_add,h.exp,← pow_mul,bits]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left _ ((by omega : u^8+7500 ≤ u^8+u^8).trans (h.add_pow 8))).trans
  rw [← pow_add]
  exact (Nat.pow_le_pow_right a (by decide : 19999 ≤ 100000)).trans h.dominates

theorem abs_budget : D^4*derivedCost (height u)*height u ≤ reach u D := by
  have a := h.derived_le.trans (h.inner_le (by decide))
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) h.order).trans
    (by rw [← pow_succ,← pow_succ]; exact h.reach_pow (by decide))

theorem finite_budget :
    (derivedCost (height u))^(u^12+1)*D ≤ D^4 ∧
    1+extent (height u) D (u^12+1) D ≤ reach u D := by
  have p := h.dp
  have a := h.large
  have b := h.big
  have s : u^12+1 ≤ u^13 := (show u^12+1 ≤ u^12+u^12 from
    Nat.add_le_add_left (Nat.one_le_pow _ _ h.up) _).trans (h.add_pow 12)
  have t := (h.derived_power s).trans (h.inner_le (by decide))
  have e : (derivedCost (height u))^(u^12+1)*D ≤ D^2 :=
    (Nat.mul_le_mul_right _ t).trans_eq (sq _).symm
  have f : (3*D+1)*(u^12+1)+1 ≤ D^4 := by
    have c := Nat.mul_le_mul (by omega : 3*D+1 ≤ 4*D) (s.trans (h.small (by decide)))
    have q : 1 ≤ D^2 := Nat.one_le_pow _ _ p
    have r : 5*D^2 ≤ D^4 := (Nat.mul_le_mul_right _ (by omega : 5 ≤ D)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right p (by decide)))
    rw [mul_assoc,← sq] at c
    omega
  refine ⟨e.trans (Nat.pow_le_pow_right p (by decide)),?_⟩
  have g : extent (height u) D (u^12+1) D ≤ D^6 :=
    (Nat.mul_le_mul e f).trans_eq (pow_add D 2 4).symm
  have q : 1 ≤ D^6 := Nat.one_le_pow _ _ p
  have r : 2*D^6 ≤ reach u D := (Nat.mul_le_mul_right _ h.dt).trans
    ((pow_succ' _ _).symm.le.trans (h.reach_pow (by decide)))
  omega

end Frame
end BGT.Gap
