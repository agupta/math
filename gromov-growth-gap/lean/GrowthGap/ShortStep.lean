module
public import GrowthGap.ShortTower
public import GrowthGap.ShortRotation

/-! The mixed commutator step. A deep derived subgroup of the
rotation kernel is built separately. Commuting its generators with
active generators costs just two active letters, with a larger
conjugation radius. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {H : Subgroup G}
  {S X Y T U V : Finset G} {R i k b r a j m n : ℕ} {x : G}

theorem mixed_lift (s : Alphabet S) (t : Alphabet T)
    (sub : T ⊆ S^r) (norm : gen S ≤ (Subgroup.normalizer (gen T)))
    (hs : H ≤ gen S) (nh : gen S ≤ (Subgroup.normalizer H)) (rep : Reps S H R)
    (eq : gen V = ⁅gen T,derivedAt H n⁆) (vs : V ⊆ S^b)
    (bound : (S^((2*k+b)*k+b)).card < 2^k)
    (kr : k ≤ r) (room : r*(2*R+1)*8^(n+1) ≤ b)
    (chain : ShortChain (S^b) (gen V)) : ShortChain (S^b) (gen T) := by
  have ts := gen_power sub
  have c := rep T t ts
  obtain ⟨Y,ys,y,hy⟩ := c.schreier t inf_le_left
  have normY : gen S ≤ (Subgroup.normalizer (gen Y)) := by rw [hy]; exact norm_inf norm nh
  have normV : gen S ≤ (Subgroup.normalizer (gen V)) := by
    rw [eq]; exact normalizes_bracket norm (derivedAt_norm nh n)
  have ys' : Y ⊆ S^(r*(2*R+1)) := ys.trans (flatten sub)
  have kr' := kr.trans (Nat.le_mul_of_pos_right r (by omega : 0 < 2*R+1))
  have tower := ShortTower.build s y ys' kr' normY bound room
  have le : gen V ≤ gen Y := by
    rw [eq,hy]
    refine le_inf ?_ ((comm_closed (ts.trans (derivedAt_norm nh n))).trans (derivedAt_le H _))
    rw [commutator_comm]
    exact comm_closed (((derivedAt_le H _).trans hs).trans norm)
  have last : derivedAt (gen Y) (n+1) ≤ gen V := by
    rw [eq,hy]
    exact derivedAt_cross inf_le_left inf_le_right _
  have small := tower.lift_over vs le ((gen_power ys').trans normV) last chain
  rw [hy] at small
  have len : r*R ≤ b := (Nat.mul_le_mul_left r (by omega : R ≤ 2*R+1)).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans room)
  exact small.cover inf_le_left (ts.trans (norm_inf norm nh)) (c.mono (flatten_le s.unit sub len))

theorem spin_comp (s : Alphabet S) (hx : x ∈ spin S (spin S X i) j) :
    x ∈ spin S X (j+i) := by
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_spin.mp hx
  exact spin_conj s hu ht le_rfl

theorem spin_expand (s : Alphabet S) (inc : X ⊆ (spin S T i)^m) (j : ℕ) :
    spin S X j ⊆ (spin S T (j+i))^m := by
  intro z hz
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_spin.mp hz
  exact spin_conj_pow s hu (inc ht) le_rfl

/-- Move a conjugator inside the commutator. -/
theorem spun_pair (hx : x ∈ spin S (cross X Y) i) :
    ∃ a ∈ spin S X i, ∃ b ∈ spin S Y i, twist a b 1 = x ∨ twist b a 1 = x := by
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_spin.mp hx
  obtain ⟨y,hy,z,hz,e⟩ := mem_cross.mp hw
  refine ⟨_,mem_spin.mpr ⟨_,hu,_,hy,rfl⟩,_,mem_spin.mpr ⟨_,hu,_,hz,rfl⟩,?_⟩
  rcases e with rfl|rfl
  · exact Or.inl (by unfold twist; group)
  exact Or.inr (by unfold twist; group)

theorem spun_tier (s : Alphabet S) (hx : x ∈ spin S (tier S X k (i+1)) j) :
    ∃ a ∈ spin S (tier S X k i) (j+k), ∃ b ∈ spin S (tier S X k i) (j+k),
      twist a b 1 = x := by
  obtain ⟨a,ha,b,hb,e⟩ := spun_pair (spin_comp s hx)
  exact e.elim (fun h => ⟨_,ha,_,hb,h⟩) (fun h => ⟨_,hb,_,ha,h⟩)

theorem cross_two (s : Alphabet S) (t : Alphabet T) (sub : U ⊆ S^a) :
    cross T U ⊆ (spin S T a)^2 := by
  intro v hv
  obtain ⟨g,hg,u,hu,e⟩ := mem_cross.mp hv
  have h : twist g u 1 ∈ (spin S T a)^2 := by
    have mem : u⁻¹*g*(u⁻¹)⁻¹ ∈ spin S T a :=
      mem_spin.mpr ⟨_,inv_power s.inv (sub hu),_,hg,rfl⟩
    rw [sq,show twist g u 1 = g⁻¹*(u⁻¹*g*(u⁻¹)⁻¹) by unfold twist; group]
    exact mul_mem_mul (spin_base s (t.inv _ hg)) mem
  rcases e with rfl|rfl
  · exact h
  rw [show twist u g 1 = (twist g u 1)⁻¹ by unfold twist; group]
  exact inv_power (spin_alpha s t _).inv h

theorem tier_expand (s : Alphabet S) (t : Alphabet T) (inc : X ⊆ (spin S T a)^m)
    (i j : ℕ) : spin S (tier S X k i) j ⊆ (spin S T (j+i*k+a))^(m*4^i) := by
  induction i generalizing j with
  | zero => simpa [tier] using spin_expand s inc j
  | succ i ih =>
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := spun_tier s hz
    have p := ih (j+k) hx
    have q := ih (j+k) hy
    rw [Nat.succ_mul,show j+(i*k+k)+a = j+k+i*k+a by omega,pow_succ,← mul_assoc]
    simp only [twist,inv_one,mul_one,one_mul]
    exact mem_power_le (spin_alpha s t _).unit
      (inv_power (spin_alpha s t _).inv (mem_power q p)) (mem_power p q) (by omega)

theorem step_expand (s : Alphabet S) (t : Alphabet T) (sub : U ⊆ S^a) (k i j : ℕ) :
    spin S (tier S (spin S (cross T U) k) k i) j ⊆
      (spin S T (j+i*k+(k+a)))^(2*4^i) :=
  tier_expand s t (spin_expand s (cross_two s t sub) k) i j

end BGT.Gap
