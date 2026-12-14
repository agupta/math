import GalSinger.TateSquare

/-!
# External published interfaces

Classical published results that are not in Mathlib (and whose *statements*
cannot yet be expressed in Mathlib because the objects involved — simplicial
cochains with local coefficients, Poincaré duality complexes, `Tor` over
noncommutative group rings — are missing) are packaged here as explicit Lean
`structure`s.  They are passed to theorems as ordinary arguments; nothing here
is postulated.

**How to read these interfaces.**  Each structure is stated in terms of the
abstract objects the formalisation *can* express: a `GradedComplex`
`A` standing for `C*(P; 𝓜)`, a `TateComplex` `B` standing for
`C*(P; 𝓜 ⊗ 𝓜)` with the coefficient swap, and propositions
`HD p` / `TorV i` standing for `H_p(P; D) = 0` / `Tor_i^{kG}(D, D) = 0`.
The link between the Lean object and its intended meaning is recorded in the
docstring only; it is **not** machine-checked.  `AUDIT.md` §5 lists, for every
step of the paper, whether it is machine-checked, an interface below, or an
unformalised paper step.

Citations were checked as described in `AUDIT.md` §1; where only a chapter is
given, the precise theorem number was not verified.
-/

namespace GalSinger.Interfaces

open GalSinger

universe u v w

section Steenrod

variable {k : Type*} [Field k] [CharP k 2]
  {V : Type u} [AddCommGroup V] [Module k V] {VB : Type v} [AddCommGroup VB] [Module k VB]

/-- **Steenrod's diagonal model** (classical simplicial topology).

For a finite simplicial complex `P` and a local system `𝓜` of `k`-spaces, with
`A = C*(P; 𝓜)` and `B = C*(P; 𝓜 ⊗ 𝓜)`, the following exist:

* cochains `C` on the barycentric subdivision of the product cells of `P × P`
  with coefficients `𝓜 ⊠ 𝓜`, and an equivariant subdivision quasi-isomorphism
  `C → A ⊗ A`;
* cochains `CΔ` on the subdivided diagonal, and a restriction `C → CΔ` that is
  surjective, with kernel a sum of free `k[C₂]`-pairs in each degree;
* an equivariant subdivision quasi-isomorphism `CΔ → B`.

These are the facts used in the proof of Theorem 2.2 (paper ll. 215–245).

References:
* the subdivision chain equivalence: E. H. Spanier, *Algebraic Topology*,
  McGraw–Hill 1966, Ch. 4 §§3, 6;
* local coefficients: G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61,
  Ch. VI;
* the equivariant structure of `P × P` near the diagonal (invariant simplices
  of the subdivision are fixed pointwise, the others come in free pairs):
  N. E. Steenrod, D. B. A. Epstein, *Cohomology Operations*, Ann. of Math.
  Studies 50, 1962, Ch. VII.

The paper reproves the last fact in one line (ll. 229–234). -/
structure SteenrodDiagonal (A : GradedComplex k V) (B : TateComplex k VB) where
  /-- the underlying space of the cochains of the subdivided product -/
  VC : Type w
  [acgC : AddCommGroup VC]
  [modC : Module k VC]
  /-- the cochains of the subdivided product -/
  C : TateComplex k VC
  /-- the underlying space of the cochains of the subdivided diagonal -/
  VΔ : Type w
  [acgΔ : AddCommGroup VΔ]
  [modΔ : Module k VΔ]
  /-- the cochains of the subdivided diagonal -/
  CΔ : TateComplex k VΔ
  /-- the cochain-level diagonal model -/
  model : DiagonalModel A C CΔ B

/-- Theorem 2.2's degree bound (2.2), applied through the interface. -/
theorem SteenrodDiagonal.degree_bound {A : GradedComplex k V} {B : TateComplex k VB}
    (S : SteenrodDiagonal.{u, v, w} A B) (p : ℤ) (hB : ∀ q ≤ 2 * p, B.CohomVanishes q) :
    A.CohomVanishes p :=
  letI := S.acgC; letI := S.modC; letI := S.acgΔ; letI := S.modΔ
  S.model.degree_bound p hB

end Steenrod

section Duality

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {VB : Type*} [AddCommGroup VB] [Module k VB]

/-- **Poincaré duality with local coefficients** (classical).

For a finite `k`-Poincaré duality complex `P` of formal dimension `r` and a
local system given by a right `kG`-module `D`, cap product with the
fundamental class gives `H^p(P; 𝒟) ≅ H_{r-p}(P; D)` for every `p`.  Here
`A = C*(P; 𝒟)` and `HD i` stands for `H_i(P; D) = 0`.

References: C. T. C. Wall, *Poincaré complexes I*, Ann. of Math. 86 (1967),
213–245, §1 (definition of Poincaré complexes: duality with all local
coefficients); K. S. Brown, *Cohomology of Groups*, GTM 87, Ch. VIII §10. -/
structure LocalCoefficientDuality (r : ℤ) (A : GradedComplex k V) (HD : ℤ → Prop) : Prop where
  pd : ∀ p, A.CohomVanishes p → HD (r - p)

/-- **Lemma 2.3** (paper ll. 265–289): for `P` aspherical with group `G`, and `D`
a division ring containing `kG` with an anti-involution extending
`g ↦ g⁻¹`, `H^q(P; 𝒟 ⊗ 𝒟) ≅ H_{r-q}(P; D ⊗ D) ≅ Tor^{kG}_{r-q}(D, D)`.  Here
`B = C*(P; 𝒟 ⊗ 𝒟)` and `TorV i` stands for `Tor_i^{kG}(D, D) = 0`.

The proof combines Poincaré duality with local coefficients (as above) with the
standard fact that `C_*(P̃; k) ⊗_k D` with diagonal action is a free
`kG`-resolution of `D` (Brown, *Cohomology of Groups*, Ch. III §1 and the
diagonal-action freeness of Ch. III §5); the paper writes the chain
isomorphism explicitly (l. 284).  Only the direction used is recorded. -/
structure TorIdentification (r : ℤ) (B : TateComplex k VB) (TorV : ℤ → Prop) : Prop where
  vanish : ∀ q, TorV (r - q) → B.CohomVanishes q

/-- **Duality of chains and cochains over a division ring** (classical linear
algebra, paper ll. 299–302).

In lifted cell bases, the cochain complex with coefficients in the local system
`𝒟` is the `D`-linear dual of the finite chain complex `C_*(P̃) ⊗_{kG} D`,
with scalars converted by the involution.  Dualising finite-dimensional
vector spaces over a division ring is exact, so `H^p(P; 𝒟) = 0` implies
`H_p(P; D) = 0`.

Reference: N. Bourbaki, *Algebra I*, Ch. II, §2 (duality) and §7 (vector
spaces over a division ring); chapter-level citation.  The identification of
the cochain complex with the dual, via the involution, is the paper's routine
step (ll. 299–302) and is not machine-checked. -/
structure CochainChainDuality (A : GradedComplex k V) (HD : ℤ → Prop) : Prop where
  dual : ∀ p, A.CohomVanishes p → HD p

end Duality

/-! ### §3: division rings of fractions of group rings -/

section Hughes

/-- A group is **locally indicable** if every nontrivial finitely generated
subgroup maps onto `ℤ` (paper l. 365). -/
def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ f : H →* Multiplicative ℤ, Function.Surjective f

variable (k : Type*) [Field k] {G : Type*} [Group G]

/-- The division closure in `D` of `k[N]`, for `N ≤ G` (the image of `k` together
with `ι(N)`). -/
def divClosure {D : Type*} [DivisionRing D] [Algebra k D] (ι : G →* D) (N : Subgroup G) :
    Subfield D :=
  Subfield.closure (ι '' (N : Set G) ∪ Set.range (algebraMap k D))

/-- `(D, ι)` is a **Hughes-free division ring of fractions** of `kG` (paper
ll. 358–363; Henneke–López-Álvarez, arXiv:2006.08454, Def. 4.1, specialised to
the group ring `kG`):

* `kG → D` is injective and `D` is generated by its image as a division ring;
* for every nontrivial finitely generated `H ≤ G`, every `N ⊴ H` with `H/N`
  infinite cyclic, and every `u ∈ H` mapping to a generator of `H/N`, the powers
  `ι(u)^m`, `m ∈ ℤ`, are left linearly independent over the division closure of
  `k[N]`. -/
structure IsHughesFreeFractions {D : Type*} [DivisionRing D] [Algebra k D] (ι : G →* D) :
    Prop where
  injective : Function.Injective (MonoidAlgebra.lift k D G ι)
  generates : divClosure k ι ⊤ = ⊤
  hughes : ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∀ N : Subgroup G, N ≤ H →
    (∀ n ∈ N, ∀ h ∈ H, h * n * h⁻¹ ∈ N) → ∀ u ∈ H,
    (∀ h ∈ H, ∃ m : ℤ, u ^ (-m) * h ∈ N) → (∀ m : ℤ, m ≠ 0 → u ^ m ∉ N) →
    LinearIndependent (divClosure k ι N) (fun m : ℤ => ι (u ^ m))

/-- The embedding `g ↦ g⁻¹` of `G` into the opposite ring. -/
def opInv {D : Type*} [Monoid D] (ι : G →* D) : G →* Dᵐᵒᵖ where
  toFun g := MulOpposite.op (ι g⁻¹)
  map_one' := by simp
  map_mul' g h := by simp [mul_inv_rev, ← MulOpposite.op_mul]

/-- **Hughes' uniqueness theorem** (paper ll. 365–367).  For a locally indicable
group `G`, any two Hughes-free division rings of fractions of `kG` are
isomorphic over `kG`.

References: I. Hughes, *Division rings of fractions for group rings*, Comm.
Pure Appl. Math. 23 (1970), 181–188; Henneke–López-Álvarez, arXiv:2006.08454,
Definition 4.1 and the paragraph following it. -/
structure HughesUniqueness (G : Type*) [Group G] : Prop where
  unique : LocallyIndicable G → ∀ (D₁ D₂ : Type w) [DivisionRing D₁] [DivisionRing D₂]
    [Algebra k D₁] [Algebra k D₂] (ι₁ : G →* D₁) (ι₂ : G →* D₂),
    IsHughesFreeFractions k ι₁ → IsHughesFreeFractions k ι₂ →
    ∃ Φ : D₁ ≃+* D₂, (∀ g, Φ (ι₁ g) = ι₂ g) ∧ ∀ c, Φ (algebraMap k D₁ c) = algebraMap k D₂ c

/-- **The Malcev–Neumann division closure** `D_G` of `kG` for a bi-orderable
group `G` (paper ll. 343–351 and 384–386).  It is a Hughes-free division ring of
fractions of `kG`, and so is its opposite with `g` embedded as `g⁻¹`.  Both
follow from linear independence of distinct coset representatives over `D_H` in
the series ring `k((G))`.

References: A. I. Malcev, *On the embedding of group algebras in division
algebras*, Dokl. Akad. Nauk SSSR 60 (1948); B. H. Neumann, *On ordered division
rings*, Trans. AMS 66 (1949); Avramidi–Okun–Schreve, arXiv:2301.06112, §3. -/
structure MalcevNeumannClosure (G : Type*) [Group G] where
  /-- the division ring `D_G` -/
  D : Type w
  [divRing : DivisionRing D]
  [alg : Algebra k D]
  /-- the embedding of `G` -/
  ι : G →* D
  hughesFree : IsHughesFreeFractions k ι
  hughesFree_op : IsHughesFreeFractions k (opInv ι)

end Hughes

end GalSinger.Interfaces
