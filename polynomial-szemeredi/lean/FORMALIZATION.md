# Formalization status — `polynomial-szemeredi/lean`

Toolchain: Lean 4 v4.28.0 and Mathlib v4.28.0, with `warningAsError = true`.
Gate: `LEAN_NUM_THREADS=4 bash scripts/release.sh` **passes**.

* There is no `sorry`, `admit` or `axiom` anywhere in the `.lean` files.
* `Checks.lean` runs `#print axioms` on 51 declarations. Every one depends
  only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`,
  or on a subset of them.

The mathematical audit is in `AUDIT.md`. This file says exactly what the Lean
code proves and what it does not.

---

## 1. What is NOT formalized (read this first)

| Result | Status | Why |
| :--- | :--- | :--- |
| `templates.tex` **Theorem 1.1** (quantitative polynomial Szemerédi, `|A|/N ≤ C exp(-(log^{(5)}N)^c)`) | **NOT formalized.** There is no `quantitative_polynomial_szemeredi` declaration. | See below. |
| `templates.tex` Prop 3.1, Lemmas 3.2–3.3, Thm 4.2, Thm 5.1, Lemma 6.1, Lemma 7.1 (as stated) | **NOT formalized** as stated. Only their elementary components are (§3 below). | Each is a statement about nilmanifolds, nilsequences, Haar measure on `W/(W∩Λ^k)`, Gowers or box norms with nilsequence correlations, or rational Mal'cev bases. Mathlib v4.28.0 has none of these. |
| LSS `arXiv:2402.17994v3` Thm 1.2 and Leng `arXiv:2312.10772v5` Thm 4 | **No Lean structure.** | Their statements quantify over nilmanifolds of given complexity. A structure over a placeholder "nilsequence" class would be unfaithful: either vacuous or trivially true. **No Lean theorem depends on them.** See `Interfaces.lean` and `AUDIT.md` §5. |
| `polarized.tex` **Theorem `thm:gap`** (algebraic complexity `3` < polarized/true/HK complexity `4`) | **NOT formalized.** Only the explicit signed table is. | The example is non-explicit: Lemma 8.1 is probabilistic and needs `|E| ≥ 2^87` (`AUDIT.md` §3.3). Also, `T_i = HK_i = Π_i` rests on external analytic theorems. |
| `gaps.tex` Theorem 1.1, sufficiency half (one progression realizing all of `𝓘_{A,D}`); Theorem 1.2 for `h > 2`; Lemma 3.1; §§4–5 | **NOT formalized.** | Out of scope for this pass. The necessity half for `h = 2` is formalized (§2). |
| Baker–Campbell–Hausdorff | **NOT formalized.** | Not in Mathlib. `TwoBaseFactor.ell_log_h'_eq_zero` takes the BCH consequence as an explicit hypothesis `hBCH` and is labelled as such. |

`quantitative_polynomial_szemeredi` would need a formal theory of nilmanifolds
with Mal'cev bases, quantitative equidistribution and the `U^{s+1}` inverse
theorem. Those are far beyond Mathlib today. Stating it now would require
assuming the paper's own lemmas as hypotheses, which the project rules forbid.

---

## 2. Fully formalized results (zero external interfaces)

### `gaps.tex`: `PolySzemeredi/GapsStepTwo.lean`

| Paper | Lean | Notes |
| :--- | :--- | :--- |
| Lemma 2.1 (`h = 2`), l.153–188: the leading form lies in `𝓘_{A,D}` | `Gaps.leading_form_mem_ideal` | Uses the dehomogenized form `p(v) = B(1,v)`: `p ≠ 0`, `v^{D−A} ∣ p`, `(v−1)^{D−A+1} ∣ p`, `deg p ≤ A`. |
| Step-two bound `s₂ ≤ max(A, ⌊(3A−1)/2⌋)`, l.113 and 190–200 | `Gaps.two_sample_degree_le` | Shifts `Q_j ∈ ℚ[X]` with `Q_j(0)=0`. Distinctness and integrality are not needed. |

### `polarized.tex` §8, the explicit signed table: `PolySzemeredi/PolarizedCounterexample.lean`

| Paper | Lean |
| :--- | :--- |
| `(eq:low)`: `[Y⁷]q₀^j = 0`, `j = 1,2,3` (symbolic in `b,c,d`) | `coeff_seven_q0`, `coeff_seven_q0_sq`, `coeff_seven_q0_cube`, `eq_low` |
| Preserved under `q(Y) = u q₀(vY)` | `coeff_seven_scaled_pow` |
| `[Y⁷]q₀⁴ = 4d + 12bc + 4b³` | `coeff_seven_q0_pow_four` |
| `(eq:lower)` for `0 ≤ j ≤ 3`, at all points (`j = 0`: mass zero) | `eq_lower` |
| `(eq:contrast)`: `L(B(q(Y),q(Y'))) = 0` and `L([Y⁷]q⁴) = 1 ≠ 0` | `eq_contrast_B`, `eq_contrast_four`, `eq_contrast_four_ne_zero` |
| Partition weights `19, −39, 21` | `partition_weights` |
| Non-degeneracy: each row alone is nonzero (`78, 318, 78`) | `bRow_one_two` |
| `[u⁴v⁷]` extraction is a fixed signed sum of evaluations | `coeff_eq_sum_eval` |

---

## 3. Formalized components of `templates.tex`

Each entry is a complete, unconditional theorem about the elementary step
named. Hypotheses that come from the surrounding argument are stated
explicitly in the Lean signature.

### §3: `PolySzemeredi/LinearRecurrence.lean`

| Step | Lean |
| :--- | :--- |
| Signed base-`B` digits are unique | `signed_digits_eq_zero` |
| Encoding `n(x)=∑x_aB^a`: two-face equations transfer (`B > 2T`); injective on `[T]^D` | `encode_face_iff`, `encode_injOn` |
| Two-face equations mod `p > 2T` lift to `ℤ^D` | `modp_face_lift` |
| Density increment: some grid has mean `≥ κ/4` | `density_increment_pigeonhole` |
| At most `4/κ (+1)` increments | `increments_bound` |
| Regridding preserves `V` and nonvanishing; pull-back does not raise total degree | `regrid_mem_iff`, `regrid_nonvanishing`, `totalDegree_bind₁_le_of_le_one` |
| Lemma 3.2 induction step: error `≤ u/4 + L^jR^{−j/2}` | `power_step` (takes the character-criterion output as hypotheses) |
| `A_j(l) = (2l)^{C'}(1+A_j(l−1))` ⇒ `A_j(l) ≤ (Cl)^{Cl}` | `A_rec_le` |

### §4: `PolySzemeredi/UniversalLaw.lean`

| Step | Lean |
| :--- | :--- |
| `(ourV)` contains the diagonal | `diag_mem_ourV` (hypothesis: a common zero of the `Q_j` in some extension field, as in the paper; the docstring shows it is necessary) |
| `(ourV)` projects onto every pair | `pair_surj_ourV` (hypothesis: `Q_{i'} − Q_i` nonconstant) |
| Markov-type proportion bounds in the proof of Thm 4.2 | `markov_fraction` |
| `λ = (δ/4)^{k+1}T^{−Dk}` accounting | `lambda_accounting` |

### §§5–6: `PolySzemeredi/TwoBaseFactor.lean`

| Step | Lean |
| :--- | :--- |
| Grading `(a, 𝟙_{b>0})`: adds / max | `grade_mul` |
| `𝔲 ∩ ker ℓ` is a Lie subalgebra | `kerRestrict` |
| It has strictly smaller dimension | `finrank_kerRestrict_lt` |
| It is graded | `kerRestrict_graded` |
| At most `dim 𝔭` restrictions | `restrictions_le_dim` |
| "All bracket terms are killed" | `ell_log_h'_eq_zero` (BCH as explicit hypothesis) |
| New scales `L' = L^{1/(2sd)}`, coefficient bounds, weights multiply | `scale_after_restriction`, `coeff_bound_after_restriction`, `weight_mul` |
| Right-invariant cancellation | `right_invariant_cancel` |

### §§7–8: `PolySzemeredi/Iteration.lean`

| Step | Lean |
| :--- | :--- |
| Lemma 7.1: KKL upper length condition with `V = ⌈C_Q P^{d−1}T^d⌉` | `kkl_upper_length` |
| Lemma 7.1: KKL applied with `t, C` chosen before `P` (loss uniform in `P`) | `kkl_box_bound_uniform_in_P` (**consumes `KKLTheorem16`**) |
| `𝔼 b ≥ 𝔼 fb ≥ α²/2` | `energy_invariants` |
| Eligible cells have mass `≥ δ²/4` | `eligible_mass` |
| Initial error `α − α² ≤ 1/4` | `initial_error` |
| Clipping improves; energy drops by `τ²` | `clip_sq_le`, `energy_drop` |
| Global drop `δ²τ³/4`; fewer than `J = ⌈8/(δ²τ³)⌉` rounds | `global_drop`, `rounds_lt` |
| Scale recursion: `log N ≥ (4G)^{3J+3} log B` ⇒ all thresholds hold | `scale_recursion` |
| The `E_i` tower closes at `E_5` | `threshold_le_E4`, `all_rounds_performable` |

---

## 4. External interface

`PolySzemeredi/Interfaces.lean` contains **one** structure,
`KKLTheorem16`. It is Kravitz–Kuca–Leng, `arXiv:2407.08636v3`, Theorem 1.6
(TeX label `T: single box norm bound`), stated with explicit definitions of
`[N]^D`, `[±M]`, the counting operator and the box norm (KKL eq. (19)).

* It is a faithful statement of Theorem 1.6, possibly weakened by the extra
  hypotheses `0 < d, K, N, V` and pairwise distinct polynomials. It is never
  strengthened, so Theorem 1.6 implies it.
* It is passed as an explicit argument to exactly one theorem,
  `Iteration.kkl_box_bound_uniform_in_P`.
* It postulates nothing.
