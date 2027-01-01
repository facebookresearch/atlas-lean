/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/OnApproximationOfReals.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), module `LeanEval.NumberTheory.OnApproximationOfReals`,
problem `annals_on_approximation_of_reals` (manifest
`manifests/problems/annals_on_approximation_of_reals.toml`, rev 1, submitters Katerina Hristova,
Kevin Buzzard, status active), whose statement is taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2025-201-1-OnApproximationOfReals.lean`. Source: A. Poëls,
`On approximation to a real number by algebraic numbers of bounded degree`, Annals of Math, 201 (1)
2025.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Attribution and modification notice (Apache License 2.0, Section 4): the adapted portions are
`height`, `AlgebraicDegLE`, `ω_stars`, `classicalExponent`, the notation `ω⋆` and the statement
and docstring of `theorem_1_1`. ATLAS converted the `@[eval_problem]` theorem into a Batteries
`theorem_wanted`, replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any
`LeanEval` helper modules and placed the declarations in the
`MathlibExt.NumberTheory.OnApproximationOfRealsWanted` namespace, recording the theorem as a wanted
statement. ATLAS subsequently moved the declarations to this module and supplied the proof.
Mathematical statements are unchanged, except that the algebraic approximants are restricted from
`ℂ` to `ℝ` (see `AlgebraicDegLE`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# On approximation to a real number by algebraic numbers of bounded degree

We prove Poëls' lower bound for the classical exponent of approximation to a transcendental real
number by real algebraic numbers of bounded degree.

## Main definitions

* `MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals.height`: the height
  of a real algebraic number, the largest absolute value of a coefficient of its minimal polynomial
  scaled to have coprime integer coefficients;
* `MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals.AlgebraicDegLE`:
  the real algebraic numbers of degree at most `n`;
* `MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals.ω_stars`: the
  exponents `ω > 0` for which infinitely many such `α` satisfy `0 < |ξ - α| ≤ H(α) ^ (-ω - 1)`;
* `MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals.classicalExponent`
  (notation `ω⋆`): the supremum of these exponents.

## Main results

* `MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals.theorem_1_1`: for
  every integer `n ≥ 2` and every real number `ξ` transcendental over `ℚ`,
  `ω⋆ n ξ ≥ n / (2 - log 2)`.

## Proof

We follow Poëls' argument. Write `‖P‖` for the largest absolute value of a coefficient of an
integer polynomial `P`; the base polynomials `P`, `Q`, `Qᵢ` have integer coefficients and degree
at most `n`, while shifted products `X ^ t Qᵢ` in step 3 have degree at most `2n + 1 - k`.

1. For `T ≥ 1` let `m(T)` be the least value of `max (‖P‖, T |P(ξ)|)` over the nonzero
   polynomials `P`. A weak form of Minkowski's second theorem, proved from successive minima,
   Gram–Schmidt orthonormalisation and Minkowski's convex body theorem, gives `n + 1` linearly
   independent polynomials whose weighted norms have product at most a constant times `T`.
2. An irreducible `P` of large height with `|P(ξ)| ≤ ‖P‖ ^ (-ω)` is obtained from polynomials with
   small values at `ξ` by passing to a suitable irreducible factor, using Gelfond's inequality
   (proved through the Mahler measure). A polynomial `Q` realising `m(T)` at the level
   `m(T) = ‖P‖ / (2G)`, where `G` is the constant of Gelfond's inequality, is coprime to `P`.
   Exchanging `Q` and `P` into the family of step 1 and sorting gives linearly independent
   polynomials `Q₀ = Q, Q₁ = P, Q₂, …, Qₙ` of nondecreasing heights `Hᵢ = ‖Qᵢ‖`, whose values at
   `ξ` are bounded by a constant times `max (|Q(ξ)|, |P(ξ)|)` and with `|Q(ξ)| H₁ ⋯ Hₙ` bounded.
3. For `2 ≤ k ≤ n + 1`, a dimension count for the spaces spanned by the products `X ^ t Qᵢ`
   (whose dimensions are concave in the degree bound `M` for `n ≤ M + 1`) gives a basis of the
   polynomials of degree at most `2n + 1 - k` made of products `X ^ t Qᵢ` with `i < k`. Its
   integer coefficient determinant satisfies `|det| ≥ 1`; expanding the same determinant in the
   Taylor basis at `ξ` shows that one of
   these products has a large derivative at `ξ` compared with its height. When the values at `ξ`
   are small enough, a Taylor expansion and the intermediate value theorem give a real root of the
   corresponding `Qᵢ` close to `ξ`, and Gelfond's inequality bounds its height.
4. Write `Hᵢ₊₁ = H₁ ^ aᵢ` and `x = a₀ + ⋯ + aₙ₋₁`, and put `F = max_k A_k / a_k` where
   `A_k = 2 (x - n) + (2 - a₀) + ⋯ + (2 - a_k)`. In the finite-exponent branch with tolerance
   parameter `t > 0`, the best index `k` yields an individual approximation of exponent at least
   `F - 2 t / a_k`, and `F` is uniformly at least `n / (2 - log 2)` for all
   `aᵢ ≥ 1` with `a₀ = 1`, which we prove directly from the recursion satisfied by the `A_k` and
   `log (2θ) ≤ 2θ - 1`; at this index the values are small enough for step 3.
5. When `|P(ξ)| ≤ |Q(ξ)|` the values of all `Qᵢ` at `ξ` are bounded by a constant times
   `H₁ ^ (-x)`. Otherwise, either infinitely many polynomials satisfy `|P(ξ)| ≤ ‖P‖ ^ (-(2n + 1))`,
   and step 3 with `k = 2` already gives exponent `2n + 1`; or the supremum `W` of the exponents
   with infinitely many such polynomials is finite, `P` is chosen with
   `|P(ξ)| ≤ ‖P‖ ^ (-(W - ε))`, and the lower bound `|Q(ξ)| > ‖Q‖ ^ (-(W + ε / 2))` forces
   `x < W + ε`.

## References

* A. Poëls, `On approximation to a real number by algebraic numbers of bounded degree`, Annals of
  Math, 201 (1) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge
  (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-1-OnApproximationOfReals.lean
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OnApproximationOfRealsWanted

namespace OnApproximationOfReals

open NNReal ENNReal

/-- **Height of a real algebraic number.** Let $\alpha$ be a real algebraic number, let $p$ be its
monic minimal polynomial over $\mathbb{Q}$, and let $D$ be the least common multiple of the
denominators of the nonzero coefficients of $p$. The height $H(\alpha)$ is the largest absolute
value of a coefficient of the integer polynomial $D p$. For a real number that is not algebraic
over $\mathbb{Q}$, the height is $0$.

Equivalently, $H(\alpha)$ is the largest absolute value of a coefficient of the minimal polynomial
of $\alpha$ scaled to have coprime integer coefficients. -/
noncomputable def height (α : ℝ) : ℕ :=
  -- Let `p` be the minimal polynomial of `α`, defined to be monic and over `ℚ`.
  letI p := minpoly ℚ α
  -- Now let `D` be the LCM of the denominators of the nonzero coefficients.
  letI D := Multiset.lcm (Multiset.map (fun i ↦ (p.coeff i).den) p.support.val)
  -- The height of `α` is the supremum of the finite set of `|n|`, where `n` runs
  -- through the numerators of the nonzero coefficients of `D * p`.
  Finset.sup p.support (fun i ↦ (D * p.coeff i).num.natAbs)

/-- **Real algebraic numbers of bounded degree.** For a natural number $n$, this is the type of
real numbers $\alpha$ that are algebraic over $\mathbb{Q}$ and whose minimal polynomial over
$\mathbb{Q}$ has degree at most $n$.

Source: the lean-eval source ranged over `ℂ`; the classical exponent in Poëls' theorem uses real
algebraic approximants, so this is restricted to `ℝ` (recorded as a Lean variant). -/
def AlgebraicDegLE (n : ℕ) : Type :=
  {α : ℝ // IsAlgebraic ℚ α ∧ Polynomial.natDegree (minpoly ℚ α) ≤ n}

/-- **Approximation exponents admitting infinitely many solutions.** Let $n$ be a natural number,
$\xi$ a real number, and $H(\alpha)$ the height of a real algebraic number $\alpha$. This is the
set of real numbers $\omega > 0$ for which there are infinitely many real algebraic numbers
$\alpha$ of degree at most $n$ with $0 < |\xi - \alpha| \le H(\alpha)^{-\omega - 1}$.

When $n \ge 1$ and $\xi$ is irrational, this set contains the interval $(0, 1)$ by Dirichlet's
theorem.

Source: `ω` here is `ω⋆` in the paper.
-/
def ω_stars (n : ℕ) (ξ : ℝ) : Set ℝ≥0 :=
  {ω : ℝ≥0 | 0 < ω ∧
    {α : AlgebraicDegLE n | 0 < ‖ξ - α.1‖ ∧ ‖ξ - α.1‖ ≤ (height α.1) ^ (- (ω : ℝ) - 1)}.Infinite}

/-- **Classical exponent of approximation by algebraic numbers.** For a natural number $n$ and a
real number $\xi$, let $H(\alpha)$ denote the height of a real algebraic number $\alpha$. The
classical exponent $\omega^*_n(\xi)$ is the supremum in $[0, \infty]$ of the set of real numbers
$\omega > 0$ for which there are infinitely many real algebraic numbers $\alpha$ of degree at
most $n$ with $0 < |\xi - \alpha| \le H(\alpha)^{-\omega - 1}$.
It is $0$ when this set is empty. -/
noncomputable def classicalExponent (n : ℕ) (ξ : ℝ) : ℝ≥0∞ :=
  sSup (((↑) : ℝ≥0 → ℝ≥0∞) '' (ω_stars n ξ))

/-- We use notation `ω⋆` for the classical exponent. -/
notation "ω⋆" => classicalExponent

end OnApproximationOfReals

end MathlibExt.NumberTheory.OnApproximationOfRealsWanted

namespace MathlibExt.NumberTheory.OnApproximationOfReals

open Polynomial
open MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals (height)

private theorem one_le_supNorm_int {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ P.supNorm := by
  obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 := ⟨P.natDegree, leadingCoeff_ne_zero.mpr hP⟩
  calc (1 : ℝ) ≤ ‖P.coeff i‖ := by
        rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi
    _ ≤ P.supNorm := P.le_supNorm i

/-- Integer polynomials of bounded degree and bounded sup norm form a finite set. -/
private lemma finite_bdd (n : ℕ) (R : ℝ) :
    {P : ℤ[X] | P.natDegree ≤ n ∧ P.supNorm ≤ R}.Finite := by
  set φ : ℤ[X] → (Fin (n + 1) → ℤ) := fun P i => P.coeff i
  have hbox : (Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (-⌈R⌉) ⌈R⌉).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := φ) (hbox.subset ?_) ?_
  · rintro _ ⟨P, ⟨-, hPR⟩, rfl⟩ i -
    have h := (le_supNorm P i).trans hPR
    rw [Int.norm_eq_abs, abs_le] at h
    have hR := Int.le_ceil R
    constructor
    · have : (-⌈R⌉ : ℝ) ≤ (P.coeff i : ℝ) := by linarith
      exact_mod_cast this
    · have : (P.coeff i : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
      exact_mod_cast this
  · rintro P ⟨hP, -⟩ Q ⟨hQ, -⟩ hPQ
    ext i
    by_cases hi : i ≤ n
    · exact congrFun hPQ ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem aeval_ne_zero_of_transcendental {ξ : ℝ} (hξ : Transcendental ℚ ξ) {P : ℤ[X]}
    (hP : P ≠ 0) : aeval ξ P ≠ 0 := by
  intro h
  apply hξ
  refine ⟨P.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff
    (RingHom.injective_int (algebraMap ℤ ℚ))).mpr hP, ?_⟩
  rw [aeval_map_algebraMap]
  exact h

/-- The final analytic step: for `F > 0` and `u > 0` with `u (F + 1) = F`, if
`N + r ≤ (3 - 2 u ^ r) F`, then `N / (2 - log 2) ≤ F`. -/
private lemma opt_final (F N u : ℝ) (r : ℕ) (hF : 0 < F) (hu0 : 0 < u)
    (hu1 : u * (F + 1) = F) (h : N + r ≤ (3 - 2 * u ^ r) * F) :
    N / (2 - Real.log 2) ≤ F := by
  have hl2 := Real.log_two_lt_d9
  have hd : 0 < 2 - Real.log 2 := by linarith
  rw [div_le_iff₀ hd]
  have hθ : 0 < u ^ r := pow_pos hu0 r
  have hlogu : -1 ≤ F * Real.log u := by
    have h1 := Real.one_sub_inv_le_log_of_pos hu0
    have h2 : F * u⁻¹ = F + 1 := by
      field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hF.le]
  have hkey : -(r : ℝ) ≤ F * Real.log (u ^ r) := by
    rw [Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hlogu (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hL : Real.log (u ^ r) ≤ 2 * u ^ r - 1 - Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * u ^ r)
    rw [Real.log_mul (by norm_num) hθ.ne'] at h1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hL hF.le]

private theorem opt_bound (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℝ) (F : ℝ) (ha0 : a 0 = 1)
    (ha : ∀ i < n, 1 ≤ a i)
    (hF : ∀ k < n, 2 * ((∑ i ∈ Finset.range n, a i) - n) +
      ∑ i ∈ Finset.range (k + 1), (2 - a i) ≤ F * a k) :
    (n : ℝ) / (2 - Real.log 2) ≤ F := by
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ i ∈ Finset.range n, a i := ⟨_, rfl⟩
  rw [← hx] at hF
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ k, t k = 2 * (x - n) + ∑ i ∈ Finset.range (k + 1), (2 - a i) :=
    ⟨_, fun _ => rfl⟩
  have hFt : ∀ k < n, t k ≤ F * a k := by
    intro k hk
    rw [ht]
    exact hF k hk
  have ht0 : t 0 = 2 * (x - n) + 1 := by
    rw [ht, zero_add, Finset.sum_range_one, ha0]
    ring
  have htsucc : ∀ k, t (k + 1) = t k + (2 - a (k + 1)) := by
    intro k
    rw [ht, ht, Finset.sum_range_succ _ (k + 1)]
    ring
  have htlast : t (n - 1) = x := by
    rw [ht, Nat.sub_add_cancel (by omega : 1 ≤ n), Finset.sum_sub_distrib, ← hx,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hxn : (n : ℝ) ≤ x := by
    have h1 : ∑ i ∈ Finset.range n, (1 : ℝ) ≤ x := by
      rw [hx]
      exact Finset.sum_le_sum fun i hi => ha i (Finset.mem_range.mp hi)
    simpa using h1
  have hT0 : 2 * (x - n) + 1 ≤ F := by
    have := hFt 0 (by omega)
    rw [ha0, ht0] at this
    linarith
  have hF0 : 0 < F := by linarith
  obtain ⟨u, hu0, hu1⟩ : ∃ u : ℝ, 0 < u ∧ u * (F + 1) = F :=
    ⟨F / (F + 1), by positivity, by field_simp⟩
  have hstep1 : ∀ k, k + 1 < n → t (k + 1) ≤ t k + 1 := by
    intro k hk
    have := ha (k + 1) hk
    rw [htsucc]
    linarith
  have hstep2 : ∀ k, k + 1 < n → t (k + 1) ≤ u * (t k + 2) := by
    intro k hk
    have h := hFt (k + 1) hk
    have hak : a (k + 1) = t k + 2 - t (k + 1) := by
      rw [htsucc]
      ring
    rw [hak] at h
    refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < F + 1)
    rw [mul_right_comm, hu1]
    linarith
  have hlin : ∀ j, j < n → t j ≤ t 0 + j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hstep1 j hj
      have h2 := ih (by omega)
      push_cast
      linarith
  have hgeo : ∀ m j, m + j < n → t (m + j) ≤ 2 * F - u ^ j * (2 * F - (t 0 + m)) := by
    intro m j
    induction j with
    | zero =>
      intro h
      have := hlin m (by omega)
      rw [add_zero, pow_zero]
      linarith
    | succ j ih =>
      intro h
      have h1 := hstep2 (m + j) (by omega)
      have h2 := ih (by omega)
      have h3 : u * (t (m + j) + 2) ≤ u * (2 * F - u ^ j * (2 * F - (t 0 + m)) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hu0.le
      rw [← add_assoc]
      calc t (m + j + 1) ≤ u * (t (m + j) + 2) := h1
        _ ≤ u * (2 * F - u ^ j * (2 * F - (t 0 + m)) + 2) := h3
        _ = 2 * F - u ^ (j + 1) * (2 * F - (t 0 + m)) := by
          rw [pow_succ]
          linear_combination 2 * hu1
  have hclosed : ∀ r : ℕ, r ≤ n - 1 → x ≤ 2 * F - u ^ r * (2 * F - (2 * x - n - r)) := by
    intro r hr
    have h := hgeo (n - 1 - r) r (by omega)
    rw [show n - 1 - r + r = n - 1 by omega, htlast, ht0, Nat.cast_sub hr,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    have e : 2 * (x - n) + 1 + (n - 1 - r) = 2 * x - n - r := by ring
    rwa [e] at h
  obtain ⟨r, hr_le, hsr, hsr'⟩ : ∃ r : ℕ, r ≤ n - 1 ∧ 2 * x - n - r ≤ F ∧
      (r = 0 ∨ F - 1 < 2 * x - n - r) := by
    refine ⟨⌈2 * x - n - F⌉₊, ?_, ?_, ?_⟩
    · rw [Nat.ceil_le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    · have := Nat.le_ceil (2 * x - n - F)
      linarith
    · rcases Nat.eq_zero_or_pos ⌈2 * x - n - F⌉₊ with h | h
      · exact Or.inl h
      · right
        have h0 := Nat.ceil_pos.mp h
        have := Nat.ceil_lt_add_one h0.le
        linarith
  by_cases hw : 1 / 2 ≤ u ^ r
  · apply opt_final F n u r hF0 hu0 hu1
    have h := hclosed r hr_le
    nlinarith [mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 hsr)]
  · push Not at hw
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := by
      rcases r with _ | r'
      · norm_num at hw
      · exact ⟨r', rfl⟩
    have hs' : F - 1 < 2 * x - n - ((r' + 1 : ℕ) : ℝ) := hsr'.resolve_left (by omega)
    apply opt_final F n u r' hF0 hu0 hu1
    have h := hclosed (r' + 1) hr_le
    rw [pow_succ] at h hw
    have h3 : u ^ r' * u * (F + 1) = u ^ r' * F := by rw [mul_assoc, hu1]
    push_cast at h hs'
    nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 hs')]

/-- The real vector of an integer vector. -/
private def mink_c {d : ℕ} (w : Fin d → ℤ) : Fin d → ℝ := fun k => (w k : ℝ)

/-- The real span of the first `n` vectors of a sequence of integer vectors. -/
private def mink_S {d : ℕ} (g : ℕ → (Fin d → ℤ)) (n : ℕ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin n => mink_c (g j))

/-- The greedy sequence: the `n`-th vector is `next` of the span of the previous ones. -/
private noncomputable def mink_seq {d : ℕ} (next : Submodule ℝ (Fin d → ℝ) → (Fin d → ℤ)) :
    ℕ → (Fin d → ℤ)
  | n => next (Submodule.span ℝ (Set.range fun j : Fin n => mink_c (mink_seq next j)))
termination_by n => n
decreasing_by exact j.2

private theorem mink_seq_eq {d : ℕ} (next : Submodule ℝ (Fin d → ℝ) → (Fin d → ℤ)) (n : ℕ) :
    mink_seq next n = next (mink_S (mink_seq next) n) := by
  rw [mink_seq]
  rfl

/-- For nonsingular `A` (`det A ≠ 0`), among the integer vectors outside a proper subspace `S`,
one minimises `‖A w‖`. -/
private theorem mink_exists_min {d : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hA : LinearMap.det A ≠ 0) (S : Submodule ℝ (Fin d → ℝ)) (hS : S ≠ ⊤) :
    ∃ w : Fin d → ℤ, mink_c w ∉ S ∧
      ∀ w' : Fin d → ℤ, mink_c w' ∉ S → ‖A (mink_c w)‖ ≤ ‖A (mink_c w')‖ := by
  classical
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin d → ℤ, mink_c w₀ ∉ S := by
    by_contra! h
    apply hS
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : Pi.basisFun ℝ (Fin d) j = mink_c (Pi.single j 1) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [mink_c]
      · simp [mink_c, hk]
    rw [SetLike.mem_coe, hj]
    exact h _
  set Ae := A.equivOfDetNeZero hA
  set T := LinearMap.toContinuousLinearMap (Ae.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  have hbound : ∀ x, ‖x‖ ≤ ‖T‖ * ‖A x‖ := fun x => by
    have h1 := T.le_opNorm (A x)
    have h2 : T (A x) = x := Ae.symm_apply_apply x
    rwa [h2] at h1
  set R := ‖A (mink_c w₀)‖
  set N : ℤ := ⌈‖T‖ * R⌉
  have hfin : {w : Fin d → ℤ | mink_c w ∉ S ∧ ‖A (mink_c w)‖ ≤ R}.Finite := by
    refine (Set.finite_Icc (fun _ => -N) (fun _ => N)).subset ?_
    rintro w ⟨-, hw⟩
    have hx : ‖mink_c w‖ ≤ N :=
      (hbound _).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (Int.le_ceil _))
    have hj : ∀ j, |(w j : ℝ)| ≤ N := fun j => (norm_le_pi_norm (mink_c w) j).trans hx
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := (abs_le.mp (hj j)).1
      exact_mod_cast this
    · have := (abs_le.mp (hj j)).2
      exact_mod_cast this
  obtain ⟨w, hwT, hwmin⟩ := hfin.toFinset.exists_min_image (fun w => ‖A (mink_c w)‖)
    ⟨w₀, by simp [hw₀, R]⟩
  rw [Set.Finite.mem_toFinset] at hwT
  refine ⟨w, hwT.1, fun w' hw' => ?_⟩
  by_cases h : ‖A (mink_c w')‖ ≤ R
  · exact hwmin w' (by rw [Set.Finite.mem_toFinset]; exact ⟨hw', h⟩)
  · exact hwT.2.trans (le_of_not_ge h)

/-- The greedy successive-minima sequence. -/
private theorem mink_greedy {d : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hA : LinearMap.det A ≠ 0) : ∃ g : ℕ → (Fin d → ℤ), ∀ i < d,
      mink_c (g i) ∉ mink_S g i ∧
      ∀ w : Fin d → ℤ, mink_c w ∉ mink_S g i → ‖A (mink_c (g i))‖ ≤ ‖A (mink_c w)‖ := by
  let P : Submodule ℝ (Fin d → ℝ) → (Fin d → ℤ) → Prop := fun S w =>
    mink_c w ∉ S ∧ ∀ w' : Fin d → ℤ, mink_c w' ∉ S → ‖A (mink_c w)‖ ≤ ‖A (mink_c w')‖
  let next : Submodule ℝ (Fin d → ℝ) → (Fin d → ℤ) := fun S => Classical.epsilon (P S)
  refine ⟨mink_seq next, fun i hi => ?_⟩
  have hS : mink_S (mink_seq next) i ≠ ⊤ := by
    intro h
    have h1 := finrank_range_le_card (R := ℝ) (fun j : Fin i => mink_c (mink_seq next j))
    have h2 : Module.finrank ℝ (mink_S (mink_seq next) i) = d := by
      rw [h, finrank_top, Module.finrank_fin_fun]
    rw [Fintype.card_fin] at h1
    unfold Set.finrank at h1
    unfold mink_S at h2
    omega
  rw [mink_seq_eq next i]
  exact Classical.epsilon_spec (mink_exists_min A hA _ hS)

/-- Vectors each outside the span of the previous ones are linearly independent. -/
private theorem mink_linInd {d : ℕ} (g : ℕ → (Fin d → ℤ))
    (h : ∀ i < d, mink_c (g i) ∉ mink_S g i) :
    LinearIndependent ℝ (fun i : Fin d => mink_c (g i)) := by
  have key : ∀ k ≤ d, LinearIndependent ℝ (fun i : Fin k => mink_c (g i)) := by
    intro k
    induction k with
    | zero => intro _; exact linearIndependent_empty_type
    | succ k ih =>
      intro hk
      have heq : (fun i : Fin (k + 1) => mink_c (g i)) =
          Fin.snoc (fun i : Fin k => mink_c (g i)) (mink_c (g k)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      rw [heq]
      exact (ih (by omega)).finSnoc (h k (by omega))
  exact key d le_rfl

open MeasureTheory in
/-- The main estimate, from Minkowski's convex body theorem applied to a box in the coordinates
of the Gram–Schmidt orthonormalisation of the vectors `A (g i)`. -/
private theorem mink_prod_le {d : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hA : LinearMap.det A ≠ 0) (g : ℕ → (Fin d → ℤ)) (hg : ∀ i < d,
      mink_c (g i) ∉ mink_S g i ∧
      ∀ w : Fin d → ℤ, mink_c w ∉ mink_S g i → ‖A (mink_c (g i))‖ ≤ ‖A (mink_c w)‖) :
    ∏ i : Fin d, ‖A (mink_c (g i))‖ ≤ ((d : ℝ) + 1) ^ d * |LinearMap.det A| := by
  classical
  set lam : Fin d → ℝ := fun i => ‖A (mink_c (g i))‖
  have hmono : ∀ i j : Fin d, j ≤ i → lam j ≤ lam i := by
    intro i j hji
    refine (hg j j.2).2 (g i) fun hmem => (hg i i.2).1 ?_
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨k, lt_of_lt_of_le k.2 hji⟩, rfl⟩
  let f : Fin d → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (A (mink_c (g i)))
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin d)) f
  let Ψ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ₗ b.repr.toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  have hΨ : ∀ x j, Ψ x j = inner ℝ (b j) (WithLp.toLp 2 x) := fun x j => by
    simp [Ψ, OrthonormalBasis.repr_apply_apply]
  have hΨmp : MeasurePreserving Ψ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp
      (b.measurePreserving_repr.comp (PiLp.volume_preserving_toLp (Fin d)))
  have hpars : ∀ u, ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j, Ψ u j ^ 2 := fun u => by
    rw [← b.sum_sq_norm_inner_right]
    simp [hΨ, Real.norm_eq_abs, sq_abs]
  have hsup : ∀ u : Fin d → ℝ, ‖u‖ ≤ ‖WithLp.toLp 2 u‖ := fun u =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => PiLp.norm_apply_le (WithLp.toLp 2 u) j
  have hAinj : Function.Injective A := (A.equivOfDetNeZero hA).injective
  set r : Fin d → ℝ := fun j => lam j / ((d : ℝ) + 1) with hr
  set B : Set (Fin d → ℝ) := Set.univ.pi fun j => Set.Ioo (-r j) (r j) with hB
  set K : Set (Fin d → ℝ) := (Ψ ∘ₗ A) ⁻¹' B with hK
  have hvolK : volume K =
      ENNReal.ofReal |(LinearMap.det A)⁻¹| * ∏ j, ENNReal.ofReal (r j - -r j) := by
    rw [hK, LinearMap.coe_comp, Set.preimage_comp, Measure.addHaar_preimage_linearMap volume hA,
      hΨmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,
      Real.volume_pi_Ioo]
  have hsymm : ∀ x ∈ K, -x ∈ K := by
    intro x hx
    simp only [hK, hB, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, map_neg,
      Pi.neg_apply] at hx ⊢
    exact fun j => ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
  have hconv : Convex ℝ K := (convex_pi fun j _ => convex_Ioo (-r j) (r j)).linear_preimage _
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hle : volume K ≤ 2 ^ d := by
    by_contra hlt
    push Not at hlt
    have hlt' : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) *
        2 ^ Module.finrank ℝ (Fin d → ℝ) < volume K := by
      rw [hF, one_mul, Module.finrank_fin_fun]
      exact hlt
    have : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup :=
      inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))))
    obtain ⟨x, hx0, hxK⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin d)) volume) hsymm hconv hlt'
    have hxmem := (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin d)) (x : Fin d → ℝ)).mp
      x.2
    choose w hw using hxmem
    have hxw : mink_c w = (x : Fin d → ℝ) := by
      ext k
      simpa [mink_c] using hw k
    set xr := mink_c w
    have hxr0 : xr ≠ 0 := by
      rw [hxw]
      exact fun h => hx0 (Subtype.ext h)
    set y := Ψ (A xr)
    have hyB : ∀ j, -r j < y j ∧ y j < r j := by
      have h1 := hxK
      rw [← hxw] at h1
      simpa [hK, hB] using h1
    have hpx : ‖WithLp.toLp 2 (A xr)‖ ^ 2 = ∑ j, y j ^ 2 := hpars (A xr)
    have hy0 : y ≠ 0 := by
      intro h0
      apply hxr0
      apply hAinj
      rw [map_zero]
      have h1 : ‖WithLp.toLp 2 (A xr)‖ ^ 2 = 0 := by
        rw [hpx, h0]
        simp
      have h3 : ‖WithLp.toLp 2 (A xr)‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
      have h2 : ‖A xr‖ ≤ 0 := by linarith [hsup (A xr)]
      exact norm_le_zero_iff.mp h2
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hy0
    have hj0' : y j0 ≠ 0 := hj0
    set s := Finset.univ.filter (fun j => y j ≠ 0) with hs_def
    have hs : s.Nonempty := ⟨j0, by simp [hs_def, hj0']⟩
    set i := s.max' hs
    have hi : y i ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
    have hzero : ∀ j, i < j → y j = 0 := fun j hj => by
      by_contra hne
      exact absurd (s.le_max' j (by simp [hs_def, hne])) (not_le.mpr hj)
    have hnotin : xr ∉ mink_S g i := by
      intro hmem
      apply hi
      have hker : mink_S g i ≤ LinearMap.ker ((LinearMap.proj i).comp (Ψ ∘ₗ A)) := by
        rw [mink_S, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
          LinearMap.proj_apply]
        rw [hΨ]
        exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ f
          (i := ⟨k, lt_trans k.2 i.2⟩) (j := i) (Fin.lt_def.mpr k.2)
      exact hker hmem
    have hlam_le : lam i ≤ ‖A xr‖ := (hg i i.2).2 w hnotin
    have hri : 0 < r i := by linarith [(hyB i).1, (hyB i).2]
    have hterm : ∀ j, y j ^ 2 < r i ^ 2 := by
      intro j
      rcases le_or_gt j i with hji | hij
      · have hrj : r j ≤ r i := div_le_div_of_nonneg_right (hmono i j hji) (by positivity)
        exact sq_lt_sq' (by linarith [(hyB j).1]) (by linarith [(hyB j).2])
      · rw [hzero j hij, zero_pow two_ne_zero]
        exact pow_pos hri 2
    have hsum : ∑ j, y j ^ 2 < ∑ _j : Fin d, r i ^ 2 :=
      Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ _⟩ fun j _ => hterm j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hdr : (d : ℝ) * r i ^ 2 ≤ lam i ^ 2 := by
      rw [hr, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (lam i)) (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + d + 1)]
    have hsq : lam i ^ 2 ≤ ‖WithLp.toLp 2 (A xr)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hlam_le.trans (hsup (A xr))) 2
    linarith
  rw [hvolK] at hle
  have hprod : ∏ j, (r j - -r j) = (2 / ((d : ℝ) + 1)) ^ d * ∏ j, lam j := by
    have h2 : ∀ j, r j - -r j = 2 / ((d : ℝ) + 1) * lam j := fun j => by
      rw [hr]
      ring
    simp only [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hr0 : ∀ j ∈ Finset.univ, 0 ≤ r j - -r j := fun j _ => by
    have : 0 ≤ r j := div_nonneg (norm_nonneg _) (by positivity)
    linarith
  rw [← ENNReal.ofReal_prod_of_nonneg hr0, ← ENNReal.ofReal_mul (abs_nonneg _), hprod,
    show (2 : ENNReal) ^ d = ENNReal.ofReal (2 ^ d) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hD : 0 < |LinearMap.det A| := abs_pos.mpr hA
  rw [abs_inv, inv_mul_le_iff₀ hD, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hle
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ d)
  calc 2 ^ d * ∏ i, lam i ≤ |LinearMap.det A| * 2 ^ d * ((d : ℝ) + 1) ^ d := hle
    _ = 2 ^ d * (((d : ℝ) + 1) ^ d * |LinearMap.det A|) := by ring

/-- A weak form of Minkowski's second theorem for the standard lattice `ℤ^d`, sup norm. -/
private theorem minkowski_second (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ), LinearMap.det A ≠ 0 →
    ∃ v : Fin d → (Fin d → ℤ),
      LinearIndependent ℝ (fun i j => (v i j : ℝ)) ∧
      ∏ i, ‖A (fun j => (v i j : ℝ))‖ ≤ C * |LinearMap.det A| := by
  refine ⟨((d : ℝ) + 1) ^ d, by positivity, fun A hA => ?_⟩
  obtain ⟨g, hg⟩ := mink_greedy A hA
  exact ⟨fun i => g i, mink_linInd g fun i hi => (hg i hi).1, mink_prod_le A hA g hg⟩

/-- The Taylor change-of-basis matrix `U r k = (k choose r) ξ ^ (k - r)`. -/
private noncomputable def tdet_U (N : ℕ) (ξ : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun r k => ((k : ℕ).choose r : ℝ) * ξ ^ ((k : ℕ) - r)

private lemma tdet_U_det (N : ℕ) (ξ : ℝ) : (tdet_U N ξ).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [tdet_U]
  · intro r k hkr
    have hkr' : (k : ℕ) < r := hkr
    simp [tdet_U, Nat.choose_eq_zero_of_lt hkr']

private lemma tdet_hasse (N : ℕ) (ξ : ℝ) (S : ℤ[X]) (hS : S.natDegree ≤ N) (r : ℕ) :
    aeval ξ (hasseDeriv r S) =
      ∑ k ∈ Finset.range (N + 1), ((k.choose r : ℝ) * ξ ^ (k - r)) * (S.coeff k : ℝ) := by
  rw [hasseDeriv_apply, sum_over_range' _ (fun n => by simp) (N + 1) (by omega)]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Int.cast_mul,
    Int.cast_natCast]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma tdet_sum_bound (N : ℕ) (ξ : ℝ) (S : ℤ[X]) (r : ℕ) :
    |∑ k ∈ Finset.range (N + 1), ((k.choose r : ℝ) * ξ ^ (k - r)) * (S.coeff k : ℝ)| ≤
      ((N + 1) * (2 * max 1 |ξ|) ^ N) * S.supNorm := by
  calc _ ≤ ∑ k ∈ Finset.range (N + 1),
        |((k.choose r : ℝ) * ξ ^ (k - r)) * (S.coeff k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * max 1 |ξ|) ^ N * S.supNorm := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : ((k.choose r : ℕ) : ℝ) ≤ 2 ^ N := by
          calc ((k.choose r : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
                exact_mod_cast Nat.choose_le_two_pow k r
            _ ≤ 2 ^ N := by push_cast; exact pow_le_pow_right₀ (by norm_num) hk'
        have h2 : |ξ| ^ (k - r) ≤ max 1 |ξ| ^ N :=
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans
            (pow_le_pow_right₀ (le_max_left _ _) (by omega))
        have h3 : |(S.coeff k : ℝ)| ≤ S.supNorm := by
          rw [← Int.norm_eq_abs]; exact S.le_supNorm k
        rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (abs_nonneg _)
          (by positivity)
    _ = _ := by simp [Finset.sum_const, Finset.card_range]; ring

private lemma tdet_det_le {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (w v : Fin n → ℝ)
    (h : ∀ r j, |T r j| ≤ w r * v j) :
    |T.det| ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((∏ r, w r) * ∏ j, v j) := by
  rw [Matrix.det_apply]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, T (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, |T (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [hs, Finset.abs_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, (w (σ i) * v i) :=
        Finset.sum_le_sum fun σ _ =>
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h _ _
    _ = ∑ _σ : Equiv.Perm (Fin n), ((∏ r, w r) * ∏ j, v j) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib, Equiv.prod_comp σ w]
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem deriv_bound (N : ℕ) (ξ : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ S : ℤ[X], S.natDegree ≤ N →
    |aeval ξ S| ≤ B * S.supNorm ∧ |aeval ξ (derivative S)| ≤ B * S.supNorm := by
  refine ⟨(N + 1) * (2 * max 1 |ξ|) ^ N, by positivity, fun S hS => ⟨?_, ?_⟩⟩
  · have h := tdet_hasse N ξ S hS 0
    rw [hasseDeriv_zero'] at h
    rw [h]
    exact tdet_sum_bound N ξ S 0
  · have h := tdet_hasse N ξ S hS 1
    rw [hasseDeriv_one'] at h
    rw [h]
    exact tdet_sum_bound N ξ S 1

private theorem det_bound (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ S : Fin (N + 1) → ℤ[X], (∀ j, (S j).natDegree ≤ N) →
      LinearIndependent ℝ (fun j => (S j).map (Int.castRingHom ℝ)) →
      ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 ≤ u₁ →
      (∀ j, |aeval ξ (S j)| ≤ u₀ * (S j).supNorm) →
      (∀ j, |aeval ξ (derivative (S j))| ≤ u₁ * (S j).supNorm) →
      1 ≤ K * u₀ * u₁ * ∏ j, (S j).supNorm := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set B : ℝ := ((M + 1 : ℕ) + 1) * (2 * max 1 |ξ|) ^ (M + 1) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨(Fintype.card (Equiv.Perm (Fin (M + 1 + 1))) : ℝ) * B ^ M, by positivity, ?_⟩
  intro S hS hli u₀ u₁ _ _ h₀ h₁
  set AZ : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) ℤ := Matrix.of fun r j => (S j).coeff r
    with hAZ
  set A : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) ℝ := AZ.map (fun x => (x : ℝ)) with hA
  have hAdet : A.det = (AZ.det : ℝ) := (Int.cast_det AZ).symm
  have hA0 : A.det ≠ 0 := by
    intro h
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hsum : ∑ j, c j • (S j).map (Int.castRingHom ℝ) = 0 := by
      ext r
      rw [finsetSum_coeff, coeff_zero]
      simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, coeff_map,
        eq_intCast, smul_eq_mul]
      by_cases hr : r < M + 1 + 1
      · have := congrFun hc ⟨r, hr⟩
        simpa [Matrix.mulVec, dotProduct, hA, hAZ, mul_comm] using this
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_eq_zero_of_natDegree_lt (by have := hS j; omega)]
        simp
    exact hc0 (funext (Fintype.linearIndependent_iff.mp hli c hsum))
  have hdetA : 1 ≤ |A.det| := by
    rw [hAdet, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (fun h => hA0 (by rw [hAdet, h, Int.cast_zero]))
  set T := tdet_U (M + 1) ξ * A with hT
  have hdetT : T.det = A.det := by rw [hT, Matrix.det_mul, tdet_U_det, one_mul]
  have hTe : ∀ r j, T r j = aeval ξ (hasseDeriv r (S j)) := by
    intro r j
    rw [tdet_hasse (M + 1) ξ (S j) (hS j) r, hT, Matrix.mul_apply]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => ((k.choose r : ℝ) * ξ ^ (k - r)) * ((S j).coeff k : ℝ))]
    rfl
  let w : Fin (M + 1 + 1) → ℝ := fun r => if r = 0 then u₀ else if r = 1 then u₁ else B
  have hw : ∀ r j, |T r j| ≤ w r * (S j).supNorm := by
    intro r j
    by_cases hr0 : r = 0
    · subst hr0
      simpa [w, hTe] using h₀ j
    by_cases hr1 : r = 1
    · subst hr1
      simpa [w, hTe, hasseDeriv_one'] using h₁ j
    simp only [w, hr0, hr1, ite_false, hTe]
    rw [tdet_hasse (M + 1) ξ (S j) (hS j) r]
    exact tdet_sum_bound (M + 1) ξ (S j) r
  have hprod : ∏ r, w r = u₀ * u₁ * B ^ M := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hs : ∀ x : Fin M, x.succ.succ ≠ (1 : Fin (M + 1 + 1)) := fun x h =>
      Fin.succ_ne_zero x (Fin.succ_injective _ h)
    simp [w, hs, mul_assoc]
  calc (1 : ℝ) ≤ |A.det| := hdetA
    _ = |T.det| := by rw [hdetT]
    _ ≤ _ := tdet_det_le T w _ hw
    _ = _ := by rw [hprod]; ring

/-- The real polynomial `X ^ t * P i` attached to the pair `(i, t)`. -/
private noncomputable def gres_v (P : ℕ → ℤ[X]) (x : ℕ × ℕ) : ℝ[X] :=
  X ^ x.2 * (P x.1).map (Int.castRingHom ℝ)

/-- The admissible pairs `(i, t)` with `i ≤ j` and `t + deg P i ≤ M`. -/
private def gres_S (P : ℕ → ℤ[X]) (j M : ℕ) : Set (ℕ × ℕ) :=
  {x | x.1 ≤ j ∧ x.2 + (P x.1).natDegree ≤ M}

/-- The span of the admissible shifts. -/
private noncomputable def gres_V (P : ℕ → ℤ[X]) (j M : ℕ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (gres_v P '' gres_S P j M)

private lemma gres_natDegree (P : ℕ → ℤ[X]) (i : ℕ) :
    ((P i).map (Int.castRingHom ℝ)).natDegree = (P i).natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int _) _

private lemma gres_S_finite (P : ℕ → ℤ[X]) (j M : ℕ) : (gres_S P j M).Finite :=
  ((Set.finite_Iic j).prod (Set.finite_Iic M)).subset fun x hx =>
    ⟨hx.1, by have := hx.2; change x.2 ≤ M; omega⟩

private instance gres_fd (P : ℕ → ℤ[X]) (j M : ℕ) : FiniteDimensional ℝ (gres_V P j M) :=
  FiniteDimensional.span_of_finite ℝ ((gres_S_finite P j M).image _)

private lemma gres_S_mono (P : ℕ → ℤ[X]) {j j' M M' : ℕ} (hj : j ≤ j') (hM : M ≤ M') :
    gres_S P j M ⊆ gres_S P j' M' :=
  fun _ hx => ⟨hx.1.trans hj, hx.2.trans hM⟩

private lemma gres_V_mono (P : ℕ → ℤ[X]) {j j' M M' : ℕ} (hj : j ≤ j') (hM : M ≤ M') :
    gres_V P j M ≤ gres_V P j' M' :=
  Submodule.span_mono (Set.image_mono (gres_S_mono P hj hM))

private lemma gres_X_mul (P : ℕ → ℤ[X]) (a t : ℕ) :
    X * gres_v P (a, t) = gres_v P (a, t + 1) := by
  simp only [gres_v, pow_succ]
  ring

private lemma gres_map_le (P : ℕ → ℤ[X]) (j M : ℕ) :
    (gres_V P j M).map (LinearMap.mulLeft ℝ X) ≤ gres_V P j (M + 1) := by
  rw [gres_V, Submodule.map_span_le]
  rintro _ ⟨⟨a, t⟩, hx, rfl⟩
  rw [LinearMap.mulLeft_apply, gres_X_mul]
  exact Submodule.subset_span ⟨(a, t + 1), ⟨hx.1, by have := hx.2; dsimp only at this ⊢; omega⟩,
    rfl⟩

private lemma gres_succ_le (P : ℕ → ℤ[X]) {n j M : ℕ}
    (hdeg : ∀ i ≤ j, (P i).natDegree ≤ n) (hM : n ≤ M) :
    gres_V P j (M + 1) ≤ gres_V P j M ⊔ (gres_V P j M).map (LinearMap.mulLeft ℝ X) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨a, b⟩, hx, rfl⟩
  by_cases h : b + (P a).natDegree ≤ M
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(a, b), ⟨hx.1, h⟩, rfl⟩)
  · have h1 := hdeg a hx.1
    have h2 := hx.2
    dsimp only at h1 h2
    obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
    apply Submodule.mem_sup_right
    rw [← gres_X_mul]
    exact Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨(a, t), ⟨hx.1, by dsimp only; omega⟩, rfl⟩)

private lemma gres_concave (P : ℕ → ℤ[X]) {n j M : ℕ}
    (hdeg : ∀ i ≤ j, (P i).natDegree ≤ n) (hM : n ≤ M + 1) :
    Module.finrank ℝ (gres_V P j (M + 1 + 1)) + Module.finrank ℝ (gres_V P j M) ≤
      2 * Module.finrank ℝ (gres_V P j (M + 1)) := by
  set W := gres_V P j (M + 1)
  set φ := LinearMap.mulLeft ℝ (X : ℝ[X])
  have hinj : Function.Injective φ := fun a b h => mul_left_cancel₀ X_ne_zero h
  have e1 : Module.finrank ℝ (W.map φ) = Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective φ hinj W).finrank_eq.symm
  have e2 : Module.finrank ℝ (gres_V P j M) = Module.finrank ℝ ((gres_V P j M).map φ) :=
    (Submodule.equivMapOfInjective φ hinj _).finrank_eq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (W.map φ)
  have h1 : Module.finrank ℝ (gres_V P j (M + 1 + 1)) ≤
      Module.finrank ℝ (W ⊔ W.map φ : Submodule ℝ ℝ[X]) :=
    Submodule.finrank_mono (gres_succ_le P hdeg hM)
  have h2 : Module.finrank ℝ ((gres_V P j M).map φ) ≤
      Module.finrank ℝ (W ⊓ W.map φ : Submodule ℝ ℝ[X]) :=
    Submodule.finrank_mono (le_inf (gres_map_le P j M)
      (Submodule.map_mono (gres_V_mono P le_rfl (Nat.le_succ M))))
  omega

private lemma gres_mul_mem (P : ℕ → ℤ[X]) {i j M : ℕ} (hi : i ≤ j) (r : ℝ[X])
    (h : r.natDegree + (P i).natDegree ≤ M) :
    r * (P i).map (Int.castRingHom ℝ) ∈ gres_V P j M := by
  rw [r.as_sum_range' (r.natDegree + 1) (Nat.lt_succ_self _), Finset.sum_mul]
  refine Submodule.sum_mem _ fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(i, t), ⟨hi, by dsimp only; omega⟩, rfl⟩)

private lemma gres_bezout (P : ℕ → ℤ[X]) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hdeg : ∀ i ≤ j, (P i).natDegree ≤ n) (hne : (P 1).map (Int.castRingHom ℝ) ≠ 0)
    (hcop : IsCoprime ((P 0).map (Int.castRingHom ℝ)) ((P 1).map (Int.castRingHom ℝ)))
    (q : ℝ[X]) (hq : q.natDegree ≤ 2 * n - 1) : q ∈ gres_V P j (2 * n - 1) := by
  set p0 := (P 0).map (Int.castRingHom ℝ) with hp0
  set p1 := (P 1).map (Int.castRingHom ℝ) with hp1
  obtain ⟨u, w, huw⟩ := hcop
  have hdiv : p1 * (q * u / p1) + q * u % p1 = q * u := EuclideanDomain.div_add_mod _ _
  have hq_eq : q = q * u % p1 * p0 + (q * u / p1 * p0 + q * w) * p1 := by
    linear_combination (-p0) * hdiv - q * huw
  have hd0 := hdeg 0 (Nat.zero_le _)
  have hd1 := hdeg 1 hj
  have hr : (q * u % p1).natDegree + (P 0).natDegree ≤ 2 * n - 1 := by
    by_cases hr0 : q * u % p1 = 0
    · rw [hr0, natDegree_zero]
      omega
    · have := natDegree_lt_natDegree hr0 (degree_mod_lt (q * u) hne)
      have e1 : p1.natDegree = (P 1).natDegree := gres_natDegree P 1
      omega
  have h1 := gres_mul_mem P (Nat.zero_le j) _ hr
  set s := q * u / p1 * p0 + q * w
  have h2 : s * p1 ∈ gres_V P j (2 * n - 1) := by
    by_cases hs : s = 0
    · rw [hs, zero_mul]
      exact Submodule.zero_mem _
    · have hsp : s * p1 = q - q * u % p1 * p0 := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact hq_eq.symm
      have hdeg' : (s * p1).natDegree ≤ 2 * n - 1 := by
        rw [hsp]
        refine (natDegree_sub_le _ _).trans (max_le hq ?_)
        refine natDegree_mul_le.trans ?_
        rw [hp0, gres_natDegree]
        exact hr
      rw [natDegree_mul hs hne, hp1, gres_natDegree] at hdeg'
      exact gres_mul_mem P hj s hdeg'
  rw [hq_eq]
  exact add_mem h1 h2

private lemma gres_top (P : ℕ → ℤ[X]) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hdeg : ∀ i ≤ j, (P i).natDegree ≤ n) (hne : (P 1).map (Int.castRingHom ℝ) ≠ 0)
    (hcop : IsCoprime ((P 0).map (Int.castRingHom ℝ)) ((P 1).map (Int.castRingHom ℝ))) :
    2 * n ≤ Module.finrank ℝ (gres_V P j (2 * n - 1)) := by
  have hle : degreeLT ℝ (2 * n) ≤ gres_V P j (2 * n - 1) := by
    intro q hq
    rw [mem_degreeLT] at hq
    by_cases hq0 : q = 0
    · rw [hq0]
      exact Submodule.zero_mem _
    · refine gres_bezout P hn hj hdeg hne hcop q ?_
      rw [degree_eq_natDegree hq0] at hq
      have : q.natDegree < 2 * n := by exact_mod_cast hq
      omega
  have := Submodule.finrank_mono hle
  rwa [(degreeLTEquiv ℝ (2 * n)).finrank_eq, Module.finrank_fin_fun] at this

private lemma gres_lower (P : ℕ → ℤ[X]) {n j k : ℕ} (hjk : j < k)
    (hdeg : ∀ i < k, (P i).natDegree ≤ n)
    (hli : LinearIndependent ℝ (fun i : Fin k => (P i).map (Int.castRingHom ℝ))) :
    j + 1 ≤ Module.finrank ℝ (gres_V P j n) := by
  have hb : LinearIndependent ℝ (fun i : Fin (j + 1) => (P i).map (Int.castRingHom ℝ)) :=
    hli.comp (Fin.castLE (by omega)) (Fin.castLE_injective _)
  have h := finrank_span_eq_card hb
  rw [Fintype.card_fin] at h
  rw [← h]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  refine Submodule.subset_span ⟨((i : ℕ), 0), ⟨by dsimp only; omega, ?_⟩, ?_⟩
  · have := hdeg i (by omega)
    dsimp only
    omega
  · simp only [gres_v, pow_zero, one_mul]

private lemma gres_arith (g : ℕ → ℕ) {n m c : ℕ}
    (hconc : ∀ i, g (i + 1 + 1) + g i ≤ 2 * g (i + 1)) (h0 : c ≤ g 0)
    (htop : 2 * n ≤ g (n - 1)) (hm : m + 1 ≤ n) (hcm : c + m ≤ n + 1) :
    2 * m + c ≤ g m := by
  have hinc : ∀ a b, a ≤ b → g (b + 1) + g a ≤ g b + g (a + 1) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => omega
    | succ b _ ih =>
      have := hconc b
      omega
  rcases m with _ | m
  · omega
  · by_cases hδ : g m + 2 ≤ g (m + 1)
    · have key : ∀ i, i ≤ m + 1 → g 0 + 2 * i ≤ g i := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          have := hinc i m (by omega)
          have := ih (by omega)
          omega
      have := key (m + 1) le_rfl
      omega
    · have key : ∀ s, g (m + 1 + s) ≤ g (m + 1) + s := by
        intro s
        induction s with
        | zero => simp
        | succ s ih =>
          have := hinc m (m + 1 + s) (by omega)
          rw [← Nat.add_assoc]
          omega
      have := key (n - 1 - (m + 1))
      rw [show m + 1 + (n - 1 - (m + 1)) = n - 1 by omega] at this
      omega

private lemma gres_dim (P : ℕ → ℤ[X]) {n j k m : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hjm : j + m ≤ n) (hdeg : ∀ i < k, (P i).natDegree ≤ n)
    (hli : LinearIndependent ℝ (fun i : Fin k => (P i).map (Int.castRingHom ℝ)))
    (hcop : IsCoprime ((P 0).map (Int.castRingHom ℝ)) ((P 1).map (Int.castRingHom ℝ))) :
    2 * m + (j + 1) ≤ Module.finrank ℝ (gres_V P j (n + m)) := by
  have hdeg' : ∀ i ≤ j, (P i).natDegree ≤ n := fun i hi => hdeg i (by omega)
  have hne : (P 1).map (Int.castRingHom ℝ) ≠ 0 := by
    have h1 := hli.ne_zero (⟨1, by omega⟩ : Fin k)
    exact h1
  have h0 : j + 1 ≤ Module.finrank ℝ (gres_V P j (n + 0)) := gres_lower P hjk hdeg hli
  have htop : 2 * n ≤ Module.finrank ℝ (gres_V P j (n + (n - 1))) := by
    rw [show n + (n - 1) = 2 * n - 1 by omega]
    exact gres_top P (by omega) hj hdeg' hne hcop
  refine gres_arith (fun i => Module.finrank ℝ (gres_V P j (n + i))) ?_ h0 htop
    (by omega) (by omega)
  intro i
  have := gres_concave P hdeg' (M := n + i) (by omega)
  rwa [show n + i + 1 + 1 = n + (i + 1 + 1) by omega, show n + i + 1 = n + (i + 1) by omega]
    at this

private lemma gres_extend {ι : Type*} (v : ι → ℝ[X]) {B : Finset ι} {t : Set ι}
    (ht : t.Finite) (hB : (B : Set ι) ⊆ t) (hli : LinearIndepOn ℝ v (B : Set ι)) {e : ℕ}
    (he1 : B.card ≤ e) (he2 : e ≤ Module.finrank ℝ (Submodule.span ℝ (v '' t))) :
    ∃ B' : Finset ι, B ⊆ B' ∧ (B' : Set ι) ⊆ t ∧ LinearIndepOn ℝ v (B' : Set ι) ∧
      B'.card = e := by
  classical
  obtain ⟨b, hbt, hBb, hspan, hlib⟩ := exists_linearIndepOn_extension hli hB
  have hbfin : b.Finite := ht.subset hbt
  have hsp : Submodule.span ℝ (v '' b) = Submodule.span ℝ (v '' t) :=
    le_antisymm (Submodule.span_mono (Set.image_mono hbt)) (Submodule.span_le.mpr hspan)
  have hcard : hbfin.toFinset.card = Module.finrank ℝ (Submodule.span ℝ (v '' t)) := by
    rw [← hsp, finrank_span_set_eq_ncard hlib.id_image, hlib.injOn.ncard_image,
      Set.ncard_eq_toFinset_card b hbfin]
  obtain ⟨B', hBB', hB'b, hcard'⟩ := Finset.exists_subsuperset_card_eq
    (s := B) (t := hbfin.toFinset) (fun x hx => hbfin.mem_toFinset.mpr (hBb hx)) he1
    (hcard ▸ he2)
  have hB'b' : (B' : Set ι) ⊆ b := fun x hx => hbfin.mem_toFinset.mp (hB'b hx)
  exact ⟨B', hBB', hB'b'.trans hbt, hlib.mono hB'b', hcard'⟩

private lemma gres_prod_step {B B' : Finset (ℕ × ℕ)} (hBB' : B ⊆ B') (H : ℕ → ℝ) (a : ℕ)
    {T : ℝ} (hnn : ∀ x ∈ B', 0 ≤ H x.1) (hle : ∀ x ∈ B', H x.1 ≤ H a) (ha : 0 ≤ H a)
    (hB : ∏ x ∈ B, H x.1 ≤ T) :
    ∏ x ∈ B', H x.1 ≤ H a ^ (B'.card - B.card) * T := by
  classical
  have h1 : ∏ x ∈ B' \ B, H x.1 ≤ H a ^ (B' \ B).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun x hx => hnn x (Finset.sdiff_subset hx))
      (fun x hx => hle x (Finset.sdiff_subset hx))
  have h2 := mul_le_mul h1 hB (Finset.prod_nonneg fun x hx => hnn x (hBB' hx)) (pow_nonneg ha _)
  rwa [Finset.prod_sdiff hBB', Finset.card_sdiff_of_subset hBB'] at h2

private lemma gres_chain (n k : ℕ) (hkn : k ≤ n + 1) (P : ℕ → ℤ[X])
    (hdeg : ∀ i < k, (P i).natDegree ≤ n)
    (hli : LinearIndependent ℝ (fun i : Fin k => (P i).map (Int.castRingHom ℝ)))
    (hcop : IsCoprime ((P 0).map (Int.castRingHom ℝ)) ((P 1).map (Int.castRingHom ℝ)))
    (H : ℕ → ℝ) (hH1 : 1 ≤ H 0) (hmono : ∀ i j, i ≤ j → j < k → H i ≤ H j) :
    ∀ j, 1 ≤ j → j < k → ∃ B : Finset (ℕ × ℕ),
      (B : Set (ℕ × ℕ)) ⊆ gres_S P j (2 * n + 1 - k) ∧
      LinearIndepOn ℝ (gres_v P) (B : Set (ℕ × ℕ)) ∧
      B.card = 2 * (n + 1 - k) + j + 1 ∧
      ∏ x ∈ B, H x.1 ≤ H 0 * H 1 ^ (2 * (n + 1 - k) + 1) * ∏ i ∈ Finset.Ico 2 (j + 1), H i := by
  classical
  have hHnn : ∀ i, i < k → 0 ≤ H i := fun i hi =>
    zero_le_one.trans (hH1.trans (hmono 0 i (Nat.zero_le _) hi))
  intro j hj1 hj
  induction j, hj1 using Nat.le_induction with
  | base =>
    have hdim0 : 1 ≤ Module.finrank ℝ (gres_V P 0 (2 * n + 1 - k)) :=
      (gres_lower P (j := 0) (by omega) hdeg hli).trans
        (Submodule.finrank_mono (gres_V_mono P le_rfl (by omega)))
    obtain ⟨B0, -, hB0S, hB0li, hB0c⟩ := gres_extend (gres_v P) (gres_S_finite P 0 _)
      (B := ∅) (by simp) (by simp) (e := 1) (by simp) hdim0
    have hdim1 : 2 * (n + 1 - k) + (1 + 1) ≤
        Module.finrank ℝ (gres_V P 1 (n + (n + 1 - k))) :=
      gres_dim P le_rfl hj (by omega) hdeg hli hcop
    rw [show n + (n + 1 - k) = 2 * n + 1 - k by omega] at hdim1
    obtain ⟨B1, hB01, hB1S, hB1li, hB1c⟩ := gres_extend (gres_v P)
      (gres_S_finite P 1 _) (hB0S.trans (gres_S_mono P (Nat.zero_le 1) le_rfl)) hB0li
      (e := 2 * (n + 1 - k) + (1 + 1)) (by rw [hB0c]; omega) hdim1
    refine ⟨B1, hB1S, hB1li, by rw [hB1c], ?_⟩
    have h0 : ∀ x ∈ B0, H x.1 = H 0 := fun x hx => by rw [Nat.le_zero.mp (hB0S hx).1]
    have hB0p : ∏ x ∈ B0, H x.1 ≤ H 0 := by
      rw [Finset.prod_congr rfl h0, Finset.prod_const, hB0c, pow_one]
    have := gres_prod_step hB01 H 1 (fun x hx => hHnn _ (by have := (hB1S hx).1; omega))
      (fun x hx => hmono _ _ (hB1S hx).1 hj) (hHnn 1 hj) hB0p
    rw [hB1c, hB0c, show 2 * (n + 1 - k) + (1 + 1) - 1 = 2 * (n + 1 - k) + 1 by omega] at this
    rw [Finset.Ico_eq_empty_of_le (by norm_num), Finset.prod_empty, mul_one, mul_comm]
    exact this
  | succ j hj1 ih =>
    obtain ⟨B, hBS, hBli, hBc, hBp⟩ := ih (by omega)
    have hdim : 2 * (n + 1 - k) + (j + 1 + 1) ≤
        Module.finrank ℝ (gres_V P (j + 1) (n + (n + 1 - k))) :=
      gres_dim P (by omega) hj (by omega) hdeg hli hcop
    rw [show n + (n + 1 - k) = 2 * n + 1 - k by omega] at hdim
    obtain ⟨B', hBB', hB'S, hB'li, hB'c⟩ := gres_extend (gres_v P)
      (gres_S_finite P (j + 1) _) (hBS.trans (gres_S_mono P (Nat.le_succ j) le_rfl)) hBli
      (e := 2 * (n + 1 - k) + (j + 1 + 1)) (by rw [hBc]; omega) hdim
    refine ⟨B', hB'S, hB'li, by rw [hB'c]; omega, ?_⟩
    have := gres_prod_step hBB' H (j + 1)
      (fun x hx => hHnn _ (by have := (hB'S hx).1; omega))
      (fun x hx => hmono _ _ (hB'S hx).1 hj) (hHnn _ hj) hBp
    rw [hB'c, hBc, show 2 * (n + 1 - k) + (j + 1 + 1) - (2 * (n + 1 - k) + j + 1) = 1 by omega,
      pow_one] at this
    rw [Finset.prod_Ico_succ_top (by omega : 2 ≤ j + 1)]
    exact this.trans (le_of_eq (by ring))

private theorem resultant_basis (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) (P : ℕ → ℤ[X])
    (hdeg : ∀ i < k, (P i).natDegree ≤ n)
    (hli : LinearIndependent ℝ (fun i : Fin k => (P i).map (Int.castRingHom ℝ)))
    (hcop : IsCoprime ((P 0).map (Int.castRingHom ℝ)) ((P 1).map (Int.castRingHom ℝ)))
    (H : ℕ → ℝ) (hH1 : 1 ≤ H 0) (hmono : ∀ i j, i ≤ j → j < k → H i ≤ H j) :
    ∃ (src : Fin (2 * n + 2 - k) → ℕ) (sh : Fin (2 * n + 2 - k) → ℕ),
      (∀ r, src r < k) ∧
      (∀ r, sh r + (P (src r)).natDegree ≤ 2 * n + 1 - k) ∧
      LinearIndependent ℝ
        (fun r => ((X : ℤ[X]) ^ (sh r) * P (src r)).map (Int.castRingHom ℝ)) ∧
      ∏ r, H (src r) ≤ H 0 * H 1 ^ (2 * n + 3 - 2 * k) * ∏ i ∈ Finset.Ico 2 k, H i := by
  obtain ⟨B, hBS, hBli, hBc, hBp⟩ :=
    gres_chain n k hkn P hdeg hli hcop H hH1 hmono (k - 1) (by omega) (by omega)
  rw [show 2 * (n + 1 - k) + 1 = 2 * n + 3 - 2 * k by omega,
    show k - 1 + 1 = k by omega] at hBp
  have hcard : B.card = 2 * n + 2 - k := by
    rw [hBc]
    omega
  let σ : Fin (2 * n + 2 - k) ≃ B := (B.equivFin.trans (finCongr hcard)).symm
  refine ⟨fun r => (σ r).1.1, fun r => (σ r).1.2, fun r => ?_, fun r => (hBS (σ r).2).2, ?_, ?_⟩
  · have := (hBS (σ r).2).1
    dsimp only
    omega
  · have := hBli.comp σ σ.injective
    convert this using 1
    funext r
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Function.comp_apply,
      gres_v]
  · rw [Fintype.prod_equiv σ _ (fun x => H x.1.1) (fun r => rfl),
      Finset.prod_coe_sort B (fun x => H x.1)]
    exact hBp

private lemma hgt_supNorm_map (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).supNorm = p.supNorm := by
  simp only [supNorm_eq_iSup, coeff_map, eq_intCast, Complex.norm_intCast, Int.norm_eq_abs]

private lemma hgt_supNorm_le_mahler (p : ℤ[X]) :
    p.supNorm ≤ 2 ^ p.natDegree * (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h := supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure (p.map (Int.castRingHom ℂ))
  rw [hgt_supNorm_map, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int] at h
  refine h.trans ?_
  gcongr
  · exact mahlerMeasure_nonneg _
  · exact_mod_cast Nat.choose_le_two_pow _ _

private lemma hgt_prod_le (s : Multiset ℤ[X]) (hs : s.prod ≠ 0) :
    (s.map Polynomial.supNorm).prod ≤
      2 ^ s.prod.natDegree * (s.prod.map (Int.castRingHom ℂ)).mahlerMeasure := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons] at hs ⊢
    have ha : a ≠ 0 := left_ne_zero_of_mul hs
    have ht : t.prod ≠ 0 := right_ne_zero_of_mul hs
    rw [Multiset.map_cons, Multiset.prod_cons, natDegree_mul ha ht, Polynomial.map_mul,
      mahlerMeasure_mul, pow_add]
    have hnn : 0 ≤ (t.map Polynomial.supNorm).prod := by
      refine Multiset.prod_nonneg fun x hx => ?_
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp hx
      exact supNorm_nonneg q
    calc a.supNorm * (t.map Polynomial.supNorm).prod
        ≤ (2 ^ a.natDegree * (a.map (Int.castRingHom ℂ)).mahlerMeasure) *
          (2 ^ t.prod.natDegree * (t.prod.map (Int.castRingHom ℂ)).mahlerMeasure) :=
          mul_le_mul (hgt_supNorm_le_mahler a) (ih ht) hnn
            (mul_nonneg (by positivity) (mahlerMeasure_nonneg _))
      _ = _ := by ring

private theorem gelfond_prod (N : ℕ) : ∃ G : ℝ, 1 ≤ G ∧ ∀ s : Multiset ℤ[X], s.prod ≠ 0 →
    s.prod.natDegree ≤ N → (s.map Polynomial.supNorm).prod ≤ G * s.prod.supNorm := by
  refine ⟨2 ^ N * √(N + 1), ?_, fun s hs hN => ?_⟩
  · have h1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ √(N + 1) := Real.one_le_sqrt.mpr (by linarith [N.cast_nonneg (α := ℝ)])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  · refine (hgt_prod_le s hs).trans ?_
    have hM := mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
      (s.prod.map (Int.castRingHom ℂ))
    rw [hgt_supNorm_map, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int] at hM
    have hN' : (s.prod.natDegree : ℝ) ≤ N := by exact_mod_cast hN
    calc 2 ^ s.prod.natDegree * (s.prod.map (Int.castRingHom ℂ)).mahlerMeasure
        ≤ 2 ^ N * (√(s.prod.natDegree + 1) * s.prod.supNorm) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hN) hM (mahlerMeasure_nonneg _)
            (by positivity)
      _ ≤ 2 ^ N * (√(N + 1) * s.prod.supNorm) := by
          gcongr
          exact supNorm_nonneg _
      _ = _ := by ring

private theorem gelfond (N : ℕ) : ∃ G : ℝ, 1 ≤ G ∧ ∀ P Q : ℤ[X], Q ≠ 0 → Q.natDegree ≤ N → P ∣ Q →
    P.supNorm ≤ G * Q.supNorm := by
  obtain ⟨G, hG, h⟩ := gelfond_prod N
  refine ⟨G, hG, fun P Q hQ hN hPQ => ?_⟩
  obtain ⟨R, rfl⟩ := hPQ
  have hR0 : R ≠ 0 := right_ne_zero_of_mul hQ
  have key := h (P ::ₘ R ::ₘ 0) (by simpa using hQ) (by simpa using hN)
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
    mul_one] at key
  calc P.supNorm ≤ P.supNorm * R.supNorm :=
        le_mul_of_one_le_right (supNorm_nonneg P) (one_le_supNorm_int hR0)
    _ ≤ _ := key

/-! ### Real root near an approximate root -/

private lemma hgt_taylor_coeff_bound (N : ℕ) (ξ : ℝ) (f : ℝ[X]) (hf : f.natDegree ≤ N) (A : ℝ)
    (hA : ∀ i, |f.coeff i| ≤ A) (k : ℕ) :
    |(taylor ξ f).coeff k| ≤ 2 ^ N * A * ∑ n ∈ Finset.range (N + 1), |ξ| ^ n := by
  have hdeg : (hasseDeriv k f).natDegree < N + 1 :=
    Nat.lt_succ_of_le (((natDegree_hasseDeriv_le f k).trans (Nat.sub_le _ _)).trans hf)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  rw [taylor_coeff, eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_pow, hasseDeriv_coeff]
  gcongr
  rcases le_or_gt (n + k) N with h | h
  · rw [abs_mul]
    have hc : (((n + k).choose k : ℕ) : ℝ) ≤ 2 ^ N := by
      have := (Nat.choose_le_two_pow (n + k) k).trans (Nat.pow_le_pow_right (by norm_num) h)
      exact_mod_cast this
    rw [Nat.abs_cast]
    exact mul_le_mul hc (hA _) (abs_nonneg _) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h), mul_zero, abs_zero]
    positivity

private lemma hgt_taylor_rem (N : ℕ) (ξ : ℝ) (f : ℝ[X]) (hf : f.natDegree ≤ N) (A : ℝ)
    (hA : ∀ i, |f.coeff i| ≤ A) (t : ℝ) (ht : |t| ≤ 1) :
    |f.eval (ξ + t) - f.eval ξ - f.derivative.eval ξ * t| ≤
      (N * (2 ^ N * ∑ n ∈ Finset.range (N + 1), |ξ| ^ n)) * A * t ^ 2 := by
  have h1 : f.eval (ξ + t) = (taylor ξ f).eval t := by rw [taylor_eval, add_comm]
  have hdeg : (taylor ξ f).natDegree < N + 2 := by rw [natDegree_taylor]; omega
  rw [h1, eval_eq_sum_range' hdeg, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, pow_zero, pow_one, mul_one, taylor_coeff_zero, taylor_coeff_one]
  have key : ∑ i ∈ Finset.range N, (taylor ξ f).coeff (i + 1 + 1) * t ^ (i + 1 + 1) +
      f.derivative.eval ξ * t + f.eval ξ - f.eval ξ - f.derivative.eval ξ * t =
      ∑ i ∈ Finset.range N, (taylor ξ f).coeff (i + 1 + 1) * t ^ (i + 1 + 1) := by ring
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range N, |(taylor ξ f).coeff (i + 1 + 1) * t ^ (i + 1 + 1)| ≤
      (2 ^ N * A * ∑ n ∈ Finset.range (N + 1), |ξ| ^ n) * t ^ 2 := by
    intro i _
    rw [abs_mul, abs_pow]
    have hpow : |t| ^ (i + 1 + 1) ≤ t ^ 2 := by
      rw [show i + 1 + 1 = i + 2 by ring, pow_add, sq_abs]
      have : |t| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      nlinarith [sq_nonneg t]
    exact mul_le_mul (hgt_taylor_coeff_bound N ξ f hf A hA _) hpow (by positivity)
      ((abs_nonneg _).trans (hgt_taylor_coeff_bound N ξ f hf A hA 0))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma hgt_ivt (S : ℤ[X]) (x t : ℝ) (ht : 0 ≤ t)
    (h : (aeval (x - t) S ≤ 0 ∧ 0 ≤ aeval (x + t) S) ∨
      (aeval (x + t) S ≤ 0 ∧ 0 ≤ aeval (x - t) S)) :
    ∃ c : ℝ, aeval c S = 0 ∧ |c - x| ≤ t := by
  have hcont : ContinuousOn (fun y : ℝ => aeval y S) (Set.Icc (x - t) (x + t)) :=
    (Polynomial.continuous_aeval S).continuousOn
  have hle : x - t ≤ x + t := by linarith
  have key : (0 : ℝ) ∈ (fun y : ℝ => aeval y S) '' Set.Icc (x - t) (x + t) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc hle hcont ⟨h1, h2⟩
    · exact intermediate_value_Icc' hle hcont ⟨h1, h2⟩
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := key
  exact ⟨c, hc, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem real_root_near (N : ℕ) (ξ : ℝ) : ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ S : ℤ[X], S.natDegree ≤ N →
    ∀ η : ℝ, |aeval ξ S| ≤ η → 4 * K₂ * S.supNorm * η < (aeval ξ (derivative S)) ^ 2 →
    2 * η ≤ |aeval ξ (derivative S)| →
    ∃ β : ℝ, aeval β S = 0 ∧ |β - ξ| ≤ 2 * η / |aeval ξ (derivative S)| := by
  set B : ℝ := (N : ℝ) * (2 ^ N * ∑ n ∈ Finset.range (N + 1), |ξ| ^ n) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B + 1, by linarith, fun S hS η h1 h2 h3 => ?_⟩
  set f : ℝ[X] := S.map (algebraMap ℤ ℝ) with hf
  have hfdeg : f.natDegree ≤ N := natDegree_map_le.trans hS
  have hcoef : ∀ i, |f.coeff i| ≤ S.supNorm := fun i => by
    have := S.le_supNorm i
    rw [Int.norm_eq_abs] at this
    simpa [hf, coeff_map] using this
  have hS0 : 0 ≤ S.supNorm := supNorm_nonneg S
  have hrem : ∀ t : ℝ, |t| ≤ 1 →
      |aeval (ξ + t) S - aeval ξ S - aeval ξ (derivative S) * t| ≤ (B + 1) * S.supNorm * t ^ 2 := by
    intro t ht
    have h := hgt_taylor_rem N ξ f hfdeg _ hcoef t ht
    rw [hf, derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at h
    refine h.trans ?_
    have : 0 ≤ S.supNorm * t ^ 2 := by positivity
    nlinarith
  set a := aeval ξ S with ha
  set d := aeval ξ (derivative S) with hd
  have hη : 0 ≤ η := (abs_nonneg _).trans h1
  rcases hη.eq_or_lt with hη0 | hηpos
  · subst hη0
    refine ⟨ξ, ?_, by simp⟩
    exact abs_nonpos_iff.mp h1
  · have hdpos : 0 < |d| := by linarith
    set t₀ := 2 * η / |d| with ht₀
    have ht0 : 0 ≤ t₀ := by positivity
    have ht1 : t₀ ≤ 1 := by rw [ht₀, div_le_one hdpos]; exact h3
    have hd2 : 0 < d ^ 2 := by rw [← sq_abs]; positivity
    have hsmall : (B + 1) * S.supNorm * t₀ ^ 2 < η := by
      have e : (B + 1) * S.supNorm * t₀ ^ 2 = (4 * (B + 1) * S.supNorm * η) * η / d ^ 2 := by
        rw [ht₀, div_pow, sq_abs]
        field_simp
        ring
      rw [e, div_lt_iff₀ hd2]
      linarith [mul_lt_mul_of_pos_right h2 hηpos]
    have hp := abs_le.mp (hrem t₀ (by rw [abs_of_nonneg ht0]; exact ht1))
    have hm := abs_le.mp (hrem (-t₀) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1))
    rw [neg_sq, ← sub_eq_add_neg, mul_neg] at hm
    have ha' := abs_le.mp h1
    have hdt : |d| * t₀ = 2 * η := by rw [ht₀]; field_simp
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0] at hdt
      exact hgt_ivt S ξ t₀ ht0 (Or.inl ⟨by linarith [hm.2], by linarith [hp.1]⟩)
    · rw [abs_of_neg hd0] at hdt
      exact hgt_ivt S ξ t₀ ht0 (Or.inr ⟨by linarith [hp.2], by linarith [hm.1]⟩)

/-! ### Height bounds -/

private noncomputable def hgt_D (α : ℝ) : ℕ :=
  Multiset.lcm (Multiset.map (fun i ↦ ((minpoly ℚ α).coeff i).den) (minpoly ℚ α).support.val)

private lemma hgt_height_eq (α : ℝ) : height α = (minpoly ℚ α).support.sup
    (fun i ↦ (((hgt_D α : ℕ) : ℚ) * (minpoly ℚ α).coeff i).num.natAbs) := rfl

private lemma hgt_den_dvd (α : ℝ) (i : ℕ) : ((minpoly ℚ α).coeff i).den ∣ hgt_D α := by
  by_cases hi : i ∈ (minpoly ℚ α).support
  · exact Multiset.dvd_lcm (Multiset.mem_map_of_mem _ hi)
  · rw [notMem_support_iff.mp hi]
    simp

private lemma hgt_D_ne_zero (α : ℝ) : hgt_D α ≠ 0 := by
  rw [hgt_D, Ne, Multiset.lcm_eq_zero_iff]
  intro h
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp h
  exact Rat.den_ne_zero _ hi

private lemma hgt_int (q : ℚ) (D : ℕ) (h : q.den ∣ D) : (((D : ℚ) * q).num : ℚ) = D * q := by
  obtain ⟨k, rfl⟩ := h
  have e : ((q.den * k : ℕ) : ℚ) * q = ((k * q.num : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  rw [e, Rat.num_intCast]

private lemma hgt_den_dvd_of_mul {q : ℚ} {L m : ℤ} (h : q * L = m) (hL : L ≠ 0) :
    q.den ∣ L.natAbs := by
  have hq : q = Rat.divInt m L := by
    rw [Rat.divInt_eq_div, ← h]
    field_simp
  have := Rat.den_dvd m L
  rw [← hq] at this
  exact Int.ofNat_dvd_left.mp this

private lemma hgt_num_le {q : ℚ} {D : ℕ} {L m : ℤ} (hden : q.den ∣ D) (hD : D ∣ L.natAbs)
    (hL : L ≠ 0) (h : q * L = m) : ((D : ℚ) * q).num.natAbs ≤ m.natAbs := by
  set z := ((D : ℚ) * q).num with hz_def
  have hz : (z : ℚ) = D * q := hgt_int q D hden
  have hzL : z * L = D * m := by
    have : (z : ℚ) * L = (D : ℚ) * m := by rw [hz, mul_assoc, h]
    exact_mod_cast this
  have h1 := congrArg Int.natAbs hzL
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hLpos : 0 < L.natAbs := Int.natAbs_pos.mpr hL
  have hDle : D ≤ L.natAbs := Nat.le_of_dvd hLpos hD
  have : z.natAbs * L.natAbs ≤ m.natAbs * L.natAbs := by
    rw [h1, mul_comm m.natAbs]
    exact Nat.mul_le_mul_right _ hDle
  exact Nat.le_of_mul_le_mul_right this hLpos

private lemma hgt_one_le_height (β : ℝ) (hβ : IsAlgebraic ℚ β) : 1 ≤ height β := by
  rw [hgt_height_eq]
  have hmon := minpoly.monic hβ.isIntegral
  have hmem : (minpoly ℚ β).natDegree ∈ (minpoly ℚ β).support :=
    natDegree_mem_support_of_ne_zero hmon.ne_zero
  refine le_trans ?_ (Finset.le_sup (f := fun i ↦
    (((hgt_D β : ℕ) : ℚ) * (minpoly ℚ β).coeff i).num.natAbs) hmem)
  simp only [coeff_natDegree, hmon.leadingCoeff, mul_one, Rat.num_natCast, Int.natAbs_natCast]
  exact Nat.one_le_iff_ne_zero.mpr (hgt_D_ne_zero β)

private lemma hgt_height_le (β : ℝ) (hβ : IsAlgebraic ℚ β) (F : ℤ[X])
    (hL : F.leadingCoeff ≠ 0)
    (hcoef : ∀ i, (minpoly ℚ β).coeff i * (F.leadingCoeff : ℚ) = (F.coeff i : ℚ)) :
    (height β : ℝ) ≤ F.supNorm := by
  rw [hgt_height_eq]
  have hp0 : minpoly ℚ β ≠ 0 := minpoly.ne_zero hβ.isIntegral
  obtain ⟨i, -, heq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp0)
    (fun i ↦ (((hgt_D β : ℕ) : ℚ) * (minpoly ℚ β).coeff i).num.natAbs)
  rw [heq]
  have hD : hgt_D β ∣ F.leadingCoeff.natAbs := by
    rw [hgt_D, Multiset.lcm_dvd]
    intro b hb
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hb
    exact hgt_den_dvd_of_mul (hcoef j) hL
  have h := hgt_num_le (hgt_den_dvd β i) hD hL (hcoef i)
  calc ((((hgt_D β : ℕ) : ℚ) * (minpoly ℚ β).coeff i).num.natAbs : ℝ)
      ≤ ((F.coeff i).natAbs : ℝ) := by exact_mod_cast h
    _ = ‖F.coeff i‖ := by rw [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ F.supNorm := F.le_supNorm i

private lemma hgt_irred_factor (P : ℤ[X]) (hP : P ≠ 0) (β : ℝ) (hβ : aeval β P = 0) :
    ∃ F : ℤ[X], Irreducible F ∧ F ∣ P ∧ aeval β F = 0 := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  have h0 : aeval β (UniqueFactorizationMonoid.factors P).prod = 0 := by
    have := congrArg (aeval β) hu
    rw [map_mul, hβ] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (u.isUnit.map (aeval β)).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at h0
  obtain ⟨F, hF, hFβ⟩ := Multiset.mem_map.mp h0
  exact ⟨F, UniqueFactorizationMonoid.irreducible_of_factor F hF,
    UniqueFactorizationMonoid.dvd_of_mem_factors hF, hFβ⟩

private theorem height_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ n →
    ∀ β : ℝ, aeval β P = 0 →
    IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧ 1 ≤ (height β : ℝ) ∧
      (height β : ℝ) ≤ C * P.supNorm := by
  obtain ⟨G, hG, hgel⟩ := gelfond n
  refine ⟨G, by linarith, fun P hP hn β hβ => ?_⟩
  obtain ⟨F, hFirr, hFdvd, hFβ⟩ := hgt_irred_factor P hP β hβ
  have hFdeg : F.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hFβ
    have hc : F.coeff 0 = 0 := by simpa using hFβ
    apply hFirr.ne_zero
    rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]
  have hFprim := hFirr.isPrimitive hFdeg
  have hFirrQ : Irreducible (F.map (algebraMap ℤ ℚ)) :=
    (hFprim.irreducible_iff_irreducible_map_fraction_map).mp hFirr
  have hFβQ : aeval β (F.map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap]; exact hFβ
  have hmin := minpoly.eq_of_irreducible hFirrQ hFβQ
  have halg : IsAlgebraic ℚ β := ⟨_, hFirrQ.ne_zero, hFβQ⟩
  have hL : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hFirr.ne_zero
  have hcoef : ∀ i, (minpoly ℚ β).coeff i * (F.leadingCoeff : ℚ) = (F.coeff i : ℚ) := by
    intro i
    rw [← hmin, coeff_mul_C, coeff_map,
      leadingCoeff_map_of_injective (algebraMap ℤ ℚ).injective_int]
    simp only [algebraMap_int_eq, eq_intCast]
    have : (F.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hL
    field_simp
  have hdegF : F.natDegree ≤ n := (natDegree_le_of_dvd hFdvd hP).trans hn
  refine ⟨halg, ?_, by exact_mod_cast hgt_one_le_height β halg, ?_⟩
  · exact (natDegree_le_of_dvd (minpoly.dvd ℚ β hFβQ) hFirrQ.ne_zero).trans
      (natDegree_map_le.trans hdegF)
  · exact (hgt_height_le β halg F hL hcoef).trans (hgel F P hP hn hFdvd)

private lemma hgt_poly (n : ℕ) (β : ℝ) (hβ : IsAlgebraic ℚ β)
    (hn : (minpoly ℚ β).natDegree ≤ n) :
    ∃ Q : ℤ[X], Q.natDegree ≤ n ∧ (∀ j, (Q.coeff j).natAbs ≤ height β) ∧ Q ≠ 0 ∧
      aeval β Q = 0 := by
  classical
  set p := minpoly ℚ β with hp
  set D := hgt_D β with hD
  set Q : ℤ[X] := ∑ i ∈ Finset.range (n + 1), monomial i (((D : ℚ) * p.coeff i).num) with hQ
  have hcoeffQ : ∀ j, Q.coeff j = ((D : ℚ) * p.coeff j).num := by
    intro j
    rw [hQ, finsetSum_coeff]
    simp only [coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · have : p.coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have := Finset.mem_range.not.mp hj
        omega
      rw [this, mul_zero, Rat.num_zero]
  have hmap : Q.map (algebraMap ℤ ℚ) = C (D : ℚ) * p := by
    ext j
    rw [coeff_map, hcoeffQ, coeff_C_mul, algebraMap_int_eq, eq_intCast]
    exact hgt_int _ _ (hgt_den_dvd β j)
  have hp0 : p ≠ 0 := minpoly.ne_zero hβ.isIntegral
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · intro j
    rw [hcoeffQ, hgt_height_eq]
    by_cases hj : j ∈ p.support
    · exact Finset.le_sup (f := fun i ↦ (((D : ℕ) : ℚ) * p.coeff i).num.natAbs) hj
    · rw [notMem_support_iff.mp hj, mul_zero, Rat.num_zero, Int.natAbs_zero]
      exact Nat.zero_le _
  · intro h
    have := congrArg (Polynomial.map (algebraMap ℤ ℚ)) h
    rw [hmap, Polynomial.map_zero, mul_eq_zero, C_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h1 | h1
    · exact hgt_D_ne_zero β h1
    · exact hp0 h1
  · rw [← aeval_map_algebraMap ℚ β Q, hmap, aeval_mul, hp, minpoly.aeval, mul_zero]

private theorem far_of_height_le (n : ℕ) (ξ : ℝ) (hξ : Transcendental ℚ ξ) (B : ℝ) :
    ∃ ρ > 0, ∀ β : ℝ, IsAlgebraic ℚ β → (minpoly ℚ β).natDegree ≤ n → (height β : ℝ) ≤ B →
      ρ ≤ |ξ - β| := by
  set T : Set ℝ := {β | IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧ (height β : ℝ) ≤ B}
    with hT
  set m : ℕ := ⌊B⌋₊ with hm
  set Box := {Q : ℤ[X] | Q.natDegree ≤ n ∧ Q.supNorm ≤ (m : ℝ)} with hBox
  have hBoxf : Box.Finite := finite_bdd n m
  have hsub : T ⊆ ⋃ Q ∈ Box, Q.rootSet ℝ := by
    rintro β ⟨hβ, hn, hB⟩
    obtain ⟨Q, hQn, hQc, hQ0, hQβ⟩ := hgt_poly n β hβ hn
    have hhm : height β ≤ m := Nat.le_floor hB
    have hQbox : Q ∈ Box := by
      refine ⟨hQn, ?_⟩
      obtain ⟨i, hi⟩ := Q.exists_eq_supNorm
      rw [hi, Int.norm_eq_abs]
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hQc i).trans hhm
    exact Set.mem_biUnion hQbox ((mem_rootSet).mpr ⟨hQ0, hQβ⟩)
  have hTf : T.Finite := (hBoxf.biUnion fun Q _ => rootSet_finite Q ℝ).subset hsub
  have hξT : ξ ∉ T := fun h => hξ h.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hTf.isClosed.isOpen_compl ξ hξT
  refine ⟨ε, hε, fun β hβ hn hB => ?_⟩
  have hβT : β ∈ T := ⟨hβ, hn, hB⟩
  by_contra hlt
  push Not at hlt
  have hmem : β ∈ Metric.ball ξ ε := by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hlt
  exact hball hmem hβT

/-- Removing a nonzero integer factor does not increase `|P(ξ)|` or `‖P‖` and preserves degree. -/
private lemma wirs_mul_C (ξ : ℝ) {P R : ℤ[X]} {d : ℤ} (hPR : P = R * C d) (hd : d ≠ 0) :
    |aeval ξ R| ≤ |aeval ξ P| ∧ R.supNorm ≤ P.supNorm ∧ R.natDegree = P.natDegree := by
  have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  subst hPR
  refine ⟨?_, ?_, (natDegree_mul_C hd).symm⟩
  · rw [aeval_mul, aeval_C, algebraMap_int_eq, eq_intCast, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hd1
  · obtain ⟨i, hi⟩ := exists_eq_supNorm R
    rw [hi]
    refine le_trans ?_ (le_supNorm _ i)
    rw [coeff_mul_C, Int.norm_eq_abs, Int.norm_eq_abs, Int.cast_mul, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hd1

/-- The product of the quantities `‖f‖ ^ ω * |f(ξ)|` over a multiset. -/
private lemma wirs_prod_eq (ξ ω : ℝ) (s : Multiset ℤ[X]) :
    (s.map fun f => f.supNorm ^ ω * |aeval ξ f|).prod =
      (s.map supNorm).prod ^ ω * |aeval ξ s.prod| := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons, map_mul, abs_mul,
      Real.mul_rpow (supNorm_nonneg a) (Multiset.prod_map_nonneg fun f _ => supNorm_nonneg f)]
    ring

/-- A finite set on which a function is positive has a uniform lower bound in `(0, 1]`. -/
private lemma wirs_fin_pos {α : Type*} {T : Set α} (hT : T.Finite) (v : α → ℝ)
    (hv : ∀ a ∈ T, 0 < v a) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ a ∈ T, t ≤ v a := by
  classical
  set F : Finset ℝ := insert 1 (hT.toFinset.image v)
  have hF : F.Nonempty := Finset.insert_nonempty _ _
  refine ⟨F.min' hF, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun a ha => ?_⟩
  · have hmem := Finset.min'_mem F hF
    rcases Finset.mem_insert.1 hmem with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨a, ha, h'⟩ := Finset.mem_image.1 h
      rw [← h']
      exact hv a (hT.mem_toFinset.1 ha)
  · exact Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hT.mem_toFinset.2 ha)))

private theorem exists_irreducible_good (n : ℕ) (ξ : ℝ) (hξ : Transcendental ℚ ξ) (ω s : ℝ)
    (hωs : ω < s) (hω : 0 ≤ ω)
    (hinf : {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧
      |aeval ξ P| ≤ P.supNorm ^ (-s)}.Infinite) (B : ℝ) :
    ∃ P : ℤ[X], Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n ∧ B < P.supNorm ∧
      |aeval ξ P| ≤ P.supNorm ^ (-ω) := by
  classical
  set v : ℤ[X] → ℝ := fun f => f.supNorm ^ ω * |aeval ξ f|
  have hvpos : ∀ Q : ℤ[X], Q ≠ 0 → 0 < v Q := fun Q hQ =>
    mul_pos (Real.rpow_pos_of_pos (one_pos.trans_le (one_le_supNorm_int hQ)) _)
      (abs_pos.2 (aeval_ne_zero_of_transcendental hξ hQ))
  have hT : {Q : ℤ[X] | Q ≠ 0 ∧ Q.natDegree ≤ n ∧ Q.supNorm ≤ B}.Finite :=
    (finite_bdd n B).subset fun Q hQ => ⟨hQ.2.1, hQ.2.2⟩
  obtain ⟨t, ht0, ht1, htT⟩ := wirs_fin_pos hT v fun Q hQ => hvpos Q hQ.1
  obtain ⟨G, hG1, hG⟩ := gelfond_prod n
  have hG0 : 0 < G ^ ω := Real.rpow_pos_of_pos (one_pos.trans_le hG1) _
  have hc : 0 < t ^ n / G ^ ω := div_pos (pow_pos ht0 n) hG0
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop (sub_pos.2 hωs)).eventually (gt_mem_nhds hc))
  obtain ⟨P, ⟨hP0, hPn, hPs⟩, hPK⟩ : ∃ P ∈ {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧
      |aeval ξ P| ≤ P.supNorm ^ (-s)}, max K 1 < P.supNorm := by
    by_contra h
    push Not at h
    exact hinf ((finite_bdd n (max K 1)).subset fun P hP => ⟨hP.2.1, h P hP⟩)
  have hPpos : 0 < P.supNorm := one_pos.trans_le (one_le_supNorm_int hP0)
  -- primitive part and its factorisation
  set Q := P.primPart with hQ_def
  have hQ0 : Q ≠ 0 := primPart_ne_zero P
  have hQprim : Q.IsPrimitive := isPrimitive_primPart P
  set fs := UniqueFactorizationMonoid.factors Q
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ0
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hd : P.content * c ≠ 0 := mul_ne_zero (content_eq_zero_iff.not.2 hP0) hc.ne_zero
  have hPeq : P = fs.prod * C (P.content * c) := by
    conv_lhs => rw [eq_C_content_mul_primPart P, ← hQ_def, ← hu, ← hcu]
    rw [C_mul]
    ring
  obtain ⟨hev, hsup, hdeg⟩ := wirs_mul_C ξ hPeq hd
  have hprod0 : fs.prod ≠ 0 := by
    intro h
    rw [h, zero_mul] at hPeq
    exact hP0 hPeq
  have hfac : ∀ f ∈ fs, Irreducible f ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ n := by
    intro f hf
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor f hf
    refine ⟨hirr, ?_, ?_⟩
    · by_contra h0
      push Not at h0
      have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      have hdvd : C (f.coeff 0) ∣ Q := hfC ▸ UniqueFactorizationMonoid.dvd_of_mem_factors hf
      exact hirr.not_isUnit (hfC ▸ (hQprim _ hdvd).map C)
    · exact (natDegree_le_of_dvd (Multiset.dvd_prod hf) hprod0).trans (hdeg.trans_le hPn)
  have hcard : Multiset.card fs ≤ n := by
    have hsum : fs.prod.natDegree = (fs.map natDegree).sum :=
      natDegree_multiset_prod fs fun h => hprod0 (Multiset.prod_eq_zero h)
    have hle : Multiset.card fs • 1 ≤ (fs.map natDegree).sum := by
      rw [← Multiset.card_map natDegree fs]
      exact Multiset.card_nsmul_le_sum fun x hx => by
        obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hx
        exact (hfac f hf).2.1
    rw [smul_eq_mul, mul_one] at hle
    omega
  -- the product of the `v`-values over the factors is small
  have hV : (fs.map v).prod < t ^ n := by
    have hgel := hG fs hprod0 (hdeg.trans_le hPn)
    have h1 : (fs.map supNorm).prod ^ ω ≤ (G * P.supNorm) ^ ω :=
      Real.rpow_le_rpow (Multiset.prod_map_nonneg fun f _ => supNorm_nonneg f)
        (hgel.trans (mul_le_mul_of_nonneg_left hsup (by linarith))) hω
    have h2 : |aeval ξ fs.prod| ≤ P.supNorm ^ (-s) := hev.trans hPs
    have h3 : P.supNorm ^ (-(s - ω)) < t ^ n / G ^ ω := hK _ ((le_max_left _ _).trans hPK.le)
    have h4 : (G * P.supNorm) ^ ω * P.supNorm ^ (-s) = G ^ ω * P.supNorm ^ (-(s - ω)) := by
      rw [Real.mul_rpow (by linarith) hPpos.le, mul_assoc, ← Real.rpow_add hPpos]
      ring_nf
    calc (fs.map v).prod = (fs.map supNorm).prod ^ ω * |aeval ξ fs.prod| :=
          wirs_prod_eq ξ ω fs
      _ ≤ (G * P.supNorm) ^ ω * P.supNorm ^ (-s) :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
      _ = G ^ ω * P.supNorm ^ (-(s - ω)) := h4
      _ < t ^ n := by
          rw [lt_div_iff₀ hG0] at h3
          linarith
  -- some factor has a small `v`-value
  by_contra hno
  push Not at hno
  have hall : ∀ f ∈ fs, t ≤ v f := by
    intro f hf
    obtain ⟨hirr, h1, hn⟩ := hfac f hf
    by_cases hB : f.supNorm ≤ B
    · exact htT f ⟨hirr.ne_zero, hn, hB⟩
    · have hlt := hno f hirr h1 hn (lt_of_not_ge hB)
      have hfpos : 0 < f.supNorm := one_pos.trans_le (one_le_supNorm_int hirr.ne_zero)
      have hpow : 0 < f.supNorm ^ ω := Real.rpow_pos_of_pos hfpos ω
      rw [Real.rpow_neg hfpos.le, inv_lt_iff_one_lt_mul₀' hpow] at hlt
      exact ht1.trans hlt.le
  have hlow : t ^ Multiset.card fs ≤ (fs.map v).prod := by
    have := Multiset.prod_map_le_prod_map₀ (fun _ => t) v (fun _ _ => ht0.le) hall
    rwa [Multiset.map_const', Multiset.prod_replicate] at this
  have := pow_le_pow_of_le_one ht0.le ht1 hcard
  linarith

private theorem supNorm_X_pow_mul (t : ℕ) (P : ℤ[X]) :
    ((X : ℤ[X]) ^ t * P).supNorm = P.supNorm := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := ((X : ℤ[X]) ^ t * P).exists_eq_supNorm
    rw [hj, coeff_X_pow_mul']
    split_ifs
    · exact P.le_supNorm _
    · simpa using P.supNorm_nonneg
  · obtain ⟨j, hj⟩ := P.exists_eq_supNorm
    rw [hj, ← coeff_X_pow_mul P t j, mul_comm]
    exact le_supNorm _ _

private theorem prop51R (n : ℕ) (hn : 2 ≤ n) (ξ : ℝ) (hξ : Transcendental ℚ ξ) (k : ℕ) (hk2 : 2 ≤ k)
    (hkn : k ≤ n + 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℕ → ℤ[X], (∀ i < k, (P i).natDegree ≤ n) →
      LinearIndependent ℝ (fun i : Fin k => (P i).map (Int.castRingHom ℝ)) →
      IsCoprime ((P 0).map (Int.castRingHom ℝ)) ((P 1).map (Int.castRingHom ℝ)) →
      (∀ i j, i ≤ j → j < k → (P i).supNorm ≤ (P j).supNorm) →
      ∀ δ Pr : ℝ, 0 < δ → (∀ i < k, |aeval ξ (P i)| ≤ δ) →
      (P 1).supNorm ^ (2 * n + 3 - 2 * k) * ∏ i ∈ Finset.Ico 2 k, (P i).supNorm ≤ Pr →
      K * δ ^ 3 * Pr ^ 2 < 1 → K * δ ^ 2 * Pr < min 1 |ξ| →
      ∃ i < k, ∃ β : ℝ, aeval β (P i) = 0 ∧ β ≠ ξ ∧
        |ξ - β| ≤ K * δ ^ 2 * Pr / (P i).supNorm := by
  set N := 2 * n + 1 - k with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNc : 2 * n + 2 - k = N + 1 := by omega
  obtain ⟨KD, hKD, hdet⟩ := det_bound N hN1 ξ
  obtain ⟨K₂, hK₂, hroot⟩ := real_root_near N ξ
  set Bξ : ℝ := max 1 |ξ| ^ N with hBξ
  have hBξ1 : 1 ≤ Bξ := one_le_pow₀ (le_max_left _ _)
  set K₁ : ℝ := KD * Bξ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨4 * K₂ * Bξ * K₁ ^ 2 + 2 * Bξ * K₁ + 1, by positivity, ?_⟩
  intro P hdeg hli hcop hmono δ Pr hδ hval hPr hsmall1 hsmall2
  set H : ℕ → ℝ := fun i => (P i).supNorm with hH
  have hP0 : P 0 ≠ 0 := by
    have := hli.ne_zero ⟨0, by omega⟩
    intro h
    apply this
    simp [h]
  have hH0 : 1 ≤ H 0 := one_le_supNorm_int hP0
  obtain ⟨src, sh, hsrc, hsh, hliS, hprod⟩ :=
    resultant_basis n k hk2 hkn P hdeg hli hcop H hH0 hmono
  set e : Fin (N + 1) ≃ Fin (2 * n + 2 - k) := finCongr hNc.symm with he
  set S : Fin (N + 1) → ℤ[X] := fun r => (X : ℤ[X]) ^ (sh (e r)) * P (src (e r)) with hS
  have hSdeg : ∀ r, (S r).natDegree ≤ N := by
    intro r
    have h1 := hsh (e r)
    calc (S r).natDegree ≤ (X ^ (sh (e r)) : ℤ[X]).natDegree + (P (src (e r))).natDegree :=
          natDegree_mul_le
      _ ≤ sh (e r) + (P (src (e r))).natDegree := by
          gcongr
          exact natDegree_X_pow_le _
      _ ≤ N := by omega
  have hSli : LinearIndependent ℝ (fun r => (S r).map (Int.castRingHom ℝ)) :=
    hliS.comp e e.injective
  have hSnorm : ∀ r, (S r).supNorm = H (src (e r)) := fun r => supNorm_X_pow_mul _ _
  have hSge : ∀ r, H 0 ≤ (S r).supNorm := fun r => by
    rw [hSnorm]
    exact hmono 0 _ (Nat.zero_le _) (hsrc _)
  have hSpos : ∀ r, 0 < (S r).supNorm := fun r => by linarith [hSge r]
  have hSval : ∀ r, |aeval ξ (S r)| ≤ Bξ * δ := by
    intro r
    have ht : sh (e r) ≤ N := by have := hsh (e r); omega
    rw [hS]
    simp only [map_mul, map_pow, aeval_X, abs_mul, abs_pow]
    have h1 : |ξ| ^ sh (e r) ≤ Bξ :=
      (pow_le_pow_left₀ (abs_nonneg ξ) (le_max_right 1 |ξ|) _).trans
        (pow_le_pow_right₀ (le_max_left 1 |ξ|) ht)
    have h2 := hval (src (e r)) (hsrc _)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hprodS : ∏ r, (S r).supNorm ≤ H 0 * Pr := by
    have h1 : ∏ r, (S r).supNorm = ∏ r, H (src r) := by
      simp_rw [hSnorm]
      exact Equiv.prod_comp e (fun r => H (src r))
    rw [h1]
    refine hprod.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hPr (by positivity)
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ
    (fun r => |aeval ξ (derivative (S r))| / (S r).supNorm) Finset.univ_nonempty
  set ρ := |aeval ξ (derivative (S l₀))| / (S l₀).supNorm with hρ
  have hder : ∀ r, |aeval ξ (derivative (S r))| ≤ ρ * (S r).supNorm := fun r =>
    (div_le_iff₀ (hSpos r)).mp (hl₀ r (Finset.mem_univ _))
  have hρ0 : 0 ≤ ρ := div_nonneg (abs_nonneg _) (hSpos l₀).le
  have hu0 : ∀ r, |aeval ξ (S r)| ≤ Bξ * δ / H 0 * (S r).supNorm := by
    intro r
    calc |aeval ξ (S r)| ≤ Bξ * δ := hSval r
      _ = Bξ * δ / H 0 * H 0 := by field_simp
      _ ≤ Bξ * δ / H 0 * (S r).supNorm := by gcongr; exact hSge r
  have hD := hdet S hSdeg hSli (Bξ * δ / H 0) ρ (by positivity) hρ0 hu0 hder
  have hkey : 1 ≤ K₁ * δ * ρ * Pr := by
    calc (1 : ℝ) ≤ KD * (Bξ * δ / H 0) * ρ * ∏ j, (S j).supNorm := hD
      _ ≤ KD * (Bξ * δ / H 0) * ρ * (H 0 * Pr) := by gcongr
      _ = K₁ * δ * ρ * Pr := by rw [hK₁]; field_simp
  have hρpos : 0 < ρ := by
    rcases hρ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hkey; simp at hkey; linarith
  have hPrpos : 0 < Pr := by
    by_contra h
    push Not at h
    have : K₁ * δ * ρ * Pr ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  set Sl := S l₀ with hSl
  have hSl1 : 1 ≤ Sl.supNorm := hH0.trans (hSge l₀)
  have hSlder : |aeval ξ (derivative Sl)| = ρ * Sl.supNorm := by
    rw [hρ]; field_simp [(hSpos l₀).ne']
  set c : ℝ := 4 * K₂ * Bξ * K₁ ^ 2 + 2 * Bξ * K₁ + 1 with hc
  have hc1 : 2 * Bξ * K₁ ≤ c := by
    have : 0 ≤ 4 * K₂ * Bξ * K₁ ^ 2 := by positivity
    linarith
  have hc2 : 4 * K₂ * Bξ * K₁ ^ 2 ≤ c := by
    have : 0 ≤ 2 * Bξ * K₁ := by positivity
    linarith
  have hδPr : 0 ≤ δ ^ 2 * Pr := mul_nonneg (by positivity) hPrpos.le
  have hcond1 : 4 * K₂ * Sl.supNorm * (Bξ * δ) < (aeval ξ (derivative Sl)) ^ 2 := by
    rw [← sq_abs, hSlder]
    have hA : 4 * K₂ * Bξ * K₁ ^ 2 * δ ^ 3 * Pr ^ 2 < 1 := by
      have : 4 * K₂ * Bξ * K₁ ^ 2 * (δ ^ 3 * Pr ^ 2) ≤ c * (δ ^ 3 * Pr ^ 2) :=
        mul_le_mul_of_nonneg_right hc2 (by positivity)
      have h' : c * δ ^ 3 * Pr ^ 2 < 1 := hsmall1
      nlinarith
    have hB : 4 * K₂ * Bξ * δ < ρ ^ 2 := by
      have h1 : 4 * K₂ * Bξ * δ ≤ 4 * K₂ * Bξ * δ * (K₁ * δ * ρ * Pr) ^ 2 := by
        have : 1 ≤ (K₁ * δ * ρ * Pr) ^ 2 := one_le_pow₀ hkey
        exact le_mul_of_one_le_right (by positivity) this
      have h2 : 4 * K₂ * Bξ * δ * (K₁ * δ * ρ * Pr) ^ 2 =
          (4 * K₂ * Bξ * K₁ ^ 2 * δ ^ 3 * Pr ^ 2) * ρ ^ 2 := by ring
      have h3 : (4 * K₂ * Bξ * K₁ ^ 2 * δ ^ 3 * Pr ^ 2) * ρ ^ 2 < ρ ^ 2 :=
        mul_lt_of_lt_one_left (pow_pos hρpos 2) hA
      linarith
    have h4 : 4 * K₂ * Sl.supNorm * (Bξ * δ) = (4 * K₂ * Bξ * δ) * Sl.supNorm := by ring
    rw [h4]
    calc (4 * K₂ * Bξ * δ) * Sl.supNorm < ρ ^ 2 * Sl.supNorm := by
          exact mul_lt_mul_of_pos_right hB (by linarith)
      _ ≤ (ρ * Sl.supNorm) ^ 2 := by
          rw [mul_pow, sq Sl.supNorm, ← mul_assoc]
          exact le_mul_of_one_le_right (by positivity) hSl1
  have hsm2 : 2 * Bξ * K₁ * δ ^ 2 * Pr < 1 := by
    have h1 : 2 * Bξ * K₁ * (δ ^ 2 * Pr) ≤ c * (δ ^ 2 * Pr) := mul_le_mul_of_nonneg_right hc1 hδPr
    have h2 : c * δ ^ 2 * Pr < 1 := lt_of_lt_of_le hsmall2 (min_le_left _ _)
    nlinarith
  have hX : 1 ≤ K₁ * δ * ρ * Pr := hkey
  have hcond2 : 2 * (Bξ * δ) ≤ |aeval ξ (derivative Sl)| := by
    rw [hSlder]
    have h1 : 2 * (Bξ * δ) ≤ 2 * (Bξ * δ) * (K₁ * δ * ρ * Pr) :=
      le_mul_of_one_le_right (by positivity) hX
    have h2 : 2 * (Bξ * δ) * (K₁ * δ * ρ * Pr) = (2 * Bξ * K₁ * δ ^ 2 * Pr) * ρ := by ring
    have h3 : (2 * Bξ * K₁ * δ ^ 2 * Pr) * ρ ≤ ρ := mul_le_of_le_one_left hρ0 hsm2.le
    have h5 : ρ ≤ ρ * Sl.supNorm := le_mul_of_one_le_right hρ0 hSl1
    linarith
  obtain ⟨β, hβ, hβξ⟩ := hroot Sl (hSdeg l₀) (Bξ * δ) (hSval l₀) hcond1 hcond2
  have hdist : |ξ - β| ≤ c * δ ^ 2 * Pr / Sl.supNorm := by
    rw [abs_sub_comm]
    refine hβξ.trans ?_
    rw [hSlder, div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : 2 * (Bξ * δ) * Sl.supNorm ≤ 2 * (Bξ * δ) * Sl.supNorm * (K₁ * δ * ρ * Pr) :=
      le_mul_of_one_le_right (by positivity) hX
    have h2 : 2 * (Bξ * δ) * Sl.supNorm * (K₁ * δ * ρ * Pr) =
        (2 * Bξ * K₁) * (δ ^ 2 * Pr) * (ρ * Sl.supNorm) := by ring
    have h3 : (2 * Bξ * K₁) * (δ ^ 2 * Pr) * (ρ * Sl.supNorm) ≤
        c * (δ ^ 2 * Pr) * (ρ * Sl.supNorm) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hδPr) (by positivity)
    have h4 : c * (δ ^ 2 * Pr) * (ρ * Sl.supNorm) = c * δ ^ 2 * Pr * (ρ * Sl.supNorm) := by ring
    linarith
  have hβ0 : β ≠ 0 := by
    intro h0
    have h1 : |ξ - β| ≤ c * δ ^ 2 * Pr :=
      hdist.trans (div_le_self (mul_nonneg (by positivity) hPrpos.le) hSl1)
    have h2 := lt_of_lt_of_le hsmall2 (min_le_right _ _)
    rw [h0, sub_zero] at h1
    linarith
  have hPβ : aeval β (P (src (e l₀))) = 0 := by
    have : aeval β Sl = β ^ sh (e l₀) * aeval β (P (src (e l₀))) := by
      rw [hSl, hS]; simp
    rw [this] at hβ
    exact (mul_eq_zero.mp hβ).resolve_left (pow_ne_zero _ hβ0)
  have hPne : P (src (e l₀)) ≠ 0 := by
    have := hli.ne_zero ⟨src (e l₀), hsrc _⟩
    intro h
    apply this
    simp [h]
  refine ⟨src (e l₀), hsrc _, β, hPβ, ?_, ?_⟩
  · intro hβξ'
    rw [hβξ'] at hPβ
    exact aeval_ne_zero_of_transcendental hξ hPne hPβ
  · have : Sl.supNorm = (P (src (e l₀))).supNorm := hSnorm l₀
    rw [← this]
    exact hdist

/-- The weighted norm `max (‖P‖, T |P(ξ)|)`. -/
private noncomputable def Np (ξ T : ℝ) (P : ℤ[X]) : ℝ := max P.supNorm (T * |aeval ξ P|)

private theorem exists_min (n : ℕ) (ξ T : ℝ) : ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ n ∧
    ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ n → Np ξ T Q ≤ Np ξ T P := by
  set s := {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧ P.supNorm ≤ Np ξ T 1} with hs
  have hfin : s.Finite := (finite_bdd n (Np ξ T 1)).subset fun P hP => ⟨hP.2.1, hP.2.2⟩
  have h1 : (1 : ℤ[X]) ∈ s := ⟨one_ne_zero, by simp, le_max_left _ _⟩
  obtain ⟨Q, hQs, hQ⟩ := Set.exists_min_image s (Np ξ T) hfin ⟨1, h1⟩
  refine ⟨Q, hQs.1, hQs.2.1, fun P hP hPn => ?_⟩
  by_cases hPs : P.supNorm ≤ Np ξ T 1
  · exact hQ P ⟨hP, hPn, hPs⟩
  · push Not at hPs
    calc Np ξ T Q ≤ Np ξ T 1 := hQ 1 h1
      _ ≤ P.supNorm := hPs.le
      _ ≤ Np ξ T P := le_max_left _ _

/-- The first minimum. -/
private noncomputable def mm (n : ℕ) (ξ T : ℝ) : ℝ := Np ξ T (exists_min n ξ T).choose

private theorem mm_spec (n : ℕ) (ξ T : ℝ) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ n ∧ Np ξ T Q = mm n ξ T :=
  ⟨_, (exists_min n ξ T).choose_spec.1, (exists_min n ξ T).choose_spec.2.1, rfl⟩

private theorem mm_le (n : ℕ) (ξ T : ℝ) {P : ℤ[X]} (hP : P ≠ 0) (hPn : P.natDegree ≤ n) :
    mm n ξ T ≤ Np ξ T P := (exists_min n ξ T).choose_spec.2.2 P hP hPn

private theorem one_le_Np (ξ T : ℝ) {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ Np ξ T P :=
  (one_le_supNorm_int hP).trans (le_max_left _ _)

private theorem one_le_mm (n : ℕ) (ξ T : ℝ) : 1 ≤ mm n ξ T := by
  obtain ⟨Q, hQ, -, hQe⟩ := mm_spec n ξ T
  rw [← hQe]; exact one_le_Np ξ T hQ

private theorem Np_mono (ξ : ℝ) {T T' : ℝ} (h : T ≤ T') (P : ℤ[X]) : Np ξ T P ≤ Np ξ T' P :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_right h (abs_nonneg _))

private theorem Np_le_div_mul (ξ : ℝ) {T T' : ℝ} (hT : 0 < T) (h : T ≤ T') (P : ℤ[X]) :
    Np ξ T' P ≤ T' / T * Np ξ T P := by
  have hr : 1 ≤ T' / T := (one_le_div hT).mpr h
  unfold Np
  apply max_le
  · exact (le_max_left _ _).trans (le_mul_of_one_le_left (le_max_of_le_left
      (supNorm_nonneg _)) hr)
  · calc T' * |aeval ξ P| = T' / T * (T * |aeval ξ P|) := by field_simp
      _ ≤ T' / T * max P.supNorm (T * |aeval ξ P|) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

private theorem mm_mono (n : ℕ) (ξ : ℝ) {T T' : ℝ} (h : T ≤ T') : mm n ξ T ≤ mm n ξ T' := by
  obtain ⟨Q, hQ, hQn, hQe⟩ := mm_spec n ξ T'
  rw [← hQe]
  exact (mm_le n ξ T hQ hQn).trans (Np_mono ξ h Q)

private theorem mm_le_div_mul (n : ℕ) (ξ : ℝ) {T T' : ℝ} (hT : 0 < T) (h : T ≤ T') :
    mm n ξ T' ≤ T' / T * mm n ξ T := by
  obtain ⟨Q, hQ, hQn, hQe⟩ := mm_spec n ξ T
  rw [← hQe]
  exact (mm_le n ξ T' hQ hQn).trans (Np_le_div_mul ξ hT h Q)

private theorem mm_unbounded (n : ℕ) (ξ : ℝ) (hξ : Transcendental ℚ ξ) (B : ℝ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ ≤ T → B < mm n ξ T := by
  set s := {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧ P.supNorm ≤ B} with hs
  have hfin : s.Finite := (finite_bdd n B).subset fun P hP => ⟨hP.2.1, hP.2.2⟩
  obtain ⟨μ, hμ, hμs⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ P ∈ s, μ ≤ |aeval ξ P| := by
    rcases s.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨Q, hQs, hQ⟩ := Set.exists_min_image s (fun P => |aeval ξ P|) hfin hne
      exact ⟨|aeval ξ Q|, abs_pos.mpr (aeval_ne_zero_of_transcendental hξ hQs.1), hQ⟩
  refine ⟨(|B| + 1) / μ, by positivity, fun T hT => ?_⟩
  obtain ⟨Q, hQ, hQn, hQe⟩ := mm_spec n ξ T
  rw [← hQe]
  by_cases hQB : Q.supNorm ≤ B
  · have h1 := hμs Q ⟨hQ, hQn, hQB⟩
    have h2 : |B| + 1 ≤ T * μ := by
      rw [div_le_iff₀ hμ] at hT; linarith
    have h3 : T * μ ≤ T * |aeval ξ Q| := by
      have hT0 : 0 ≤ T := le_trans (by positivity) hT
      exact mul_le_mul_of_nonneg_left h1 hT0
    calc B < |B| + 1 := by linarith [le_abs_self B]
      _ ≤ T * |aeval ξ Q| := h2.trans h3
      _ ≤ Np ξ T Q := le_max_right _ _
  · push Not at hQB
    exact hQB.trans_le (le_max_left _ _)

/-- Level lemma: for transcendental `ξ`, every level `c ≥ 1` is attained by the first minimum at
a parameter `T ≥ 1` where some minimiser `Q` has `‖Q‖ ≤ T |Q(ξ)|`. -/
private theorem level (n : ℕ) (ξ : ℝ) (hξ : Transcendental ℚ ξ) {c : ℝ} (hc : 1 ≤ c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ n ∧ Np ξ T Q = c ∧
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ n → c ≤ Np ξ T P) ∧ Q.supNorm ≤ T * |aeval ξ Q| := by
  set s := {T : ℝ | 1 ≤ T ∧ mm n ξ T ≤ c} with hs
  obtain ⟨T₀, hT₀, hT₀s⟩ := mm_unbounded n ξ hξ c
  have hNp11 : Np ξ 1 1 = 1 := by
    have h1 : (1 : ℤ[X]).supNorm = 1 := by rw [← C_1, supNorm_C, norm_one]
    simp only [Np, h1, map_one, abs_one, mul_one, max_self]
  have h1mem : (1 : ℝ) ∈ s := by
    refine ⟨le_rfl, ?_⟩
    have : mm n ξ 1 ≤ Np ξ 1 1 := mm_le n ξ 1 one_ne_zero (by simp)
    rw [hNp11] at this
    exact this.trans hc
  have hne : s.Nonempty := ⟨1, h1mem⟩
  have hbdd : BddAbove s := ⟨T₀, fun T hT => by
    by_contra h
    push Not at h
    exact absurd hT.2 (not_le.mpr (hT₀s T h.le))⟩
  set T := sSup s with hT
  have hT1 : 1 ≤ T := le_csSup hbdd h1mem
  have hTpos : 0 < T := by linarith
  -- `mm T ≤ c`
  have hle : mm n ξ T ≤ c := by
    by_contra h
    push Not at h
    set r := mm n ξ T / c with hr
    have hr1 : 1 < r := by rw [hr, one_lt_div (by linarith)]; exact h
    have hlt : T / r < T := div_lt_self hTpos hr1
    obtain ⟨T', hT's, hT'⟩ := exists_lt_of_lt_csSup hne hlt
    have hT'pos : 0 < T' := by linarith [hT's.1]
    have hT'le : T' ≤ T := le_csSup hbdd hT's
    have h1 := mm_le_div_mul n ξ hT'pos hT'le
    have h2 : T / T' * mm n ξ T' ≤ T / T' * c :=
      mul_le_mul_of_nonneg_left hT's.2 (by positivity)
    have h3 : T / T' * c < r * c := by
      have : T / T' < r := by
        rw [div_lt_iff₀ hT'pos]
        rw [div_lt_iff₀ (by linarith)] at hT'
        linarith
      exact mul_lt_mul_of_pos_right this (by linarith)
    have h4 : r * c = mm n ξ T := by rw [hr]; field_simp
    linarith
  -- beyond `T` the first minimum exceeds `c`
  have hgt : ∀ T', T < T' → c < mm n ξ T' := by
    intro T' hTT'
    by_contra h
    push Not at h
    exact absurd (le_csSup hbdd ⟨by linarith, h⟩) (not_le.mpr hTT')
  have hge : c ≤ mm n ξ T := by
    by_contra h
    push Not at h
    have hm1 := one_le_mm n ξ T
    set T' := T * (c / mm n ξ T) with hT'
    have hTT' : T < T' := by
      rw [hT']
      have : 1 < c / mm n ξ T := by rw [one_lt_div (by linarith)]; exact h
      nlinarith
    have h1 := mm_le_div_mul n ξ hTpos hTT'.le
    have h2 : T' / T * mm n ξ T = c := by rw [hT']; field_simp
    linarith [hgt T' hTT']
  have hmeq : mm n ξ T = c := le_antisymm hle hge
  obtain ⟨Q, hQ, hQn, hQe⟩ := mm_spec n ξ T
  refine ⟨T, hT1, Q, hQ, hQn, hQe.trans hmeq, fun P hP hPn => hmeq ▸ mm_le n ξ T hP hPn, ?_⟩
  by_contra hcon
  push Not at hcon
  have hQξ : aeval ξ Q ≠ 0 := aeval_ne_zero_of_transcendental hξ hQ
  have hQa : 0 < |aeval ξ Q| := abs_pos.mpr hQξ
  set T' := Q.supNorm / |aeval ξ Q| with hT'
  have hTT' : T < T' := by rw [hT', lt_div_iff₀ hQa]; exact hcon
  have hNp : Np ξ T Q = Q.supNorm := max_eq_left hcon.le
  have h1 : mm n ξ T' ≤ Np ξ T' Q := mm_le n ξ T' hQ hQn
  have h2 : Np ξ T' Q = Q.supNorm := by
    unfold Np
    rw [hT', div_mul_cancel₀ _ hQa.ne', max_self]
  have h3 : Q.supNorm = c := by rw [← hNp, hQe, hmeq]
  linarith [hgt T' hTT']

private theorem sn_add_le (P Q : ℤ[X]) : (P + Q).supNorm ≤ P.supNorm + Q.supNorm := by
  obtain ⟨i, hi⟩ := (P + Q).exists_eq_supNorm
  rw [hi, coeff_add]
  exact (norm_add_le _ _).trans (add_le_add (P.le_supNorm i) (Q.le_supNorm i))

private theorem sn_sub_le (P Q : ℤ[X]) : (P - Q).supNorm ≤ P.supNorm + Q.supNorm := by
  obtain ⟨i, hi⟩ := (P - Q).exists_eq_supNorm
  rw [hi, coeff_sub]
  exact (norm_sub_le _ _).trans (add_le_add (P.le_supNorm i) (Q.le_supNorm i))

private theorem sn_C_mul (a : ℤ) (P : ℤ[X]) : (C a * P).supNorm = |(a : ℝ)| * P.supNorm := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (C a * P).exists_eq_supNorm
    rw [hi, coeff_C_mul, norm_mul, Int.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (P.le_supNorm i) (abs_nonneg _)
  · obtain ⟨i, hi⟩ := P.exists_eq_supNorm
    rw [hi]
    have := (C a * P).le_supNorm i
    rwa [coeff_C_mul, norm_mul, Int.norm_eq_abs] at this

/-- The polynomial with coefficient vector `w`. -/
private noncomputable def polyOf (n : ℕ) (w : Fin (n + 1) → ℤ) : ℤ[X] :=
  ∑ j : Fin (n + 1), C (w j) * X ^ (j : ℕ)

private theorem polyOf_natDegree (n : ℕ) (w : Fin (n + 1) → ℤ) : (polyOf n w).natDegree ≤ n := by
  unfold polyOf
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)

private theorem polyOf_coeff (n : ℕ) (w : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    (polyOf n w).coeff j = w j := by
  unfold polyOf
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    exact ite_eq_right (fun h => hb (Fin.ext h.symm))
  · simp

private theorem polyOf_coeff_of_gt (n : ℕ) (w : Fin (n + 1) → ℤ) {k : ℕ} (hk : n < k) :
    (polyOf n w).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((polyOf_natDegree n w).trans_lt hk)

private theorem polyOf_aeval (n : ℕ) (w : Fin (n + 1) → ℤ) (ξ : ℝ) :
    aeval ξ (polyOf n w) = ∑ j : Fin (n + 1), (w j : ℝ) * ξ ^ (j : ℕ) := by
  simp [polyOf]

private theorem polyOf_li (n : ℕ) (w : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hw : LinearIndependent ℝ (fun i j => (w i j : ℝ))) :
    LinearIndependent ℝ (fun i => (polyOf n (w i)).map (Int.castRingHom ℝ)) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg i
  apply hw g ?_ i
  funext j
  have := congrArg (fun p : ℝ[X] => p.coeff j) hg
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, coeff_map, polyOf_coeff,
    smul_eq_mul,
    coeff_zero] at this
  simpa [Finset.sum_apply] using this

private theorem minkowski_poly (n : ℕ) (ξ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    ∃ v : Fin (n + 1) → ℤ[X], (∀ i, (v i).natDegree ≤ n) ∧
      LinearIndependent ℝ (fun i => (v i).map (Int.castRingHom ℝ)) ∧
      ∏ i, Np ξ T (v i) ≤ C * T := by
  obtain ⟨CM, hCM, hmin⟩ := minkowski_second (n + 1)
  set Cξ : ℝ := 1 + (n + 1) * max 1 |ξ| ^ n with hCξ
  have hCξ1 : 1 ≤ Cξ := by
    have : 0 ≤ (n + 1 : ℝ) * max 1 |ξ| ^ n := by positivity
    linarith
  refine ⟨Cξ ^ (n + 1) * CM, by positivity, fun T hT => ?_⟩
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => if i = 0 then T * ξ ^ (j : ℕ) else if i = j then 1 else 0 with hM
  have hdetM : M.det = T := by
    rw [Matrix.det_of_isUpperTriangular]
    · rw [Fin.prod_univ_succ]
      simp [hM, Fin.succ_ne_zero]
    · intro i j hij
      have hi : i ≠ 0 := by
        intro h; rw [h] at hij; exact absurd hij (Fin.not_lt_zero j)
      simp only [hM, hi, ite_false]
      exact ite_eq_right (fun h => by rw [h] at hij; exact lt_irrefl j hij)
  set A := Matrix.toLin' M with hA
  have hdetA : LinearMap.det A = T := by rw [hA, LinearMap.det_toLin', hdetM]
  obtain ⟨w, hwli, hwprod⟩ := hmin A (by rw [hdetA]; linarith)
  refine ⟨fun i => polyOf n (w i), fun i => polyOf_natDegree n (w i), polyOf_li n w hwli, ?_⟩
  -- each weighted norm is controlled by the sup norm of `A (w i)`
  have hbound : ∀ i, Np ξ T (polyOf n (w i)) ≤ Cξ * ‖A (fun j => (w i j : ℝ))‖ := by
    intro i
    set a : Fin (n + 1) → ℝ := fun j => (w i j : ℝ) with ha
    set y := A a with hy
    have hy0 : y 0 = T * aeval ξ (polyOf n (w i)) := by
      rw [hy, hA, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, polyOf_aeval,
        Finset.mul_sum]
      simp only [hM, ha, ite_true]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hyj : ∀ j : Fin (n + 1), j ≠ 0 → y j = a j := by
      intro j hj
      rw [hy, hA, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [hM, hj, ha, Finset.sum_ite_eq]
    have hyn : 0 ≤ ‖y‖ := norm_nonneg _
    have hTv : T * |aeval ξ (polyOf n (w i))| ≤ ‖y‖ := by
      have := norm_le_pi_norm y 0
      rw [hy0, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ T)] at this
      exact this
    have haj : ∀ j : Fin (n + 1), j ≠ 0 → |a j| ≤ ‖y‖ := by
      intro j hj
      have := norm_le_pi_norm y j
      rwa [hyj j hj, Real.norm_eq_abs] at this
    have ha0 : |a 0| ≤ Cξ * ‖y‖ := by
      have hsum : a 0 = aeval ξ (polyOf n (w i)) -
          ∑ j : Fin n, a j.succ * ξ ^ ((j.succ : Fin (n + 1)) : ℕ) := by
        rw [polyOf_aeval, Fin.sum_univ_succ]
        simp [ha]
      have hT1 : |aeval ξ (polyOf n (w i))| ≤ ‖y‖ := by
        have : |aeval ξ (polyOf n (w i))| ≤ T * |aeval ξ (polyOf n (w i))| :=
          le_mul_of_one_le_left (abs_nonneg _) hT
        linarith
      have hterm : ∀ j : Fin n, |a j.succ * ξ ^ ((j.succ : Fin (n + 1)) : ℕ)| ≤
          max 1 |ξ| ^ n * ‖y‖ := by
        intro j
        rw [abs_mul, abs_pow, mul_comm]
        have h1 : |ξ| ^ ((j.succ : Fin (n + 1)) : ℕ) ≤ max 1 |ξ| ^ n :=
          (pow_le_pow_left₀ (abs_nonneg ξ) (le_max_right 1 |ξ|) _).trans
            (pow_le_pow_right₀ (le_max_left 1 |ξ|) (by simp))
        exact mul_le_mul h1 (haj _ (Fin.succ_ne_zero j)) (abs_nonneg _) (by positivity)
      rw [hsum]
      calc |aeval ξ (polyOf n (w i)) - ∑ j : Fin n, a j.succ * ξ ^ ((j.succ : Fin (n + 1)) : ℕ)|
          ≤ |aeval ξ (polyOf n (w i))| +
            |∑ j : Fin n, a j.succ * ξ ^ ((j.succ : Fin (n + 1)) : ℕ)| := abs_sub _ _
        _ ≤ ‖y‖ + ∑ j : Fin n, max 1 |ξ| ^ n * ‖y‖ := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
        _ = (1 + n * max 1 |ξ| ^ n) * ‖y‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ Cξ * ‖y‖ := by
          gcongr
          rw [hCξ]
          have : (0 : ℝ) ≤ max 1 |ξ| ^ n := by positivity
          nlinarith
    have hsn : (polyOf n (w i)).supNorm ≤ Cξ * ‖y‖ := by
      obtain ⟨k, hk⟩ := (polyOf n (w i)).exists_eq_supNorm
      rw [hk]
      by_cases hkn : k ≤ n
      · have hkc : (polyOf n (w i)).coeff k = w i ⟨k, Nat.lt_succ_of_le hkn⟩ :=
          polyOf_coeff n (w i) ⟨k, Nat.lt_succ_of_le hkn⟩
        rw [hkc, Int.norm_eq_abs]
        change |a ⟨k, Nat.lt_succ_of_le hkn⟩| ≤ Cξ * ‖y‖
        by_cases hk0 : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) = 0
        · rw [hk0]; exact ha0
        · exact (haj _ hk0).trans (le_mul_of_one_le_left hyn hCξ1)
      · push Not at hkn
        rw [polyOf_coeff_of_gt n (w i) hkn]
        simp only [norm_zero]
        exact mul_nonneg (by linarith : (0:ℝ) ≤ Cξ) hyn
    exact max_le hsn (hTv.trans (le_mul_of_one_le_left hyn hCξ1))
  calc ∏ i, Np ξ T (polyOf n (w i)) ≤ ∏ i, (Cξ * ‖A (fun j => (w i j : ℝ))‖) :=
        Finset.prod_le_prod₀ (fun i _ => le_max_of_le_left (supNorm_nonneg _))
          (fun i _ => hbound i)
    _ = Cξ ^ (n + 1) * ∏ i, ‖A (fun j => (w i j : ℝ))‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ Cξ ^ (n + 1) * (CM * |LinearMap.det A|) := by gcongr
    _ = Cξ ^ (n + 1) * CM * T := by rw [hdetA, abs_of_nonneg (by linarith)]; ring

private theorem li_of_span_eq {ι : Type*} [Finite ι] {f g : ι → ℝ[X]} (hf : LinearIndependent ℝ f)
    (h : Submodule.span ℝ (Set.range g) = Submodule.span ℝ (Set.range f)) :
    LinearIndependent ℝ g := by
  have := Fintype.ofFinite ι
  rw [linearIndependent_iff_card_eq_finrank_span] at hf ⊢
  rw [Set.finrank, h]
  exact hf

private theorem mem_degreeLT_of_natDegree_le {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    p ∈ degreeLT ℝ (n + 1) := by
  rw [mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)

private theorem natDegree_map_int_le {P : ℤ[X]} {n : ℕ} (h : P.natDegree ≤ n) :
    (P.map (Int.castRingHom ℝ)).natDegree ≤ n := (natDegree_map_le).trans h

private theorem span_eq_degreeLT {n : ℕ} {v : Fin (n + 1) → ℝ[X]} (hv : ∀ i, (v i).natDegree ≤ n)
    (hli : LinearIndependent ℝ v) : Submodule.span ℝ (Set.range v) = degreeLT ℝ (n + 1) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_degreeLT_of_natDegree_le (hv i)
  · rw [finrank_span_eq_card hli, (degreeLTEquiv ℝ (n + 1)).finrank_eq, Module.finrank_fin_fun,
      Fintype.card_fin]

private theorem family_at_level (n : ℕ) (ξ : ℝ) (hξ : Transcendental ℚ ξ) : ∃ C : ℝ, 0 < C ∧
    ∀ T : ℝ, 1 ≤ T → ∀ Q : ℤ[X], Q ≠ 0 → Q.natDegree ≤ n →
    (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ n → Np ξ T Q ≤ Np ξ T P) →
    Q.supNorm ≤ T * |aeval ξ Q| →
    ∃ R : Fin n → ℤ[X], (∀ i, (R i).natDegree ≤ n) ∧
      LinearIndependent ℝ (fun i : Fin (n + 1) =>
        ((Fin.cons Q R : Fin (n + 1) → ℤ[X]) i).map (Int.castRingHom ℝ)) ∧
      (∀ i, |aeval ξ (R i)| < |aeval ξ Q|) ∧ (∀ i, Np ξ T Q ≤ (R i).supNorm) ∧
      |aeval ξ Q| * ∏ i, (R i).supNorm ≤ C := by
  obtain ⟨CM, hCM, hmink⟩ := minkowski_poly n ξ
  refine ⟨3 ^ n * CM, by positivity, ?_⟩
  intro T hT Q hQ hQn hmin hslope
  obtain ⟨v, hvn, hvli, hvprod⟩ := hmink T hT
  set ι := Int.castRingHom ℝ with hι
  set vR : Fin (n + 1) → ℝ[X] := fun i => (v i).map ι with hvR
  have hspan : Submodule.span ℝ (Set.range vR) = degreeLT ℝ (n + 1) :=
    span_eq_degreeLT (fun i => natDegree_map_int_le (hvn i)) hvli
  have hQmem : Q.map ι ∈ Submodule.span ℝ (Set.range vR) := by
    rw [hspan]; exact mem_degreeLT_of_natDegree_le (natDegree_map_int_le hQn)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hQmem
  have hQι : Q.map ι ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int ι)).mpr hQ
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    apply hQι
    rw [← hc]
    simp [h]
  set w' : Fin n → ℤ[X] := fun i => v (j.succAbove i) with hw'
  set q := aeval ξ Q with hq
  have hq0 : q ≠ 0 := aeval_ne_zero_of_transcendental hξ hQ
  have hqa : 0 < |q| := abs_pos.mpr hq0
  let m : Fin n → ℤ := fun i => ⌊aeval ξ (w' i) / q⌋
  let R : Fin n → ℤ[X] := fun i => w' i - C (m i) * Q
  have hRι : ∀ i, (R i).map ι = vR (j.succAbove i) - (m i : ℝ) • Q.map ι := by
    intro i
    simp [R, hvR, hw', Polynomial.map_sub, Polynomial.map_mul, smul_eq_C_mul]
  set u : Fin (n + 1) → ℝ[X] := fun i => ((Fin.cons Q R : Fin (n + 1) → ℤ[X]) i).map ι with hu
  have hu0 : u 0 = Q.map ι := by simp [hu]
  have husucc : ∀ i, u i.succ = (R i).map ι := by intro i; simp [hu]
  have hRdeg : ∀ i, (R i).natDegree ≤ n := by
    intro i
    refine (natDegree_sub_le _ _).trans (max_le (hvn _) ?_)
    exact (natDegree_C_mul_le _ _).trans hQn
  have hli : LinearIndependent ℝ u := by
    refine li_of_span_eq hvli (le_antisymm ?_ ?_)
    · rw [hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hu0]; exact mem_degreeLT_of_natDegree_le (natDegree_map_int_le hQn)
      · rw [husucc]; exact mem_degreeLT_of_natDegree_le (natDegree_map_int_le (hRdeg i))
    · have hQin : Q.map ι ∈ Submodule.span ℝ (Set.range u) :=
        hu0 ▸ Submodule.subset_span ⟨0, rfl⟩
      have hsucc : ∀ i, vR (j.succAbove i) ∈ Submodule.span ℝ (Set.range u) := by
        intro i
        have h1 : vR (j.succAbove i) = (R i).map ι + (m i : ℝ) • Q.map ι := by
          rw [hRι]; abel
        rw [h1]
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hQin)
        rw [← husucc]; exact Submodule.subset_span ⟨_, rfl⟩
      have hjmem : vR j ∈ Submodule.span ℝ (Set.range u) := by
        have h1 := hc
        rw [Fin.sum_univ_succAbove _ j] at h1
        have h2 : c j • vR j = Q.map ι - ∑ i : Fin n, c (j.succAbove i) • vR (j.succAbove i) := by
          rw [← h1]; abel
        have h3 : c j • vR j ∈ Submodule.span ℝ (Set.range u) := by
          rw [h2]
          refine Submodule.sub_mem _ hQin (Submodule.sum_mem _ fun i _ => ?_)
          exact Submodule.smul_mem _ _ (hsucc i)
        have h4 : vR j = (c j)⁻¹ • (c j • vR j) := by rw [smul_smul, inv_mul_cancel₀ hj, one_smul]
        rw [h4]
        exact Submodule.smul_mem _ _ h3
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨i', rfl⟩
      · rw [h]; exact hjmem
      · exact hsucc i'
  have hRne : ∀ i, R i ≠ 0 := by
    intro i h
    have := hli.ne_zero i.succ
    apply this
    rw [husucc, h, Polynomial.map_zero]
  have hw'ne : ∀ i, w' i ≠ 0 := by
    intro i h
    have := hvli.ne_zero (j.succAbove i)
    apply this
    simp only [hvR]
    rw [show v (j.succAbove i) = w' i from rfl, h, Polynomial.map_zero]
  have hNpQ : Np ξ T Q = T * |q| := max_eq_right hslope
  -- values
  have hval : ∀ i, |aeval ξ (R i)| < |q| := by
    intro i
    have h1 : aeval ξ (R i) = q * Int.fract (aeval ξ (w' i) / q) := by
      have hC : aeval ξ (C (m i)) = ((⌊aeval ξ (w' i) / q⌋ : ℤ) : ℝ) := by simp [m]
      have h3 : aeval ξ (R i) = aeval ξ (w' i) - aeval ξ (C (m i)) * q := by
        simp only [R, map_sub, map_mul, hq]
      rw [h3, hC, Int.fract]
      field_simp
    rw [h1, abs_mul, abs_of_nonneg (Int.fract_nonneg (aeval ξ (w' i) / q))]
    exact mul_lt_of_lt_one_right hqa (Int.fract_lt_one _)
  refine ⟨R, hRdeg, hli, hval, ?_, ?_⟩
  · intro i
    by_contra h
    push Not at h
    have h1 := hmin (R i) (hRne i) (hRdeg i)
    have h2 : T * |aeval ξ (R i)| < Np ξ T Q := by
      rw [hNpQ]; exact mul_lt_mul_of_pos_left (hval i) (by linarith)
    have h3 : Np ξ T (R i) < Np ξ T Q := max_lt h h2
    linarith
  · -- norm bound for each `R i`
    have hRle : ∀ i, (R i).supNorm ≤ 3 * Np ξ T (w' i) := by
      intro i
      set t := aeval ξ (w' i) / q with ht
      have hfl : |((⌊t⌋ : ℤ) : ℝ)| ≤ |t| + 1 := by
        have h1 := Int.floor_le t
        have h2 := Int.lt_floor_add_one t
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      have h1 : (R i).supNorm ≤ (w' i).supNorm + |((m i : ℤ) : ℝ)| * Q.supNorm := by
        rw [← sn_C_mul]; exact sn_sub_le _ _
      have h2 : |t| * Q.supNorm ≤ T * |aeval ξ (w' i)| := by
        rw [ht, abs_div]
        calc |aeval ξ (w' i)| / |q| * Q.supNorm ≤ |aeval ξ (w' i)| / |q| * (T * |q|) :=
              mul_le_mul_of_nonneg_left hslope (by positivity)
          _ = T * |aeval ξ (w' i)| := by field_simp
      have h3 : Q.supNorm ≤ Np ξ T (w' i) :=
        (le_max_left _ _).trans (hmin (w' i) (hw'ne i) (hvn _))
      have h4 : (w' i).supNorm ≤ Np ξ T (w' i) := le_max_left _ _
      have h5 : T * |aeval ξ (w' i)| ≤ Np ξ T (w' i) := le_max_right _ _
      have h6 : |((m i : ℤ) : ℝ)| * Q.supNorm ≤ |t| * Q.supNorm + Q.supNorm := by
        have := mul_le_mul_of_nonneg_right hfl (supNorm_nonneg Q)
        linarith
      linarith
    have hprodv : Np ξ T (v j) * ∏ i, Np ξ T (w' i) ≤ CM * T := by
      rw [← Fin.prod_univ_succAbove (fun i => Np ξ T (v i)) j]; exact hvprod
    have hQvj : Np ξ T Q ≤ Np ξ T (v j) := hmin (v j) (fun h => hvli.ne_zero j (by
      simp only [hvR, h, Polynomial.map_zero])) (hvn j)
    have hprodnn : 0 ≤ ∏ i, Np ξ T (w' i) :=
      Finset.prod_nonneg fun i _ => le_max_of_le_left (supNorm_nonneg _)
    calc |q| * ∏ i, (R i).supNorm ≤ |q| * ∏ i, (3 * Np ξ T (w' i)) := by
          gcongr with i
          · exact fun i _ => supNorm_nonneg _
          · exact hRle i
      _ = 3 ^ n * ((T * |q|) * ∏ i, Np ξ T (w' i)) / T := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          field_simp
      _ ≤ 3 ^ n * (Np ξ T (v j) * ∏ i, Np ξ T (w' i)) / T := by
          rw [← hNpQ]
          gcongr
      _ ≤ 3 ^ n * (CM * T) / T := by gcongr
      _ = 3 ^ n * CM := by field_simp

private theorem coprime_of_small (n : ℕ) {G : ℝ}
    (hG : ∀ P Q : ℤ[X], Q ≠ 0 → Q.natDegree ≤ n → P ∣ Q → P.supNorm ≤ G * Q.supNorm)
    {P Q : ℤ[X]} (hP : Irreducible P) (hPd : 1 ≤ P.natDegree) (hQ : Q ≠ 0)
    (hQn : Q.natDegree ≤ n) (hsmall : G * Q.supNorm < P.supNorm) :
    IsCoprime (Q.map (Int.castRingHom ℝ)) (P.map (Int.castRingHom ℝ)) := by
  have hprim : P.IsPrimitive := hP.isPrimitive (by omega)
  have hirr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hP
  have hndvd : ¬ P.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
    rw [← IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P Q hprim]
    intro hdvd
    have := hG P Q hQ hQn hdvd
    linarith
  have hcop : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) :=
    (Irreducible.coprime_iff_not_dvd hirr).mpr hndvd
  have h2 := (hcop.symm).map (Polynomial.mapRingHom (algebraMap ℚ ℝ))
  simp only [coe_mapRingHom, map_map] at h2
  have he : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := RingHom.ext_int _ _
  rwa [he] at h2

private theorem main_family (n : ℕ) (hn : 2 ≤ n) (ξ : ℝ) (hξ : Transcendental ℚ ξ) :
    ∃ C B₀ : ℝ, 0 < C ∧ ∀ P : ℤ[X], Irreducible P → 1 ≤ P.natDegree → P.natDegree ≤ n →
      B₀ ≤ P.supNorm →
      ∃ Q : ℕ → ℤ[X], (∀ i ≤ n, (Q i).natDegree ≤ n) ∧
        LinearIndependent ℝ (fun i : Fin (n + 1) => (Q i).map (Int.castRingHom ℝ)) ∧
        Q 1 = P ∧
        IsCoprime ((Q 0).map (Int.castRingHom ℝ)) ((Q 1).map (Int.castRingHom ℝ)) ∧
        (∀ i j, i ≤ j → j ≤ n → (Q i).supNorm ≤ (Q j).supNorm) ∧
        (∀ i ≤ n, |aeval ξ (Q i)| ≤ C * max |aeval ξ (Q 0)| |aeval ξ P|) ∧
        |aeval ξ (Q 0)| * ∏ i ∈ Finset.range n, (Q (i + 1)).supNorm ≤ C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨G, hG1, hG⟩ := gelfond (m + 1)
  obtain ⟨CF, hCF, hfam⟩ := family_at_level (m + 1) ξ hξ
  refine ⟨4 + (1 + 6 * G) ^ (m + 1) * CF, 2 * G, by positivity, ?_⟩
  intro P hirr hPd hPn hPB
  set ι := Int.castRingHom ℝ with hι
  have hP0 : P ≠ 0 := hirr.ne_zero
  have hP1 : 1 ≤ P.supNorm := one_le_supNorm_int hP0
  set c := P.supNorm / (2 * G) with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ (by positivity)]; linarith
  have hPc : P.supNorm = 2 * G * c := by rw [hc]; field_simp
  obtain ⟨T, hT1, Q0, hQ0, hQ0n, hQ0c, hmin, hslope⟩ := level (m + 1) ξ hξ hc1
  have hmin' : ∀ P' : ℤ[X], P' ≠ 0 → P'.natDegree ≤ m + 1 → Np ξ T Q0 ≤ Np ξ T P' :=
    fun P' h1 h2 => hQ0c ▸ hmin P' h1 h2
  obtain ⟨R, hRn, hli, hRval, hRnorm, hRprod⟩ := hfam T hT1 Q0 hQ0 hQ0n hmin' hslope
  have hQ0norm : Q0.supNorm ≤ c := hQ0c ▸ le_max_left _ _
  have hRc : ∀ i, c ≤ (R i).supNorm := fun i => hQ0c ▸ hRnorm i
  have hcop : IsCoprime (Q0.map ι) (P.map ι) := by
    refine coprime_of_small (m + 1) hG hirr hPd hQ0 hQ0n ?_
    have : G * Q0.supNorm ≤ G * c := mul_le_mul_of_nonneg_left hQ0norm (by linarith)
    nlinarith
  -- the basis `Q0, R` spans the polynomials of degree `≤ m + 1`
  set u : Fin (m + 2) → ℝ[X] := fun i => ((Fin.cons Q0 R : Fin (m + 2) → ℤ[X]) i).map ι
    with hu
  have hudeg : ∀ i, (u i).natDegree ≤ m + 1 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hu] using natDegree_map_int_le hQ0n
    · simpa [hu] using natDegree_map_int_le (hRn i)
  have hspanu : Submodule.span ℝ (Set.range u) = degreeLT ℝ (m + 2) :=
    span_eq_degreeLT hudeg hli
  have hPmem : P.map ι ∈ Submodule.span ℝ (Set.range u) := by
    rw [hspanu]; exact mem_degreeLT_of_natDegree_le (natDegree_map_int_le hPn)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hPmem
  have ha' : P.map ι = a 0 • Q0.map ι + ∑ i : Fin (m + 1), a i.succ • (R i).map ι := by
    rw [← ha, Fin.sum_univ_succ]; simp [hu]
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), a j.succ ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : P.map ι = a 0 • Q0.map ι := by rw [ha']; simp [h]
    have hunit : IsUnit (Q0.map ι) := by
      refine hcop.isUnit_of_dvd' dvd_rfl ?_
      rw [h1, smul_eq_C_mul]
      exact Dvd.intro_left _ rfl
    have h2 : (P.map ι).natDegree = 0 := by
      rw [h1]
      exact Nat.eq_zero_of_le_zero ((natDegree_smul_le _ _).trans
        (natDegree_eq_zero_of_isUnit hunit).le)
    rw [natDegree_map_eq_of_injective (RingHom.injective_int ι)] at h2
    omega
  -- the modified polynomials
  let lam : Fin (m + 1) → ℤ := fun i => if (R i).supNorm ≤ P.supNorm then 3 else 0
  let Pt : Fin (m + 1) → ℤ[X] := fun i => R i + C (lam i) * P
  have hPtn : ∀ i, (Pt i).natDegree ≤ m + 1 := fun i =>
    (natDegree_add_le _ _).trans (max_le (hRn i) ((natDegree_C_mul_le _ _).trans hPn))
  have hPtι : ∀ i, (Pt i).map ι = (R i).map ι + (lam i : ℝ) • P.map ι := by
    intro i; simp [Pt, Polynomial.map_add, Polynomial.map_mul, smul_eq_C_mul]
  have hPt_gt : ∀ i, P.supNorm < (Pt i).supNorm := by
    intro i
    by_cases h : (R i).supNorm ≤ P.supNorm
    · have hl : lam i = 3 := ite_eq_left h
      have h1 : (C (lam i) * P).supNorm = 3 * P.supNorm := by rw [sn_C_mul, hl]; norm_num
      have h2 : (C (lam i) * P).supNorm ≤ (Pt i).supNorm + (R i).supNorm := by
        have : C (lam i) * P = Pt i - R i := by simp [Pt]
        rw [this]; exact sn_sub_le _ _
      linarith
    · have hl : lam i = 0 := ite_eq_right h
      push Not at h
      simpa [Pt, hl] using h
  have hPt_le : ∀ i, (Pt i).supNorm ≤ (1 + 6 * G) * (R i).supNorm := by
    intro i
    have hR0 : 0 ≤ (R i).supNorm := supNorm_nonneg _
    by_cases h : (R i).supNorm ≤ P.supNorm
    · have hl : lam i = 3 := ite_eq_left h
      have h1 : (Pt i).supNorm ≤ (R i).supNorm + 3 * P.supNorm := by
        have h := sn_add_le (R i) (C (lam i) * P)
        have h' : (C (lam i) * P).supNorm = 3 * P.supNorm := by rw [sn_C_mul, hl]; norm_num
        calc (Pt i).supNorm = (R i + C (lam i) * P).supNorm := rfl
          _ ≤ (R i).supNorm + (C (lam i) * P).supNorm := h
          _ = (R i).supNorm + 3 * P.supNorm := by rw [h']
      have h2 : P.supNorm ≤ 2 * G * (R i).supNorm := by
        rw [hPc]; exact mul_le_mul_of_nonneg_left (hRc i) (by linarith)
      nlinarith
    · have hl : lam i = 0 := ite_eq_right h
      have : (Pt i).supNorm = (R i).supNorm := by simp [Pt, hl]
      rw [this]
      nlinarith
  have hPt_val : ∀ i, |aeval ξ (Pt i)| ≤ 4 * max |aeval ξ Q0| |aeval ξ P| := by
    intro i
    have hl : |((lam i : ℤ) : ℝ)| ≤ 3 := by
      simp only [lam]; split_ifs <;> norm_num
    have h1 : aeval ξ (Pt i) = aeval ξ (R i) + (lam i : ℝ) * aeval ξ P := by simp [Pt]
    rw [h1]
    have h2 := hRval i
    have h3 : |((lam i : ℤ) : ℝ) * aeval ξ P| ≤ 3 * |aeval ξ P| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    have h4 := le_max_left |aeval ξ Q0| |aeval ξ P|
    have h5 := le_max_right |aeval ξ Q0| |aeval ξ P|
    have h6 := abs_add_le (aeval ξ (R i)) ((lam i : ℝ) * aeval ξ P)
    linarith
  -- sorting the remaining polynomials
  let g : Fin m → ℤ[X] := fun i => Pt (j.succAbove i)
  let σ := Tuple.sort (fun i => (g i).supNorm)
  let h : Fin m → ℤ[X] := fun i => g (σ i)
  have hhmono : Monotone (fun i => (h i).supNorm) := by
    have := Tuple.monotone_sort (fun i => (g i).supNorm)
    exact this
  let F : Fin (m + 2) → ℤ[X] := Fin.cons Q0 (Fin.cons P h)
  let Q : ℕ → ℤ[X] := fun k => if hk : k < m + 2 then F ⟨k, hk⟩ else 0
  have hQ0' : Q 0 = Q0 := by simp [Q, F]
  have hQ1' : Q 1 = P := by simp [Q, F]
  have hQk : ∀ k (hk : k < m), Q (k + 2) = h ⟨k, hk⟩ := by
    intro k hk
    have hk2 : k + 2 < m + 2 := by omega
    simp only [Q, hk2, dite_true, F]
    rfl
  have hQF : ∀ i : Fin (m + 2), Q i = F i := by
    intro i; simp [Q, i.2]
  have hFι : (fun i : Fin (m + 2) => (Q i).map ι) = fun i => (F i).map ι := by
    funext i; rw [hQF]
  have hhPt : ∀ k, ∃ i, h k = Pt (j.succAbove i) := fun k => ⟨σ k, rfl⟩
  have hFdeg : ∀ i, (F i).natDegree ≤ m + 1 := by
    intro i
    refine Fin.cases hQ0n (fun i => Fin.cases hPn (fun k => ?_) i) i
    obtain ⟨i', hi'⟩ := hhPt k
    simp only [F, Fin.cons_succ]
    rw [hi']; exact hPtn _
  have hliF : LinearIndependent ℝ (fun i : Fin (m + 2) => (F i).map ι) := by
    refine li_of_span_eq hli (le_antisymm ?_ ?_)
    · rw [hspanu, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact mem_degreeLT_of_natDegree_le (natDegree_map_int_le (hFdeg i))
    · set S := Submodule.span ℝ (Set.range fun i : Fin (m + 2) => (F i).map ι) with hS
      have hmem : ∀ i, (F i).map ι ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
      have hSQ0 : Q0.map ι ∈ S := by simpa [F] using hmem 0
      have hSP : P.map ι ∈ S := by simpa [F] using hmem 1
      have hSg : ∀ i', (g i').map ι ∈ S := by
        intro i'
        have h1 := hmem (Fin.succ (Fin.succ (σ.symm i')))
        simp only [F, Fin.cons_succ] at h1
        have h2 : h (σ.symm i') = g i' := by simp [h]
        rwa [h2] at h1
      have hSR : ∀ i', (R (j.succAbove i')).map ι ∈ S := by
        intro i'
        have h1 : (R (j.succAbove i')).map ι =
            (g i').map ι - ((lam (j.succAbove i') : ℤ) : ℝ) • P.map ι := by
          simp only [g]; rw [hPtι]; abel
        rw [h1]
        exact Submodule.sub_mem _ (hSg i') (Submodule.smul_mem _ _ hSP)
      have hSRj : (R j).map ι ∈ S := by
        have h1 := ha'
        rw [Fin.sum_univ_succAbove _ j] at h1
        have h2 : a j.succ • (R j).map ι = P.map ι - a 0 • Q0.map ι -
            ∑ i : Fin m, a (j.succAbove i).succ • (R (j.succAbove i)).map ι := by
          rw [h1]; abel
        have h3 : a j.succ • (R j).map ι ∈ S := by
          rw [h2]
          refine Submodule.sub_mem _ (Submodule.sub_mem _ hSP (Submodule.smul_mem _ _ hSQ0))
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hSR i))
        have h4 : (R j).map ι = (a j.succ)⁻¹ • (a j.succ • (R j).map ι) := by
          rw [smul_smul, inv_mul_cancel₀ hj, one_smul]
        rw [h4]; exact Submodule.smul_mem _ _ h3
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [hu] using hSQ0
      · simp only [hu, Fin.cons_succ]
        rcases Fin.eq_self_or_eq_succAbove j i with hji | ⟨i', rfl⟩
        · rw [hji]; exact hSRj
        · exact hSR i'
  have hQnorm_ge : ∀ k (hk : k < m), P.supNorm < (Q (k + 2)).supNorm := by
    intro k hk
    rw [hQk k hk]
    obtain ⟨i', hi'⟩ := hhPt ⟨k, hk⟩
    rw [hi']; exact hPt_gt _
  have hQ0P : Q0.supNorm < P.supNorm := by
    have : c < P.supNorm := by rw [hPc]; nlinarith
    linarith
  refine ⟨Q, ?_, ?_, hQ1', ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hFdeg ⟨i, by omega⟩
    rwa [← hQF] at this
  · rw [hFι]; exact hliF
  · rw [hQ0', hQ1']; exact hcop
  · intro i k hik hk
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · interval_cases i <;> interval_cases k <;>
          first | exact le_rfl | (rw [hQ0', hQ1']; exact hQ0P.le)
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have h1 := hQnorm_ge k' (by omega)
        interval_cases i
        · rw [hQ0']; linarith
        · rw [hQ1']; exact h1.le
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [hQk i' (by omega), hQk k' (by omega)]
      exact hhmono (show (⟨i', by omega⟩ : Fin m) ≤ ⟨k', by omega⟩ from by
        rw [Fin.mk_le_mk]; omega)
  · intro i hi
    have hC4 : 4 ≤ 4 + (1 + 6 * G) ^ (m + 1) * CF := by
      have : 0 ≤ (1 + 6 * G) ^ (m + 1) * CF := by positivity
      linarith
    have hmax0 : 0 ≤ max |aeval ξ Q0| |aeval ξ P| := le_max_of_le_left (abs_nonneg _)
    have hbig : 4 * max |aeval ξ Q0| |aeval ξ P| ≤
        (4 + (1 + 6 * G) ^ (m + 1) * CF) * max |aeval ξ Q0| |aeval ξ P| :=
      mul_le_mul_of_nonneg_right hC4 hmax0
    rw [hQ0']
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · rw [hQ0']
        have := le_max_left |aeval ξ Q0| |aeval ξ P|
        nlinarith
      · rw [hQ1']
        have := le_max_right |aeval ξ Q0| |aeval ξ P|
        nlinarith
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      rw [hQk i' (by omega)]
      obtain ⟨i'', hi''⟩ := hhPt ⟨i', by omega⟩
      rw [hi'']
      exact (hPt_val _).trans hbig
  · rw [hQ0', Finset.prod_range_succ', hQ1']
    have h1 : ∏ k ∈ Finset.range m, (Q (k + 1 + 1)).supNorm = ∏ k : Fin m, (h k).supNorm := by
      rw [Finset.prod_range]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hQk k k.2]
    have h2 : ∏ k : Fin m, (h k).supNorm = ∏ k : Fin m, (g k).supNorm :=
      Equiv.prod_comp σ (fun k => (g k).supNorm)
    have h3 : (∏ k : Fin m, (g k).supNorm) * P.supNorm ≤ ∏ i, (Pt i).supNorm := by
      rw [Fin.prod_univ_succAbove (fun i => (Pt i).supNorm) j, mul_comm]
      exact mul_le_mul_of_nonneg_right (hPt_gt j).le
        (Finset.prod_nonneg fun _ _ => supNorm_nonneg _)
    have h4 : ∏ i, (Pt i).supNorm ≤ (1 + 6 * G) ^ (m + 1) * ∏ i, (R i).supNorm := by
      calc ∏ i, (Pt i).supNorm ≤ ∏ i, ((1 + 6 * G) * (R i).supNorm) :=
            Finset.prod_le_prod₀ (fun _ _ => supNorm_nonneg _) (fun i _ => hPt_le i)
        _ = (1 + 6 * G) ^ (m + 1) * ∏ i, (R i).supNorm := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]
    calc |aeval ξ Q0| * ((∏ k : Fin m, (g k).supNorm) * P.supNorm)
        ≤ |aeval ξ Q0| * ((1 + 6 * G) ^ (m + 1) * ∏ i, (R i).supNorm) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (abs_nonneg _)
      _ = (1 + 6 * G) ^ (m + 1) * (|aeval ξ Q0| * ∏ i, (R i).supNorm) := by ring
      _ ≤ (1 + 6 * G) ^ (m + 1) * CF := mul_le_mul_of_nonneg_left hRprod (by positivity)
      _ ≤ 4 + (1 + 6 * G) ^ (m + 1) * CF := by linarith

private theorem rpow_logratio {H x : ℝ} (hH : 1 < H) (hx : 0 < x) :
    H ^ (Real.log x / Real.log H) = x := by
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hH).ne',
    Real.exp_log hx]

private theorem cor_exp (n : ℕ) (hn : 2 ≤ n) (ξ : ℝ) (hξ : Transcendental ℚ ξ) (k : ℕ)
    (hk : k < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q : ℕ → ℤ[X], (∀ i ≤ n, (Q i).natDegree ≤ n) →
      LinearIndependent ℝ (fun i : Fin (n + 1) => (Q i).map (Int.castRingHom ℝ)) →
      IsCoprime ((Q 0).map (Int.castRingHom ℝ)) ((Q 1).map (Int.castRingHom ℝ)) →
      (∀ i j, i ≤ j → j ≤ n → (Q i).supNorm ≤ (Q j).supNorm) →
      1 < (Q 1).supNorm →
      ∀ y C₁ A : ℝ, 0 < C₁ → (∀ i ≤ n, |aeval ξ (Q i)| ≤ C₁ * (Q 1).supNorm ^ (-y)) →
      A = 2 * y - 2 * ((n : ℝ) - 1 - k) - ∑ i ∈ Finset.range (k + 1),
          Real.log (Q (i + 1)).supNorm / Real.log (Q 1).supNorm →
      0 ≤ A →
      K * C₁ ^ 3 * (Q 1).supNorm ^ (y - 2 * A) < 1 →
      K * C₁ ^ 2 * (Q 1).supNorm ^ (-A) < min 1 |ξ| →
      ∃ i ≤ k + 1, ∃ β : ℝ, aeval β (Q i) = 0 ∧ β ≠ ξ ∧
        |ξ - β| ≤ K * C₁ ^ 2 * (Q 1).supNorm ^ (-A) ∧
        |ξ - β| ≤ K * C₁ ^ 2 * (Q i).supNorm ^ (-(A / (Real.log (Q (k + 1)).supNorm /
          Real.log (Q 1).supNorm)) - 1) := by
  obtain ⟨K, hK, hprop⟩ := prop51R n hn ξ hξ (k + 2) (by omega) (by omega)
  refine ⟨K, hK, ?_⟩
  intro Q hQn hli hcop hmono hH1 y C₁ A hC₁ hval hA hA0 hsm1 hsm2
  set H := (Q 1).supNorm with hHdef
  have hHpos : 0 < H := by linarith
  have hlogH : 0 < Real.log H := Real.log_pos hH1
  have hQpos : ∀ i ≤ n, 0 < (Q i).supNorm := by
    intro i hi
    have h0 : 0 < (Q 0).supNorm := by
      have hne : Q 0 ≠ 0 := by
        have := hli.ne_zero ⟨0, by omega⟩
        intro h; apply this; simp [h]
      have := (Q 0).supNorm_eq_zero_iff.not.mpr hne
      exact lt_of_le_of_ne (supNorm_nonneg _) (Ne.symm this)
    exact h0.trans_le (hmono 0 i (Nat.zero_le _) hi)
  set a : ℕ → ℝ := fun i => Real.log (Q (i + 1)).supNorm / Real.log H with ha
  have hQa : ∀ i < n, (Q (i + 1)).supNorm = H ^ a i := fun i hi =>
    (rpow_logratio hH1 (hQpos (i + 1) (by omega))).symm
  have ha0 : a 0 = 1 := by
    simp only [ha, zero_add]
    exact div_self hlogH.ne'
  -- the product appearing in Prop. 5.1R
  set Pr := H ^ (2 * y - A) with hPr
  have hPr_eq : H ^ (2 * n + 3 - 2 * (k + 2)) * ∏ i ∈ Finset.Ico 2 (k + 2), (Q i).supNorm
      = Pr := by
    have h1 : ∏ i ∈ Finset.Ico 2 (k + 2), (Q i).supNorm =
        ∏ i ∈ Finset.range k, H ^ a (i + 1) := by
      rw [Finset.prod_Ico_eq_prod_range, show k + 2 - 2 = k by omega]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show 2 + i = (i + 1) + 1 by ring]
      exact hQa (i + 1) (by omega)
    rw [h1, ← Real.rpow_sum_of_pos hHpos, ← Real.rpow_natCast,
      ← Real.rpow_add hHpos, hPr]
    congr 1
    have hsum : ∑ i ∈ Finset.range (k + 1), Real.log (Q (i + 1)).supNorm / Real.log H =
        ∑ i ∈ Finset.range k, a (i + 1) + 1 := by
      rw [Finset.sum_range_succ']
      congr 1
    have hc : ((2 * n + 3 - 2 * (k + 2) : ℕ) : ℝ) = 2 * (n : ℝ) - 1 - 2 * k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hA, hsum, hc]
    ring
  set δ := C₁ * H ^ (-y) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ3 : K * δ ^ 3 * Pr ^ 2 = K * C₁ ^ 3 * H ^ (y - 2 * A) := by
    rw [hδ, hPr, mul_pow, ← Real.rpow_natCast (H ^ (-y)), ← Real.rpow_mul hHpos.le,
      ← Real.rpow_natCast (H ^ (2 * y - A)), ← Real.rpow_mul hHpos.le, mul_assoc,
      mul_assoc, ← Real.rpow_add hHpos]
    push_cast
    ring_nf
  have hδ2 : K * δ ^ 2 * Pr = K * C₁ ^ 2 * H ^ (-A) := by
    rw [hδ, hPr, mul_pow, ← Real.rpow_natCast (H ^ (-y)), ← Real.rpow_mul hHpos.le,
      mul_assoc, mul_assoc, ← Real.rpow_add hHpos]
    push_cast
    ring_nf
  obtain ⟨i, hi, β, hβ, hβξ, hdist⟩ := hprop Q (fun i hi => hQn i (by omega))
    (hli.comp (Fin.castLE (by omega)) (Fin.castLE_injective _)) hcop
    (fun i j hij hj => hmono i j hij (by omega)) δ Pr hδpos
    (fun i hi => hval i (by omega)) hPr_eq.le (by rw [hδ3]; exact hsm1)
    (by rw [hδ2]; exact hsm2)
  have hQi : 0 < (Q i).supNorm := hQpos i (by omega)
  have hQi1 : 1 ≤ (Q i).supNorm := by
    have hne : Q i ≠ 0 := by
      have := hli.ne_zero ⟨i, by omega⟩
      intro h; apply this; simp [h]
    obtain ⟨j, hj⟩ : ∃ j, (Q i).coeff j ≠ 0 := ⟨_, leadingCoeff_ne_zero.mpr hne⟩
    calc (1 : ℝ) ≤ ‖(Q i).coeff j‖ := by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hj
      _ ≤ _ := le_supNorm _ _
  have hd1 : |ξ - β| ≤ K * C₁ ^ 2 * H ^ (-A) := by
    rw [hδ2] at hdist
    exact hdist.trans (div_le_self (by positivity) hQi1)
  refine ⟨i, by omega, β, hβ, hβξ, hd1, ?_⟩
  -- convert `H ^ (-A)` into a power of `‖Q i‖`
  have hak : 1 ≤ a k := by
    rw [ha, le_div_iff₀ hlogH, one_mul]
    exact Real.log_le_log hHpos (hmono 1 (k + 1) (by omega) (by omega))
  have hak0 : 0 < a k := by linarith
  have hQiH : (Q i).supNorm ^ (1 / a k) ≤ H := by
    have h1 : (Q i).supNorm ≤ H ^ a k := by
      rw [← hQa k hk]; exact hmono i (k + 1) (by omega) (by omega)
    calc (Q i).supNorm ^ (1 / a k) ≤ (H ^ a k) ^ (1 / a k) :=
          Real.rpow_le_rpow hQi.le h1 (by positivity)
      _ = H := by rw [← Real.rpow_mul hHpos.le, mul_one_div_cancel hak0.ne', Real.rpow_one]
  have hpow : H ^ (-A) ≤ (Q i).supNorm ^ (-(A / a k)) := by
    calc H ^ (-A) ≤ ((Q i).supNorm ^ (1 / a k)) ^ (-A) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hQiH (by linarith)
      _ = (Q i).supNorm ^ (-(A / a k)) := by
          rw [← Real.rpow_mul hQi.le]; congr 1; field_simp
  rw [hδ2] at hdist
  calc |ξ - β| ≤ K * C₁ ^ 2 * H ^ (-A) / (Q i).supNorm := hdist
    _ ≤ K * C₁ ^ 2 * (Q i).supNorm ^ (-(A / a k)) / (Q i).supNorm := by gcongr
    _ = K * C₁ ^ 2 * (Q i).supNorm ^ (-(A / a k) - 1) := by
        rw [Real.rpow_sub_one hQi.ne']; ring

/-- A weak form of Dirichlet's theorem: for `n ≥ 1` and transcendental `ξ`, infinitely many
nonzero integer polynomials of degree `≤ n` satisfy `|P(ξ)| ≤ ‖P‖^(-1/2)`. -/
private theorem sset_half_infinite (n : ℕ) (hn : 1 ≤ n) (ξ : ℝ) (hξ : Transcendental ℚ ξ) :
    {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧
      |aeval ξ P| ≤ P.supNorm ^ (-(1 / 2 : ℝ))}.Infinite := by
  intro hfin
  set s := {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧
      |aeval ξ P| ≤ P.supNorm ^ (-(1 / 2 : ℝ))} with hs
  obtain ⟨μ, hμ, hμs⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ P ∈ s, μ ≤ |aeval ξ P| := by
    rcases s.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨Q, hQs, hQ⟩ := Set.exists_min_image s (fun P => |aeval ξ P|) hfin hne
      exact ⟨|aeval ξ Q|, abs_pos.mpr (aeval_ne_zero_of_transcendental hξ hQs.1), hQ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|ξ| + 2 + 1 / μ)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := by have : 0 < 1 / μ := by positivity
                             linarith [abs_nonneg ξ]
    exact_mod_cast this
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ξ (n := N) (by omega)
  set P : ℤ[X] := C k * X - C j with hP
  have hPeval : aeval ξ P = k * ξ - j := by simp [hP]
  have hc1 : P.coeff 1 = k := by
    rw [hP, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C]
    simp
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hc1
    omega
  have hPdeg : P.natDegree ≤ n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans hn)
  have hNr : (N : ℝ) ≥ 1 := by exact_mod_cast hN1
  have hkr : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hk0r : (0 : ℝ) < k := by exact_mod_cast hk0
  have hjr : |(j : ℝ)| ≤ N * |ξ| + 1 := by
    have h1 : |(j : ℝ)| ≤ |(k : ℝ) * ξ| + |(k : ℝ) * ξ - j| := by
      have h2 : |(j : ℝ)| = |(k : ℝ) * ξ - ((k : ℝ) * ξ - j)| := by ring_nf
      rw [h2]
      exact abs_sub _ _
    have h3 : |(k : ℝ) * ξ| ≤ N * |ξ| := by
      rw [abs_mul, abs_of_pos hk0r]; exact mul_le_mul_of_nonneg_right hkr (abs_nonneg _)
    have h4 : |(k : ℝ) * ξ - j| ≤ 1 := hjk.trans (by
      rw [div_le_one (by positivity)]; linarith)
    linarith
  have hPnorm : P.supNorm ≤ N * (|ξ| + 2) := by
    have h1 := sn_sub_le (C k * X) (C j)
    rw [sn_C_mul, supNorm_X, supNorm_C, Int.norm_eq_abs] at h1
    have h2 : |((k : ℤ) : ℝ)| = k := abs_of_pos hk0r
    rw [h2] at h1
    nlinarith [abs_nonneg ξ]
  have hPval : |aeval ξ P| ≤ 1 / (N + 1) := by rw [hPeval]; exact hjk
  have hPin : P ∈ s := by
    refine ⟨hP0, hPdeg, hPval.trans ?_⟩
    have hP1 : 0 < P.supNorm := by
      have := (P.supNorm_eq_zero_iff).not.mpr hP0
      exact lt_of_le_of_ne (supNorm_nonneg _) (Ne.symm this)
    have h1 : (N * (|ξ| + 2) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ P.supNorm ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hP1 hPnorm (by norm_num)
    refine le_trans ?_ h1
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
    apply inv_anti₀ (by positivity)
    rw [Real.sqrt_le_left (by positivity)]
    have hξN : |ξ| + 2 ≤ N := by
      have : 0 < 1 / μ := by positivity
      linarith
    nlinarith [abs_nonneg ξ]
  have h1 := hμs P hPin
  have h2 : 1 / ((N : ℝ) + 1) < μ := by
    rw [div_lt_iff₀ (by positivity)]
    have : 1 / μ < N := by linarith [abs_nonneg ξ]
    rw [div_lt_iff₀ hμ] at this
    nlinarith
  linarith

private theorem x_lt_of_low {H W e CM x q : ℝ} (hH : 1 < H) (hCM : CM < H ^ (e / 2))
    (hCM0 : 0 < CM) (hlow : H ^ (-(W + e / 2)) < q) (hq : q ≤ CM * H ^ (-x)) : x < W + e := by
  have hHpos : 0 < H := by linarith
  by_contra h
  push Not at h
  have h1 : H ^ (-x) ≤ H ^ (-(W + e)) := Real.rpow_le_rpow_of_exponent_le hH.le (by linarith)
  have h2 : H ^ (-(W + e)) = H ^ (-(e / 2)) * H ^ (-(W + e / 2)) := by
    rw [← Real.rpow_add hHpos]; ring_nf
  have h3 : CM * H ^ (-(e / 2)) < 1 := by
    rw [Real.rpow_neg hHpos.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hCM
  have h4 : 0 < H ^ (-(W + e / 2)) := by positivity
  have h5 : CM * H ^ (-x) < H ^ (-(W + e / 2)) := by
    calc CM * H ^ (-x) ≤ CM * (H ^ (-(e / 2)) * H ^ (-(W + e / 2))) := by rw [← h2]; gcongr
      _ = (CM * H ^ (-(e / 2))) * H ^ (-(W + e / 2)) := by ring
      _ < 1 * H ^ (-(W + e / 2)) := mul_lt_mul_of_pos_right h3 h4
      _ = H ^ (-(W + e / 2)) := one_mul _
  linarith

open Filter in
private theorem core (n : ℕ) (hn : 2 ≤ n) (ξ : ℝ) (hξ : Transcendental ℚ ξ) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ > 0, ∃ β : ℝ, IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧
      0 < |ξ - β| ∧ |ξ - β| < ρ ∧
      |ξ - β| ≤ C * (height β : ℝ) ^ (-((n : ℝ) / (2 - Real.log 2) - ε) - 1) := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  set Fs : ℝ := (n : ℝ) / (2 - Real.log 2) with hFs
  have hden : 0 < 2 - Real.log 2 := by linarith
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hFs_lt : Fs < n := by rw [hFs, div_lt_iff₀ hden]; nlinarith
  have hFs_ge : 3 / 2 ≤ Fs := by rw [hFs, le_div_iff₀ hden]; nlinarith
  set c₀ : ℝ := (3 * Fs - 2 * n + 1) / 2 with hc₀
  have hc₀pos : 0 < c₀ := by
    have h1 : 2 * (n : ℝ) < 3 * Fs := by
      rw [hFs, mul_div_assoc', lt_div_iff₀ hden]; nlinarith
    rw [hc₀]; linarith
  have hc₀le : c₀ ≤ (n + 1) / 2 := by rw [hc₀]; linarith
  set e : ℝ := min (ε / 4) (min (c₀ / 12) (1 / 8)) with he
  have he0 : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have he1 : e ≤ ε / 4 := min_le_left _ _
  have he2 : e ≤ c₀ / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨CM, B₀, hCM, hfam⟩ := main_family n hn ξ hξ
  have hcor := fun k (hk : k < n) => cor_exp n hn ξ hξ k hk
  choose! K hKpos hK using hcor
  set Kmax : ℝ := ∑ k ∈ Finset.range n, K k with hKmax
  have hKle : ∀ k < n, K k ≤ Kmax := fun k hk =>
    Finset.single_le_sum (fun i hi => (hKpos i (Finset.mem_range.mp hi)).le)
      (Finset.mem_range.mpr hk)
  have hKmaxpos : 0 < Kmax := lt_of_lt_of_le (hKpos 0 (by omega)) (hKle 0 (by omega))
  obtain ⟨Ch, hCh, hheight⟩ := height_bound n
  set Ch' : ℝ := max 1 Ch with hCh'
  have hCh'1 : 1 ≤ Ch' := le_max_left _ _
  have hChle : Ch ≤ Ch' := le_max_right _ _
  set C₁ : ℝ := CM * CM + CM with hC₁
  have hC₁pos : 0 < C₁ := by positivity
  have hξ0 : ξ ≠ 0 := by
    intro h
    apply hξ
    rw [h]
    exact isAlgebraic_zero
  set Cfin : ℝ := Kmax * C₁ ^ 2 * Ch' ^ (Fs - ε + 1) with hCfin
  refine ⟨Cfin, by positivity, fun ρ hρ => ?_⟩
  clear_value Cfin C₁ Ch' Kmax e c₀ Fs
  -- finishing: from a root of a polynomial to the required algebraic number
  have hfinish : ∀ (P' : ℤ[X]) (β E : ℝ), P' ≠ 0 → P'.natDegree ≤ n → aeval β P' = 0 →
      β ≠ ξ → Fs - ε ≤ E → |ξ - β| < ρ → |ξ - β| ≤ Kmax * C₁ ^ 2 * P'.supNorm ^ (-E - 1) →
      ∃ β : ℝ, IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧ 0 < |ξ - β| ∧ |ξ - β| < ρ ∧
        |ξ - β| ≤ Cfin * (height β : ℝ) ^ (-(Fs - ε) - 1) := by
    intro P' β E hP' hP'n hroot hne hE hρβ hbd
    obtain ⟨halg, hdeg, hh1, hhle⟩ := hheight P' hP' hP'n β hroot
    refine ⟨β, halg, hdeg, abs_pos.mpr (sub_ne_zero.mpr hne.symm), hρβ, ?_⟩
    have hP'1 : 1 ≤ P'.supNorm := one_le_supNorm_int hP'
    have hexp : -(Fs - ε) - 1 ≤ 0 := by linarith
    have h1 : P'.supNorm ^ (-E - 1) ≤ P'.supNorm ^ (-(Fs - ε) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hP'1 (by linarith)
    have hhpos : 0 < (height β : ℝ) := by linarith
    have h2 : (height β : ℝ) / Ch' ≤ P'.supNorm := by
      rw [div_le_iff₀ (by positivity)]
      calc (height β : ℝ) ≤ Ch * P'.supNorm := hhle
        _ ≤ Ch' * P'.supNorm := mul_le_mul_of_nonneg_right hChle (by linarith)
        _ = P'.supNorm * Ch' := mul_comm _ _
    have h3 : P'.supNorm ^ (-(Fs - ε) - 1) ≤ ((height β : ℝ) / Ch') ^ (-(Fs - ε) - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2 hexp
    have h4 : ((height β : ℝ) / Ch') ^ (-(Fs - ε) - 1) =
        Ch' ^ (Fs - ε + 1) * (height β : ℝ) ^ (-(Fs - ε) - 1) := by
      rw [Real.div_rpow hhpos.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
        mul_comm]
      ring_nf
    calc |ξ - β| ≤ Kmax * C₁ ^ 2 * P'.supNorm ^ (-E - 1) := hbd
      _ ≤ Kmax * C₁ ^ 2 * ((height β : ℝ) / Ch') ^ (-(Fs - ε) - 1) := by
          gcongr; exact h1.trans h3
      _ = Cfin * (height β : ℝ) ^ (-(Fs - ε) - 1) := by rw [h4, hCfin]; ring
  -- the general branch, using the optimisation lemma
  have hbranch : ∀ Q : ℕ → ℤ[X], (∀ i ≤ n, (Q i).natDegree ≤ n) →
      LinearIndependent ℝ (fun i : Fin (n + 1) => (Q i).map (Int.castRingHom ℝ)) →
      IsCoprime ((Q 0).map (Int.castRingHom ℝ)) ((Q 1).map (Int.castRingHom ℝ)) →
      (∀ i j, i ≤ j → j ≤ n → (Q i).supNorm ≤ (Q j).supNorm) →
      1 < (Q 1).supNorm →
      Kmax * C₁ ^ 3 * (Q 1).supNorm ^ (-(c₀ / 2)) < 1 →
      Kmax * C₁ ^ 2 * (Q 1).supNorm ^ (-(1 / 2 : ℝ)) < min (min 1 |ξ|) ρ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 * e →
      (∀ i ≤ n, |aeval ξ (Q i)| ≤ C₁ * (Q 1).supNorm ^
        (-((∑ i ∈ Finset.range n, Real.log (Q (i + 1)).supNorm / Real.log (Q 1).supNorm) - t))) →
      ∃ β : ℝ, IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧ 0 < |ξ - β| ∧ |ξ - β| < ρ ∧
        |ξ - β| ≤ Cfin * (height β : ℝ) ^ (-(Fs - ε) - 1) := by
    intro Q hQn hli hcop hmono hH1 hL2 hL3 t ht0 ht hval
    set H := (Q 1).supNorm with hHdef
    have hlogH : 0 < Real.log H := Real.log_pos hH1
    set a : ℕ → ℝ := fun i => Real.log (Q (i + 1)).supNorm / Real.log H with ha
    set x := ∑ i ∈ Finset.range n, a i with hx
    have ha0 : a 0 = 1 := by simp only [ha, zero_add]; exact div_self hlogH.ne'
    have ha1 : ∀ i < n, 1 ≤ a i := by
      intro i hi
      simp only [ha]
      rw [le_div_iff₀ hlogH, one_mul]
      exact Real.log_le_log (by linarith) (hmono 1 (i + 1) (by omega) (by omega))
    set Ak : ℕ → ℝ := fun k => 2 * (x - n) + ∑ i ∈ Finset.range (k + 1), (2 - a i) with hAk
    obtain ⟨k, hkmem, hkmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => Ak k / a k)
      ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hk : k < n := Finset.mem_range.mp hkmem
    set F := Ak k / a k with hFdef
    have hak : 1 ≤ a k := ha1 k hk
    have hF : ∀ j < n, Ak j ≤ F * a j := by
      intro j hj
      have := hkmax j (Finset.mem_range.mpr hj)
      rwa [div_le_iff₀ (by linarith [ha1 j hj])] at this
    have hFs_le : Fs ≤ F := by rw [hFs]; exact opt_bound n hn a F ha0 ha1 hF
    have hAk_eq : Ak k = F * a k := by rw [hFdef]; field_simp
    have hA0 : Ak 0 = 2 * (x - n) + 1 := by
      simp only [hAk, zero_add, Finset.sum_range_one, ha0]; ring
    have hF0 : 2 * (x - n) + 1 ≤ F := by
      have := hF 0 (by omega); rwa [ha0, mul_one, hA0] at this
    have hFAk : F ≤ Ak k := by rw [hAk_eq]; exact le_mul_of_one_le_right (by linarith) hak
    have hmargin : c₀ ≤ 2 * Ak k - x := by
      rcases le_total (2 * (x - n) + 1) Fs with h | h
      · rw [hc₀]; linarith
      · rw [hc₀]; linarith
    set y := x - t with hy
    set A := Ak k - 2 * t with hA
    have hA_formula : A = 2 * y - 2 * ((n : ℝ) - 1 - k) - ∑ i ∈ Finset.range (k + 1),
        Real.log (Q (i + 1)).supNorm / Real.log (Q 1).supNorm := by
      have hs : ∑ i ∈ Finset.range (k + 1), (2 - a i) =
          2 * (k + 1) - ∑ i ∈ Finset.range (k + 1), a i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      simp only [hA, hAk, hy, hs]
      ring
    have hAge : 1 ≤ A := by rw [hA]; linarith
    have hyA : y - 2 * A ≤ -(c₀ / 2) := by rw [hy, hA]; linarith
    have hHpos : 0 < H := by linarith
    have hpow1 : H ^ (y - 2 * A) ≤ H ^ (-(c₀ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hH1.le hyA
    have hpow2 : H ^ (-A) ≤ H ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hH1.le (by linarith)
    have hKk := hKle k hk
    have hsm1 : K k * C₁ ^ 3 * H ^ (y - 2 * A) < 1 := by
      calc K k * C₁ ^ 3 * H ^ (y - 2 * A) ≤ Kmax * C₁ ^ 3 * H ^ (-(c₀ / 2)) := by
            gcongr
        _ < 1 := hL2
    have hsm2 : K k * C₁ ^ 2 * H ^ (-A) < min 1 |ξ| := by
      calc K k * C₁ ^ 2 * H ^ (-A) ≤ Kmax * C₁ ^ 2 * H ^ (-(1 / 2 : ℝ)) := by gcongr
        _ < min (min 1 |ξ|) ρ := hL3
        _ ≤ min 1 |ξ| := min_le_left _ _
    obtain ⟨i, hi, β, hβ, hβξ, hd1, hd2⟩ :=
      hK k hk Q hQn hli hcop hmono hH1 y C₁ A hC₁pos hval hA_formula (by linarith) hsm1 hsm2
    have hQi : Q i ≠ 0 := by
      have := hli.ne_zero ⟨i, by omega⟩
      intro h; apply this; simp [h]
    refine hfinish (Q i) β (A / a k) hQi (hQn i (by omega)) hβ hβξ ?_ ?_ ?_
    · have h1 : A / a k = F - 2 * t / a k := by
        rw [hA, hAk_eq]; field_simp
      have h2 : 2 * t / a k ≤ 2 * t := div_le_self (by linarith) hak
      rw [h1]; linarith
    · calc |ξ - β| ≤ K k * C₁ ^ 2 * H ^ (-A) := hd1
        _ ≤ Kmax * C₁ ^ 2 * H ^ (-(1 / 2 : ℝ)) := by gcongr
        _ < min (min 1 |ξ|) ρ := hL3
        _ ≤ ρ := min_le_right _ _
    · refine hd2.trans ?_
      gcongr
      exact Real.rpow_nonneg (supNorm_nonneg _) _
  -- the branch with `k = 0` (used when `ξ` has very good polynomial approximations)
  have hbranchA : ∀ Q : ℕ → ℤ[X], (∀ i ≤ n, (Q i).natDegree ≤ n) →
      LinearIndependent ℝ (fun i : Fin (n + 1) => (Q i).map (Int.castRingHom ℝ)) →
      IsCoprime ((Q 0).map (Int.castRingHom ℝ)) ((Q 1).map (Int.castRingHom ℝ)) →
      (∀ i j, i ≤ j → j ≤ n → (Q i).supNorm ≤ (Q j).supNorm) →
      1 < (Q 1).supNorm →
      Kmax * C₁ ^ 3 * (Q 1).supNorm ^ (-(c₀ / 2)) < 1 →
      Kmax * C₁ ^ 2 * (Q 1).supNorm ^ (-(1 / 2 : ℝ)) < min (min 1 |ξ|) ρ →
      (∀ i ≤ n, |aeval ξ (Q i)| ≤ C₁ * (Q 1).supNorm ^ (-(2 * (n : ℝ)))) →
      ∃ β : ℝ, IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧ 0 < |ξ - β| ∧ |ξ - β| < ρ ∧
        |ξ - β| ≤ Cfin * (height β : ℝ) ^ (-(Fs - ε) - 1) := by
    intro Q hQn hli hcop hmono hH1 hL2 hL3 hval
    set H := (Q 1).supNorm with hHdef
    have hlogH : 0 < Real.log H := Real.log_pos hH1
    set A : ℝ := 2 * n + 1 with hA
    have hA_formula : A = 2 * (2 * (n : ℝ)) - 2 * ((n : ℝ) - 1 - ((0 : ℕ) : ℝ)) -
        ∑ i ∈ Finset.range (0 + 1), Real.log (Q (i + 1)).supNorm / Real.log (Q 1).supNorm := by
      simp only [zero_add, Finset.sum_range_one, Nat.cast_zero]
      rw [div_self hlogH.ne']; ring
    have hyA : 2 * (n : ℝ) - 2 * A ≤ -(c₀ / 2) := by rw [hA]; linarith
    have hpow1 : H ^ (2 * (n : ℝ) - 2 * A) ≤ H ^ (-(c₀ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hH1.le hyA
    have hpow2 : H ^ (-A) ≤ H ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hH1.le (by rw [hA]; linarith)
    have hKk := hKle 0 (by omega)
    have hsm1 : K 0 * C₁ ^ 3 * H ^ (2 * (n : ℝ) - 2 * A) < 1 := by
      calc K 0 * C₁ ^ 3 * H ^ (2 * (n : ℝ) - 2 * A) ≤ Kmax * C₁ ^ 3 * H ^ (-(c₀ / 2)) := by
            gcongr
        _ < 1 := hL2
    have hsm2 : K 0 * C₁ ^ 2 * H ^ (-A) < min 1 |ξ| := by
      calc K 0 * C₁ ^ 2 * H ^ (-A) ≤ Kmax * C₁ ^ 2 * H ^ (-(1 / 2 : ℝ)) := by gcongr
        _ < min (min 1 |ξ|) ρ := hL3
        _ ≤ min 1 |ξ| := min_le_left _ _
    obtain ⟨i, hi, β, hβ, hβξ, hd1, hd2⟩ := hK 0 (by omega) Q hQn hli hcop hmono hH1
      (2 * n) C₁ A hC₁pos hval hA_formula (by positivity) hsm1 hsm2
    have hQi : Q i ≠ 0 := by
      have := hli.ne_zero ⟨i, by omega⟩
      intro h; apply this; simp [h]
    refine hfinish (Q i) β (A / (Real.log (Q (0 + 1)).supNorm / Real.log (Q 1).supNorm)) hQi
      (hQn i (by omega)) hβ hβξ ?_ ?_ ?_
    · rw [zero_add, div_self hlogH.ne', div_one, hA]; linarith
    · calc |ξ - β| ≤ K 0 * C₁ ^ 2 * H ^ (-A) := hd1
        _ ≤ Kmax * C₁ ^ 2 * H ^ (-(1 / 2 : ℝ)) := by gcongr
        _ < min (min 1 |ξ|) ρ := hL3
        _ ≤ ρ := min_le_right _ _
    · refine hd2.trans ?_
      gcongr
      exact Real.rpow_nonneg (supNorm_nonneg _) _
  -- running the construction for an irreducible `P`; the case `|Q₀(ξ)| < |P(ξ)|` is left open
  have hgo : ∀ P : ℤ[X], Irreducible P → 1 ≤ P.natDegree → P.natDegree ≤ n →
      1 < P.supNorm → B₀ ≤ P.supNorm →
      Kmax * C₁ ^ 3 * P.supNorm ^ (-(c₀ / 2)) < 1 →
      Kmax * C₁ ^ 2 * P.supNorm ^ (-(1 / 2 : ℝ)) < min (min 1 |ξ|) ρ →
      (∀ Q : ℕ → ℤ[X], (∀ i ≤ n, (Q i).natDegree ≤ n) →
        LinearIndependent ℝ (fun i : Fin (n + 1) => (Q i).map (Int.castRingHom ℝ)) →
        Q 1 = P →
        IsCoprime ((Q 0).map (Int.castRingHom ℝ)) ((Q 1).map (Int.castRingHom ℝ)) →
        (∀ i j, i ≤ j → j ≤ n → (Q i).supNorm ≤ (Q j).supNorm) →
        (∀ i ≤ n, |aeval ξ (Q i)| ≤ CM * |aeval ξ P|) →
        (n : ℝ) ≤ ∑ i ∈ Finset.range n, Real.log (Q (i + 1)).supNorm / Real.log P.supNorm →
        |aeval ξ (Q 0)| ≤ CM * P.supNorm ^
          (-(∑ i ∈ Finset.range n, Real.log (Q (i + 1)).supNorm / Real.log P.supNorm)) →
        ∃ β : ℝ, IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧ 0 < |ξ - β| ∧ |ξ - β| < ρ ∧
          |ξ - β| ≤ Cfin * (height β : ℝ) ^ (-(Fs - ε) - 1)) →
      ∃ β : ℝ, IsAlgebraic ℚ β ∧ (minpoly ℚ β).natDegree ≤ n ∧ 0 < |ξ - β| ∧ |ξ - β| < ρ ∧
        |ξ - β| ≤ Cfin * (height β : ℝ) ^ (-(Fs - ε) - 1) := by
    intro P hirr hd1 hdn hP1 hPB hL2 hL3 hP₁
    obtain ⟨Q, hQn, hli, hQ1, hcop, hmono, hvalQ, hprodQ⟩ := hfam P hirr hd1 hdn hPB
    set H := P.supNorm with hHdef
    have hHpos : 0 < H := by linarith
    have hlogH : 0 < Real.log H := Real.log_pos hP1
    set x := ∑ i ∈ Finset.range n, Real.log (Q (i + 1)).supNorm / Real.log H with hx
    have hHle : ∀ i < n, H ≤ (Q (i + 1)).supNorm := by
      intro i hi
      have := hmono 1 (i + 1) (by omega) (by omega)
      rwa [hQ1] at this
    have hQpos : ∀ i < n, 0 < (Q (i + 1)).supNorm := fun i hi => hHpos.trans_le (hHle i hi)
    have hprodx : ∏ i ∈ Finset.range n, (Q (i + 1)).supNorm = H ^ x := by
      rw [hx, Real.rpow_sum_of_pos hHpos]
      refine Finset.prod_congr rfl fun i hi => ?_
      exact (rpow_logratio hP1 (hQpos i (Finset.mem_range.mp hi))).symm
    have hxn : (n : ℝ) ≤ x := by
      have h1 : ∀ i ∈ Finset.range n, (1 : ℝ) ≤ Real.log (Q (i + 1)).supNorm / Real.log H := by
        intro i hi
        rw [le_div_iff₀ hlogH, one_mul]
        exact Real.log_le_log hHpos (hHle i (Finset.mem_range.mp hi))
      have := Finset.sum_le_sum h1
      simpa using this
    have hQ0x : |aeval ξ (Q 0)| ≤ CM * H ^ (-x) := by
      have h1 : 0 < H ^ x := by positivity
      rw [Real.rpow_neg hHpos.le, ← div_eq_mul_inv, le_div_iff₀ h1, ← hprodx]
      exact hprodQ
    rcases le_or_gt |aeval ξ P| |aeval ξ (Q 0)| with h0 | h1
    · refine hbranch Q hQn hli hcop hmono (hQ1 ▸ hP1) (hQ1 ▸ hL2) (hQ1 ▸ hL3) 0 le_rfl
        (by linarith) fun i hi => ?_
      rw [hQ1, sub_zero]
      calc |aeval ξ (Q i)| ≤ CM * max |aeval ξ (Q 0)| |aeval ξ P| := hvalQ i hi
        _ = CM * |aeval ξ (Q 0)| := by rw [max_eq_left h0]
        _ ≤ CM * (CM * H ^ (-x)) := by gcongr
        _ ≤ C₁ * H ^ (-x) := by
            rw [← mul_assoc]
            gcongr
            rw [hC₁]; linarith
    · refine hP₁ Q hQn hli hQ1 hcop hmono (fun i hi => ?_) hxn hQ0x
      calc |aeval ξ (Q i)| ≤ CM * max |aeval ξ (Q 0)| |aeval ξ P| := hvalQ i hi
        _ = CM * |aeval ξ P| := by rw [max_eq_right h1.le]
  -- eventual bounds in `H`
  have hev1 : ∀ᶠ H : ℝ in atTop, 1 < H ∧ B₀ ≤ H :=
    (eventually_gt_atTop 1).and (eventually_ge_atTop B₀)
  have hev2 : ∀ᶠ H : ℝ in atTop, Kmax * C₁ ^ 3 * H ^ (-(c₀ / 2)) < 1 := by
    have h := (tendsto_rpow_neg_atTop (by positivity : 0 < c₀ / 2)).const_mul (Kmax * C₁ ^ 3)
    rw [mul_zero] at h
    exact h.eventually_lt_const one_pos
  have hev3 : ∀ᶠ H : ℝ in atTop, Kmax * C₁ ^ 2 * H ^ (-(1 / 2 : ℝ)) < min (min 1 |ξ|) ρ := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Kmax * C₁ ^ 2)
    rw [mul_zero] at h
    exact h.eventually_lt_const (lt_min (lt_min one_pos (abs_pos.mpr hξ0)) hρ)
  obtain ⟨Sset, hSset⟩ : ∃ S : ℝ → Set ℤ[X], S = fun w => {P : ℤ[X] | P ≠ 0 ∧
      P.natDegree ≤ n ∧ |aeval ξ P| ≤ P.supNorm ^ (-w)} := ⟨_, rfl⟩
  have hSmem : ∀ w P, P ∈ Sset w ↔ P ≠ 0 ∧ P.natDegree ≤ n ∧
      |aeval ξ P| ≤ P.supNorm ^ (-w) := by
    intro w P; rw [hSset]; rfl
  have hSmono : ∀ w w', w' ≤ w → Sset w ⊆ Sset w' := by
    intro w w' hw P hP
    rw [hSmem] at hP ⊢
    refine ⟨hP.1, hP.2.1, hP.2.2.trans ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le (one_le_supNorm_int hP.1) (by linarith)
  by_cases hA : (Sset (2 * n + 1)).Infinite
  · -- Case A: very good polynomial approximations exist
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
    have hA' : {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧
        |aeval ξ P| ≤ P.supNorm ^ (-(2 * (n : ℝ) + 1))}.Infinite := by
      rw [hSset] at hA; exact hA
    obtain ⟨P, hirr, hd1, hdn, hPB, hPval⟩ :=
      exists_irreducible_good n ξ hξ (2 * n) (2 * n + 1) (by linarith) (by positivity) hA' B
    obtain ⟨⟨hP1, hPB₀⟩, hP2, hP3⟩ := hB _ hPB.le
    refine hgo P hirr hd1 hdn hP1 hPB₀ hP2 hP3 fun Q hQn hli hQ1 hcop hmono hvalP _ _ => ?_
    refine hbranchA Q hQn hli hcop hmono (hQ1 ▸ hP1) (hQ1 ▸ hP2) (hQ1 ▸ hP3) fun i hi => ?_
    rw [hQ1]
    calc |aeval ξ (Q i)| ≤ CM * |aeval ξ P| := hvalP i hi
      _ ≤ CM * P.supNorm ^ (-(2 * (n : ℝ))) := by gcongr
      _ ≤ C₁ * P.supNorm ^ (-(2 * (n : ℝ))) := by
          gcongr
          rw [hC₁]; nlinarith
  · -- Case B: the exponent `W` of polynomial approximation is finite
    obtain ⟨Wset, hWset⟩ : ∃ S : Set ℝ, S = {w : ℝ | (Sset w).Infinite} := ⟨_, rfl⟩
    have hWmem : ∀ w, w ∈ Wset ↔ (Sset w).Infinite := by intro w; rw [hWset]; rfl
    have hhalf : (1 / 2 : ℝ) ∈ Wset := by
      rw [hWmem, hSset]; exact sset_half_infinite n (by omega) ξ hξ
    have hbdd : ∀ w ∈ Wset, w ≤ 2 * n + 1 := by
      intro w hw
      by_contra h
      push Not at h
      exact hA (Set.Infinite.mono (hSmono w _ h.le) ((hWmem w).mp hw))
    have hbddA : BddAbove Wset := ⟨2 * n + 1, hbdd⟩
    obtain ⟨W, hW⟩ : ∃ W, W = sSup Wset := ⟨_, rfl⟩
    have hW1 : 1 / 2 ≤ W := by rw [hW]; exact le_csSup hbddA hhalf
    have hWfin : (Sset (W + e / 2)).Finite := by
      by_contra h
      have h1 : W + e / 2 ≤ sSup Wset := le_csSup hbddA ((hWmem _).mpr h)
      rw [← hW] at h1
      linarith
    obtain ⟨BW, hBW⟩ := (hWfin.image Polynomial.supNorm).bddAbove
    obtain ⟨Tset, hTset⟩ : ∃ T : Set ℤ[X],
        T = {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧ P.supNorm ≤ BW} := ⟨_, rfl⟩
    have hTfin : Tset.Finite := by
      rw [hTset]; exact (finite_bdd n BW).subset fun P hP => ⟨hP.2.1, hP.2.2⟩
    obtain ⟨μ, hμ, hμT⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ P ∈ Tset, μ ≤ |aeval ξ P| := by
      rcases Tset.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, by simp [hemp]⟩
      · obtain ⟨Q, hQs, hQ⟩ := Set.exists_min_image Tset (fun P => |aeval ξ P|) hTfin hne
        rw [hTset] at hQs
        exact ⟨|aeval ξ Q|, abs_pos.mpr (aeval_ne_zero_of_transcendental hξ hQs.1), hQ⟩
    obtain ⟨s, hs, hsW⟩ := exists_lt_of_lt_csSup ⟨_, hhalf⟩ (show W - e < sSup Wset by
      rw [← hW]; linarith)
    have hev4 : ∀ᶠ H : ℝ in atTop, CM * H ^ (-(n : ℝ)) < μ := by
      have h := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < n)).const_mul CM
      rw [mul_zero] at h
      exact h.eventually_lt_const hμ
    have hev5 : ∀ᶠ H : ℝ in atTop, CM < H ^ (e / 2) :=
      (tendsto_rpow_atTop (by positivity : 0 < e / 2)).eventually_gt_atTop CM
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
    have hs' : {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n ∧
        |aeval ξ P| ≤ P.supNorm ^ (-s)}.Infinite := by
      have := (hWmem s).mp hs; rw [hSset] at this; exact this
    obtain ⟨P, hirr, hd1, hdn, hPB, hPval⟩ :=
      exists_irreducible_good n ξ hξ (W - e) s hsW (by linarith) hs' B
    obtain ⟨⟨hP1, hPB₀⟩, hP2, hP3, hP4, hP5⟩ := hB _ hPB.le
    refine hgo P hirr hd1 hdn hP1 hPB₀ hP2 hP3 fun Q hQn hli hQ1 hcop hmono hvalP hxn hQ0x => ?_
    clear hfam hK hheight hfinish hbranchA hgo hev1 hev2 hev3 hev4 hev5 hB
    set H := P.supNorm with hHdef
    have hHpos : 0 < H := lt_trans one_pos hP1
    set x := ∑ i ∈ Finset.range n, Real.log (Q (i + 1)).supNorm / Real.log H with hx
    have hQ0ne : Q 0 ≠ 0 := by
      have := hli.ne_zero ⟨0, by omega⟩
      intro h; apply this; simp [h]
    have hQ0big : BW < (Q 0).supNorm := by
      by_contra h
      push Not at h
      have hT : Q 0 ∈ Tset := by rw [hTset]; exact ⟨hQ0ne, hQn 0 (by omega), h⟩
      have h1 := hμT _ hT
      have h2 : |aeval ξ (Q 0)| ≤ CM * H ^ (-(n : ℝ)) :=
        hQ0x.trans (by gcongr; exact hP1.le)
      exact absurd (h1.trans h2) (not_le.mpr hP4)
    have hQ0low : (Q 0).supNorm ^ (-(W + e / 2)) < |aeval ξ (Q 0)| := by
      by_contra h
      push Not at h
      have hmem : Q 0 ∈ Sset (W + e / 2) := (hSmem _ _).mpr ⟨hQ0ne, hQn 0 (by omega), h⟩
      have := hBW ⟨Q 0, hmem, rfl⟩
      exact absurd this (not_le.mpr hQ0big)
    have hQ0le : (Q 0).supNorm ≤ H := by
      have := hmono 0 1 (by omega) (by omega); rwa [hQ1] at this
    have hQ0pos : 0 < (Q 0).supNorm := lt_of_lt_of_le one_pos (one_le_supNorm_int hQ0ne)
    have hWe : -(W + e / 2) ≤ 0 := by linarith only [hW1, he0]
    have hHlow : H ^ (-(W + e / 2)) ≤ (Q 0).supNorm ^ (-(W + e / 2)) :=
      Real.rpow_le_rpow_of_nonpos hQ0pos hQ0le hWe
    have hxW : x < W + e := x_lt_of_low hP1 hP5 hCM (hHlow.trans_lt hQ0low) hQ0x
    refine hbranch Q hQn hli hcop hmono (hQ1 ▸ hP1) (hQ1 ▸ hP2) (hQ1 ▸ hP3) (2 * e)
      (by linarith only [he0]) le_rfl fun i hi => ?_
    rw [hQ1]
    have hCMC : CM ≤ C₁ := by rw [hC₁]; nlinarith only [hCM]
    calc |aeval ξ (Q i)| ≤ CM * |aeval ξ P| := hvalP i hi
      _ ≤ CM * H ^ (-(W - e)) := mul_le_mul_of_nonneg_left hPval hCM.le
      _ ≤ CM * H ^ (-(x - 2 * e)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith only [hxW])) hCM.le
      _ ≤ C₁ * H ^ (-(x - 2 * e)) := mul_le_mul_of_nonneg_right hCMC (Real.rpow_nonneg hHpos.le _)

end MathlibExt.NumberTheory.OnApproximationOfReals

namespace MathlibExt.NumberTheory.OnApproximationOfRealsWanted

namespace OnApproximationOfReals

open NNReal ENNReal

/--
**Poëls' lower bound for the classical exponent.** Let $n \ge 2$ be an integer and let
$a = 1/(2 - \log 2)$. For every real number $\xi$ that is transcendental over $\mathbb{Q}$, the
classical exponent of approximation to $\xi$ by real algebraic numbers of degree at most $n$
satisfies $\omega^*_n(\xi) \ge a n$.

Source: A. Poëls, `On approximation to a real number by algebraic numbers of bounded degree`, Annals of Math, 201 (1) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-1-OnApproximationOfReals.lean Via leanprover/lean-eval@38361be, problem `annals_on_approximation_of_reals`.
-/
public theorem theorem_1_1 (n : ℕ) (hn : n ≥ 2) (ξ : ℝ) (hξ : Transcendental ℚ ξ) :
    letI a : ℝ := 1 / (2 - Real.log 2)
    (ω⋆ n ξ : EReal) ≥ (a : EReal) * n := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hden : 0 < 2 - Real.log 2 := by linarith
  set Fs : ℝ := (n : ℝ) / (2 - Real.log 2) with hFs
  have hFs0 : 0 ≤ Fs := by positivity
  -- every exponent below `Fs` admits infinitely many approximations
  have key : ∀ ω : ℝ≥0, 0 < ω → (ω : ℝ) < Fs → ω ∈ ω_stars n ξ := by
    intro ω hω0 hωF
    refine ⟨hω0, ?_⟩
    set ε : ℝ := min ((Fs - ω) / 2) 1 with hε
    have hε0 : 0 < ε := lt_min (by linarith) one_pos
    have hε1 : ε ≤ 1 := min_le_right _ _
    have hε2 : ε ≤ (Fs - ω) / 2 := min_le_left _ _
    obtain ⟨C, hC, hcore⟩ := MathlibExt.NumberTheory.OnApproximationOfReals.core n hn ξ hξ ε
      hε0 hε1
    have hgap : 0 < Fs - ε - ω := by linarith
    have hev : ∀ᶠ H : ℝ in Filter.atTop, 1 ≤ H ∧ C * H ^ (-(Fs - ε - ω)) ≤ 1 := by
      refine (Filter.eventually_ge_atTop 1).and ?_
      have h := (tendsto_rpow_neg_atTop hgap).const_mul C
      rw [mul_zero] at h
      exact (h.eventually_lt_const one_pos).mono fun H hH => hH.le
    obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨ρ₀, hρ₀, hfar⟩ :=
      MathlibExt.NumberTheory.OnApproximationOfReals.far_of_height_le n ξ hξ H₀
    intro hfin
    set S := {α : AlgebraicDegLE n | 0 < ‖ξ - α.1‖ ∧
      ‖ξ - α.1‖ ≤ (height α.1 : ℝ) ^ (-(ω : ℝ) - 1)} with hS
    obtain ⟨ρ₁, hρ₁, hρ₁S⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ α ∈ S, ρ₁ ≤ ‖ξ - α.1‖ := by
      rcases S.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨α, hαS, hα⟩ := Set.exists_min_image S (fun α => ‖ξ - α.1‖) hfin hne
        exact ⟨‖ξ - α.1‖, hαS.1, hα⟩
    obtain ⟨β, halg, hdeg, hpos, hlt, hbd⟩ := hcore (min ρ₀ ρ₁) (lt_min hρ₀ hρ₁)
    have hH : H₀ < (height β : ℝ) := by
      by_contra h
      push Not at h
      have := hfar β halg hdeg h
      have := min_le_left ρ₀ ρ₁
      linarith
    obtain ⟨hH1, hHC⟩ := hH₀ _ hH.le
    have hαS : (⟨β, halg, hdeg⟩ : AlgebraicDegLE n) ∈ S := by
      refine ⟨by rw [Real.norm_eq_abs]; exact hpos, ?_⟩
      rw [Real.norm_eq_abs]
      refine hbd.trans ?_
      have hHpos : 0 < (height β : ℝ) := by linarith
      have h1 : (height β : ℝ) ^ (-(Fs - ε) - 1) =
          (height β : ℝ) ^ (-(Fs - ε - ω)) * (height β : ℝ) ^ (-(ω : ℝ) - 1) := by
        rw [← Real.rpow_add hHpos]; ring_nf
      rw [h1, ← mul_assoc]
      have h2 : 0 ≤ (height β : ℝ) ^ (-(ω : ℝ) - 1) := by positivity
      calc C * (height β : ℝ) ^ (-(Fs - ε - ω)) * (height β : ℝ) ^ (-(ω : ℝ) - 1)
          ≤ 1 * (height β : ℝ) ^ (-(ω : ℝ) - 1) := mul_le_mul_of_nonneg_right hHC h2
        _ = (height β : ℝ) ^ (-(ω : ℝ) - 1) := one_mul _
    have h1 := hρ₁S _ hαS
    have h2 := min_le_right ρ₀ ρ₁
    rw [Real.norm_eq_abs] at h1
    linarith
  -- the supremum is at least `Fs`
  have hsup : ENNReal.ofReal Fs ≤ classicalExponent n ξ := by
    by_contra h
    push Not at h
    obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hq0 : 0 < q := by
      have h0 : (0 : ℝ≥0∞) < q := lt_of_le_of_lt zero_le hq1
      exact_mod_cast h0
    have hqF : (q : ℝ) < Fs := by
      rw [← ENNReal.ofReal_coe_nnreal] at hq2
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg q.2).mp hq2
    have hle : (q : ℝ≥0∞) ≤ classicalExponent n ξ := le_sSup ⟨q, key q hq0 hqF, rfl⟩
    exact absurd hq1 (not_lt.mpr hle)
  have h1 : ((1 / (2 - Real.log 2) : ℝ) : EReal) * (n : EReal) =
      ((ENNReal.ofReal Fs : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hFs0, hFs]
    have : ((n : ℕ) : EReal) = ((n : ℝ) : EReal) := rfl
    rw [this, ← EReal.coe_mul]
    congr 1
    ring
  rw [ge_iff_le, h1]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsup

end OnApproximationOfReals

end MathlibExt.NumberTheory.OnApproximationOfRealsWanted
