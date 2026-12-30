/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sendov's conjecture

This module defines the admissible radii in Sendov's problem and the Sendov radius, their infimum,
and proves Sendov's conjecture: the Sendov radius is at most `1`. In fact the radius `1` itself is
admissible: if all the zeros of a complex polynomial of degree at least two lie in the closed unit
disk, then every zero has a critical point at distance at most one.

## Proof

The lemmas and checks named in this section are private declarations in the namespace
`MathlibExt.Analysis.SendovRadiusConstantWanted`.

Let `f` have degree `n = m + 1 ≥ 2` and all its zeros in the closed unit disk, let `lam` be a zero,
and suppose that every critical point `ζ i` is at distance more than one from `lam`. After a slight
shrinking of the picture, `a = ‖lam‖ < 1`. Then `a ≠ 0`, and the numbers
`γ i = (lam / a) / (lam - ζ i)` have norm at most one. Writing `f w / (w - lam)` as the mean of `f'`
over the segment from `lam` to `w`, and comparing it with its value at `w = lam`, gives two
inequalities (`origin_polar`), where the integrals are over `s ∈ [0, 1]`:

* `n * ‖∫ ∏ (1 - s * a * γ i)‖ ≤ 1`, from `w = 0`, since the product of the other zeros has norm at
  most one;
* `1 ≤ ‖∫ ∏ (a + s * (1 - a ^ 2) * γ i)‖`, from `w = 1 / conj lam`, since
  `‖lam - z‖ ≤ ‖1 - conj lam * z‖` for every zero `z`.

Let `c` be the mean of the `γ i` and `x` the mean of their real parts.

* The second inequality and the inequality of arithmetic and geometric means give a real `r > a`
  with `r ^ 2 ≤ 1 + (1 - a ^ 2) * (2 * a * x - a ^ 2)` and `n * (r - a) ≤ r ^ n - a ^ n`
  (`polar_scalar`). For `n ≤ 5` this is already contradictory (`false_of_small`).
* The derivative of `(1 - s * a * c) * ∏ (1 - s * a * γ i)` in `s` (`hasDerivAt_weighted_prod`),
  integrated over `[0, 1]`, and the first inequality give `1 ≤ p ^ n + a * ‖c‖ + C * (1 - ‖c‖ ^ 2)`
  for every `p ≥ 0` with `1 + a ^ 2 - 2 * a * x ≤ p ^ 2`, where `C` is a constant that bounds the
  variance term. This is impossible if `C ≤ 1 / 2` and `p ^ n < x * (1 - a)`
  (`false_of_scalarBound`).
* Suitable `p` and `C` exist by the inequalities for `r` (`scalar_all`). For `5 ≤ m < 300` the
  interval `0 < a < 1` is covered by finitely many cells, on which rational bounds are checked by
  evaluation in the kernel (`degreeOK`, `degreeOK_sound`). For `300 ≤ m` they follow from
  exponential estimates (`large_all`).

## Main definitions

* `MathlibExt.Analysis.SendovRadiusConstantWanted.IsAdmissibleRadius`: the admissible radii.
* `MathlibExt.Analysis.SendovRadiusConstantWanted.sendovRadius`: the infimum of the admissible
  radii.
* `MathlibExt.Analysis.SendovRadiusConstantWanted.sendovConjecture`: the proposition that the Sendov
  radius is at most `1`.
* `MathlibExt.Analysis.SendovRadiusConstantWanted.lowerBoundOne` and
  `MathlibExt.Analysis.SendovRadiusConstantWanted.upperBoundTwo`: the propositions that the Sendov
  radius is at least `1`, and at most `2`.

## Main results

* `MathlibExt.Analysis.SendovRadiusConstantWanted.IsAdmissibleRadius.mono`: a radius larger than an
  admissible radius is admissible.
* `MathlibExt.Analysis.SendovRadiusConstantWanted.bddBelow_admissibleRadii`: the set of admissible
  radii is bounded below.
* `MathlibExt.Analysis.SendovRadiusConstantWanted.sendovRadius_le_of_isAdmissibleRadius`: the Sendov
  radius is at most every admissible radius.
* `MathlibExt.Analysis.SendovRadiusConstantWanted.isAdmissibleRadius_one`: the radius `1` is
  admissible in Sendov's problem for every degree `n ≥ 2`.
* `MathlibExt.Analysis.SendovRadiusConstantWanted.sendovConjecture_holds`: Sendov's conjecture.

## References

Sendov's conjecture was first proved for every degree n ≥ 2 by Lech Mazur, "A computer-assisted
proof of Sendov's conjecture" (5 August 2026) (not read; unverified). Terence Tao simplified and
explained that proof in "A digestion of the proof of Sendov's conjecture" (12 August 2026) and
formalised it again in Lean (teorth/sendov, 19 August 2026) (not read; unverified). Two later
preprints give further proofs: Senjian An, "A Scalar Optimization Proof of Sendov's Conjecture with
Reduced Computer Assistance", arXiv:2609.04246 (22 August 2026), and Jorge A. Borrego-Morell, "An
Elementary Proof of Sendov's Conjecture via the Polar–Origin Inequalities", arXiv:2611.37234 (27
November 2026) (not read; unverified). These works were not read for this proof, which makes no
claim of independence or priority.

Earlier partial results cited in the frozen statement:
T. Tao, "Sendov's conjecture for sufficiently-high-degree polynomials", Acta Math. 229(2)
(2022), 347–392, https://doi.org/10.4310/acta.2022.v229.n2.a3, Introduction and Theorem 1.2;
J. E. Brown and G. Xiang, "Proof of the Sendov conjecture for polynomials of degree at most eight",
J. Math. Anal. Appl. 232(2) (1999), 272–292, https://doi.org/10.1006/jmaa.1999.6267 (reference [3]
of Tao's paper).
-/

@[expose] public section

namespace MathlibExt.Analysis.SendovRadiusConstantWanted

/-- **Admissible radius in Sendov's problem.** A real number $R$ is an admissible radius if
$R > 0$ and, for every integer $n \ge 2$ and every complex polynomial $f$ of degree $n$ whose
zeros all lie in the closed unit disk $|z| \le 1$, every zero $\lambda$ of $f$ has a critical
point within distance $R$, that is, a zero $c$ of the derivative $f'$ with
$|c - \lambda| \le R$. -/
def IsAdmissibleRadius (R : ℝ) : Prop :=
  0 < R ∧
    ∀ n : ℕ, 2 ≤ n →
      ∀ f : Polynomial ℂ, f.natDegree = n →
        (∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ 1) →
          ∀ lambda0 : ℂ, f.eval lambda0 = 0 →
            ∃ c : ℂ, f.derivative.eval c = 0 ∧ ‖c - lambda0‖ ≤ R

/-- **Enlarging an admissible radius.** If $R$ is an admissible radius and $R \le S$, then $S$ is
an admissible radius. -/
theorem IsAdmissibleRadius.mono {R S : ℝ} (hR : IsAdmissibleRadius R) (hRS : R ≤ S) :
    IsAdmissibleRadius S := by
  refine ⟨lt_of_lt_of_le hR.1 hRS, ?_⟩
  intro n hn f hdeg hroots lambda0 hlambda0
  obtain ⟨c, hc, hdist⟩ := hR.2 n hn f hdeg hroots lambda0 hlambda0
  exact ⟨c, hc, hdist.trans hRS⟩

/-- **The Sendov radius.** The Sendov radius is the infimum, as a real number, of the set of
admissible radii in Sendov's problem.

By the convention for infima of real numbers, it would be $0$ if no radius were admissible. -/
noncomputable def sendovRadius : ℝ :=
  sInf {R : ℝ | IsAdmissibleRadius R}

/-- **The admissible radii are bounded below.** The set of admissible radii is bounded below.

Zero is a lower bound, since every admissible radius is positive. -/
theorem bddBelow_admissibleRadii : BddBelow {R : ℝ | IsAdmissibleRadius R} :=
  ⟨0, fun _ hR ↦ le_of_lt hR.1⟩

/-- **Admissible radii bound the Sendov radius.** If $R$ is an admissible radius, then the Sendov
radius is at most $R$. -/
theorem sendovRadius_le_of_isAdmissibleRadius {R : ℝ} (hR : IsAdmissibleRadius R) :
    sendovRadius ≤ R := by
  rw [sendovRadius]
  exact csInf_le bddBelow_admissibleRadii hR

/-- **Sendov's conjecture.** Sendov's conjecture is the proposition that the Sendov radius is at
most $1$. -/
def sendovConjecture : Prop :=
  sendovRadius ≤ 1

/-- **Lower bound one for the Sendov radius.** This is the proposition that the Sendov radius is at
least $1$.

The polynomials $z^n - 1$ with $n \ge 2$ give this lower bound. -/
def lowerBoundOne : Prop :=
  1 ≤ sendovRadius

/-- **Upper bound two for the Sendov radius.** This is the proposition that the Sendov radius is at
most $2$.

The geometric bound from the Gauss–Lucas theorem gives this upper bound. -/
def upperBoundTwo : Prop :=
  sendovRadius ≤ 2

/-- The inequality of arithmetic and geometric means: nonnegative reals whose sum is at most `#s *
B` have product at most `B ^ #s`. -/
private theorem prod_le_mean_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (B : ℝ) (hs : 0 < s.card) (hB : ∑ i ∈ s, f i ≤ s.card * B) :
    ∏ i ∈ s, f i ≤ B ^ s.card := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs
  have h := Real.geom_mean_le_arith_mean s (fun _ ↦ 1) f (fun _ _ ↦ zero_le_one)
    (by simpa using hs) hf
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hP : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf
  have h1 : (∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹) ≤ B :=
    h.trans (by rw [div_le_iff₀ hc]; linarith)
  calc ∏ i ∈ s, f i = ((∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹)) ^ s.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP, inv_mul_cancel₀ hc.ne', Real.rpow_one]
    _ ≤ B ^ s.card := pow_le_pow_left₀ (Real.rpow_nonneg hP _) h1 _

/-- Reals whose squares sum to at most `#s * B ^ 2`, with `0 ≤ B`, sum to at most `#s * B`. -/
private theorem sum_le_of_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∑ i ∈ s, f i ^ 2 ≤ s.card * B ^ 2) : ∑ i ∈ s, f i ≤ s.card * B := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-- For `1 ≤ x ≤ y`, `n (y - x) ≤ y ^ n - x ^ n`. -/
private theorem le_pow_sub_pow (n : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    n * (y - x) ≤ y ^ n - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ x ^ n := one_le_pow₀ hx
    have h2 : x ^ n ≤ y ^ n := pow_le_pow_left₀ (by linarith) hxy n
    rw [pow_succ, pow_succ]; push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hx.trans hxy))]

/-- For `0 ≤ x ≤ y ≤ 1`, `y ^ n - x ^ n ≤ n (y - x)`. -/
private theorem pow_sub_pow_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y ^ n - x ^ n ≤ n * (y - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : y ^ n ≤ 1 := pow_le_one₀ (hx.trans hxy) hy
    have h2 : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy n
    rw [pow_succ, pow_succ]; push_cast
    have h3 : 0 ≤ x ^ n := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 (h2.trans h1)),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy)]

/-- An upper bound for the integral over `[0, 1/2]` of `s (1 - 2 s (1 - h)) ^ k`, for `0 ≤ h < 1`.
-/
private theorem integral_first_le (k : ℕ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) :
    ∫ s in (0 : ℝ)..(1 / 2), s * (1 - 2 * s * (1 - h)) ^ k ≤
      1 / (4 * (1 - h) ^ 2 * ((k + 1) * (k + 2))) := by
  have hc : 0 < 1 - h := by linarith
  have key : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt
      (fun s : ℝ ↦ -((1 - 2 * s * (1 - h)) ^ (k + 1) * (1 + (k + 1) * (2 * s * (1 - h)))) /
        (4 * (1 - h) ^ 2 * ((k + 1) * (k + 2)))) (x * (1 - 2 * x * (1 - h)) ^ k) x := by
    intro x _
    have d1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * (1 - h)) (-(2 * (1 - h))) x := by
      have := (((hasDerivAt_id x).const_mul 2).mul_const (1 - h)).const_sub 1
      simpa using this
    have d2 : HasDerivAt (fun s : ℝ ↦ 1 + ((k : ℝ) + 1) * (2 * s * (1 - h)))
        (((k : ℝ) + 1) * (2 * (1 - h))) x := by
      have := ((((hasDerivAt_id x).const_mul 2).mul_const (1 - h)).const_mul
          ((k : ℝ) + 1)).const_add 1
      simpa using this
    have d3 := (((d1.pow (k + 1)).mul d2).neg).div_const (4 * (1 - h) ^ 2 * (((k : ℝ) + 1) *
        (k + 2)))
    convert d3 using 1
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hc' := hc.ne'
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : (1 : ℝ) - 2 * (1 / 2) * (1 - h) = h := by ring
  rw [e1, ← sub_nonneg]
  have : (1 / (4 * (1 - h) ^ 2 * (((k : ℝ) + 1) * (k + 2))) -
      (-(h ^ (k + 1) * (1 + (k + 1) * (2 * (1 / 2) * (1 - h)))) /
        (4 * (1 - h) ^ 2 * ((k + 1) * (k + 2))) -
      -((1 - 2 * 0 * (1 - h)) ^ (k + 1) * (1 + (k + 1) * (2 * 0 * (1 - h)))) /
        (4 * (1 - h) ^ 2 * ((k + 1) * (k + 2))))) =
      (h ^ (k + 1) * (1 + (k + 1) * (1 - h))) / (4 * (1 - h) ^ 2 * ((k + 1) * (k + 2))) := by
    simp only [mul_zero, zero_mul, sub_zero, one_pow, add_zero, mul_one]
    ring
  rw [this]
  positivity

/-- The integral over `[1/2, 1]` of `s` times the chord from `h ^ k` to `q ^ k`. -/
private theorem integral_second_half (k : ℕ) (h q : ℝ) :
    ∫ s in (1 / 2 : ℝ)..1, s * ((2 - 2 * s) * h ^ k + (2 * s - 1) * q ^ k) =
      h ^ k / 6 + 5 * q ^ k / 24 := by
  generalize h ^ k = u
  generalize q ^ k = v
  have key : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ s ^ 2 * (u - v / 2) + s ^ 3 * (2 * (v - u) / 3))
      (x * ((2 - 2 * x) * u + (2 * x - 1) * v)) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).mul_const (u - v / 2)).add
      ((hasDerivAt_pow 3 x).mul_const (2 * (v - u) / 3))
    convert this using 1
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- An upper bound for the integral over `[1/2, 1]` of the `k`-th power of the chord from `h` to
`q`, for `0 ≤ h < q`. -/
private theorem integral_second_le (k : ℕ) {h q : ℝ} (h0 : 0 ≤ h) (hq : h < q) :
    ∫ s in (1 / 2 : ℝ)..1, ((2 - 2 * s) * h + (2 * s - 1) * q) ^ k ≤
      q ^ (k + 1) / (2 * (k + 1) * (q - h)) := by
  have hc : 0 < q - h := by linarith
  have key : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ ((2 - 2 * s) * h + (2 * s - 1) * q) ^ (k + 1) / (2 * (k + 1) * (q - h)))
      (((2 - 2 * x) * h + (2 * x - 1) * q) ^ k) x := by
    intro x _
    have d1 : HasDerivAt (fun s : ℝ ↦ (2 - 2 * s) * h + (2 * s - 1) * q) (2 * (q - h)) x := by
      have := ((((hasDerivAt_id' x).const_mul 2).const_sub 2).mul_const h).fun_add
        ((((hasDerivAt_id' x).const_mul 2).sub_const 1).mul_const q)
      convert this using 1
      ring
    have d3 := (d1.pow (k + 1)).div_const (2 * ((k : ℝ) + 1) * (q - h))
    convert d3 using 1
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hc' := hc.ne'
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : (2 - 2 * (1 : ℝ)) * h + (2 * 1 - 1) * q = q := by ring
  have e2 : (2 - 2 * (1 / 2 : ℝ)) * h + (2 * (1 / 2) - 1) * q = h := by ring
  rw [e1, e2]
  have : 0 ≤ h ^ (k + 1) / (2 * ((k : ℝ) + 1) * (q - h)) := by positivity
  linarith

/-- The integral over `[0, 1]` of the `m`-th power of the chord from `a` to `r`, for `a < r`. -/
private theorem integral_chord_pow (m : ℕ) {a r : ℝ} (h : a < r) :
    ∫ s in (0 : ℝ)..1, ((1 - s) * a + s * r) ^ m =
      (r ^ (m + 1) - a ^ (m + 1)) / ((m + 1) * (r - a)) := by
  have hc : 0 < r - a := by linarith
  have key : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ ((1 - s) * a + s * r) ^ (m + 1) / ((m + 1) * (r - a)))
      (((1 - x) * a + x * r) ^ m) x := by
    intro x _
    have d1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * r) (r - a) x := by
      have := (((hasDerivAt_id' x).const_sub 1).mul_const a).fun_add
        ((hasDerivAt_id' x).mul_const r)
      convert this using 1
      ring
    have d3 := (d1.pow (m + 1)).div_const (((m : ℝ) + 1) * (r - a))
    convert d3 using 1
    have hk1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hc' := hc.ne'
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

section
open Finset

/-- The algebraic identity behind the variance term: with `m c = ∑ γ i`, the weighted sum of the
products with one factor removed is `m c` times the full product, up to a term which is quadratic in
the differences `γ i - γ j`. -/
private theorem variance_identity {m : ℕ} (γ : Fin m → ℂ) (t c : ℂ) (hc : m * c = ∑ i, γ i) :
    2 * m * ((1 - t * c) * ∑ i, (∏ l ∈ univ.erase i, (1 - t * γ l)) * γ i) =
      2 * m * (m * c * ∏ l, (1 - t * γ l)) +
        t * ∑ i, ∑ j, (γ i - γ j) ^ 2 * ∏ l ∈ (univ.erase i).erase j, (1 - t * γ l) := by
  set T := ∏ l, (1 - t * γ l) with hT
  set P : Fin m → ℂ := fun i ↦ ∏ l ∈ univ.erase i, (1 - t * γ l) with hP
  have hPi : ∀ i, (1 - t * γ i) * P i = T := fun i ↦
    mul_prod_erase univ (fun l ↦ 1 - t * γ l) (mem_univ i)
  have hPij : ∀ i j, i ≠ j →
      (1 - t * γ j) * ∏ l ∈ (univ.erase i).erase j, (1 - t * γ l) = P i := fun i j hij ↦
    mul_prod_erase (univ.erase i) (fun l ↦ 1 - t * γ l) (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  have e1 : ∑ i, ∑ j, (γ i - γ j) ^ 2 * ∏ l ∈ (univ.erase i).erase j, (1 - t * γ l) =
      ∑ i, ∑ j, (γ i - γ j) * (γ i * P i - γ j * P j) := by
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have h1 := hPij i j hij
      have h2 := hPij j i (Ne.symm hij)
      rw [erase_right_comm] at h2
      rw [← h1, ← h2]
      ring
  have e2 : ∑ i, ∑ j, (γ i - γ j) * (γ i * P i - γ j * P j) =
      2 * ∑ i, ∑ j, γ i * (γ i - γ j) * P i := by
    have h3 : ∑ i, ∑ j, (γ i - γ j) * (γ i * P i - γ j * P j) =
        ∑ i, ∑ j, γ i * (γ i - γ j) * P i + ∑ i, ∑ j, γ j * (γ j - γ i) * P j := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    rw [h3, sum_comm (f := fun i j ↦ γ j * (γ j - γ i) * P j)]
    ring
  have e3 : ∀ i, ∑ j, γ i * (γ i - γ j) * P i = m * (γ i * (γ i - c) * P i) := by
    intro i
    rw [← sum_mul, ← mul_sum, sum_sub_distrib, ← hc]
    simp
    ring
  have e4 : (1 - t * c) * ∑ i, P i * γ i = m * c * T + t * ∑ i, γ i * (γ i - c) * P i := by
    rw [hc, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← hPi i]
    ring
  rw [e1, e2, e4]
  simp only [e3]
  rw [← mul_sum]
  ring

/-- The derivative in `s` of `(1 - s a c) ∏ (1 - s a γ i)`, for `0 < m` and `m c = ∑ γ i`. -/
private theorem hasDerivAt_weighted_prod {m : ℕ} (hm : 0 < m) (γ : Fin m → ℂ) (a c : ℂ)
    (hc : m * c = ∑ i, γ i) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s * a * c) * ∏ i, (1 - s * a * γ i))
      (-(a * (m + 1) * c) * ∏ i, (1 - s * a * γ i) - a ^ 2 / (2 * m) *
        (s * ∑ i, ∑ j, (γ i - γ j) ^ 2 * ∏ l ∈ (univ.erase i).erase j, (1 - s * a * γ l))) s := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have d0 : ∀ z : ℂ, HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - s * a * z) (-(a * z)) s := by
    intro z
    have := (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const a).mul_const z).const_sub 1
    simpa using this
  have d1 := (d0 c).mul (HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin m)))
    (fun i _ ↦ d0 (γ i)))
  refine d1.congr_deriv ?_
  have key := variance_identity γ (s * a) c hc
  simp only [smul_eq_mul]
  have e : ∑ i, (∏ j ∈ univ.erase i, (1 - s * a * γ j)) * -(a * γ i) =
      -a * ∑ i, (∏ j ∈ univ.erase i, (1 - s * a * γ j)) * γ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  rw [e]
  set A := ∑ i, (∏ j ∈ univ.erase i, (1 - s * a * γ j)) * γ i
  set B := ∑ i, ∑ j, (γ i - γ j) ^ 2 * ∏ l ∈ (univ.erase i).erase j, (1 - s * a * γ l)
  set T := ∏ i, (1 - s * a * γ i)
  field_simp
  linear_combination (-a) * key

end

section
open Polynomial

/-- A multiset with `m` elements is the family of values of a function on `Fin m`. -/
private theorem exists_fin_family (s : Multiset ℂ) {m : ℕ} (hs : s.card = m) :
    ∃ z : Fin m → ℂ, s = (Finset.univ : Finset (Fin m)).val.map z := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, s = l := ⟨s.toList, by simp⟩
  have hs' : l.length = m := by simpa using hs
  subst hs'
  exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

/-- The value at `w` of `l ∏ (X - z i)`. -/
private theorem eval_prod_family {m : ℕ} (z : Fin m → ℂ) (l w : ℂ) :
    (C l * ((((Finset.univ : Finset (Fin m)).val.map z).map fun x ↦ X - C x).prod)).eval w =
      l * ∏ i, (w - z i) := by
  rw [Multiset.map_map, eval_mul, eval_C]
  congr 1
  change (∏ i, (X - C (z i))).eval w = _
  rw [eval_prod]
  simp

/-- Factorizations of a polynomial `f` of degree `m + 1` with zero `lam`, and of its derivative. -/
private theorem exists_factorizations (f : ℂ[X]) (m : ℕ) (hf : f.natDegree = m + 1) (lam : ℂ)
    (hlam : f.eval lam = 0) :
    ∃ (L : ℂ) (z ζ : Fin m → ℂ), L ≠ 0 ∧ (∀ i, f.eval (z i) = 0) ∧
      (∀ i, f.derivative.eval (ζ i) = 0) ∧
      (∀ w, f.eval w = L * ((w - lam) * ∏ i, (w - z i))) ∧
      (∀ w, f.derivative.eval w = L * (m + 1) * ∏ i, (w - ζ i)) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hmem : lam ∈ f.roots := (mem_roots hf0).2 hlam
  have hcard : f.roots.card = m + 1 := by
    rw [← hf]; exact (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hd : f.derivative.natDegree = m := by
    rw [natDegree_derivative, hf]; rfl
  have hdl : f.derivative.leadingCoeff = f.leadingCoeff * (m + 1) := by
    rw [leadingCoeff, hd, coeff_derivative, leadingCoeff, hf]
  have hL : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  have hd0 : f.derivative ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hdl
    have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact mul_ne_zero hL this hdl.symm
  obtain ⟨z, hz⟩ := exists_fin_family (f.roots.erase lam) (m := m) (by
    rw [Multiset.card_erase_of_mem hmem, hcard]; rfl)
  obtain ⟨ζ, hζ⟩ := exists_fin_family f.derivative.roots (m := m) (by
    rw [← (IsAlgClosed.splits f.derivative).natDegree_eq_card_roots, hd])
  refine ⟨f.leadingCoeff, z, ζ, hL, fun i ↦ ?_, fun i ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · have : z i ∈ f.roots.erase lam := by
      rw [hz]; exact Multiset.mem_map_of_mem z (Finset.mem_univ i)
    exact (mem_roots hf0).1 (Multiset.mem_of_mem_erase this)
  · have : ζ i ∈ f.derivative.roots := by
      rw [hζ]; exact Multiset.mem_map_of_mem ζ (Finset.mem_univ i)
    exact (mem_roots hd0).1 this
  · conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, ← Multiset.cons_erase hmem, hz]
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, eval_mul, eval_prod_family]
    simp
    ring
  · conv_lhs => rw [(IsAlgClosed.splits f.derivative).eq_prod_roots, hζ]
    rw [eval_prod_family, hdl]

/-- If `lam` is a zero of `f`, then `f w` is `w - lam` times the mean of `f'` on the segment from
`lam` to `w`. -/
private theorem eval_eq_integral (f : ℂ[X]) (lam w : ℂ) (hlam : f.eval lam = 0) :
    f.eval w = (w - lam) * ∫ t in (0 : ℝ)..1, f.derivative.eval (lam + t * (w - lam)) := by
  have := intervalIntegral.integral_unitInterval_deriv_eq_sub (𝕜 := ℂ) (E := ℂ)
    (f := fun x ↦ f.eval x) (f' := fun x ↦ f.derivative.eval x) (z₀ := lam) (z₁ := w - lam)
    (by fun_prop) (fun t _ ↦ f.hasDerivAt _)
  simp only [smul_eq_mul, Complex.real_smul, hlam, sub_zero, add_sub_cancel] at this
  exact this.symm

end

section
open Finset

/-- For `‖z‖ ≤ 1`, a bound for `‖1 - s a z‖ ^ 2` which is affine in the real part of `z`. -/
private theorem norm_one_sub_sq_le (s a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖1 - (s : ℂ) * a * z‖ ^ 2 ≤ 1 - 2 * s * a * z.re + s ^ 2 * a ^ 2 := by
  have h1 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.sub_im, Complex.one_im]
  nlinarith [mul_nonneg (sq_nonneg (s * a)) (sub_nonneg.2 h1)]

/-- For `‖z‖ ≤ 1`, a bound for `‖a + b z‖ ^ 2` which is affine in the real part of `z`. -/
private theorem norm_add_mul_sq_le (a b : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(a : ℂ) + b * z‖ ^ 2 ≤ a ^ 2 + 2 * a * b * z.re + b ^ 2 := by
  have h1 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 ⊢
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.add_im]
  nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h1)]

/-- The polar inequality in scalar form. Let `0 < m`, `0 < a < 1`, `‖γ i‖ ≤ 1` and let `x` be the
mean of the real parts of the `γ i`. If the mean over `s ∈ [0, 1]` of `∏ (a + s (1 - a ^ 2) γ i)`
has norm at least one, then `r`, the mean of the `‖a + (1 - a ^ 2) γ i‖`, satisfies the three
inequalities below. -/
private theorem polar_scalar {m : ℕ} (hm : 0 < m) (γ : Fin m → ℂ) (hγ : ∀ i, ‖γ i‖ ≤ 1) {a x : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hx : m * x = ∑ i, (γ i).re)
    (hP : 1 ≤ ‖∫ s in (0 : ℝ)..1, ∏ i, ((a : ℂ) + s * (1 - a ^ 2 : ℝ) * γ i)‖) :
    ∃ r : ℝ, a < r ∧ r ^ 2 ≤ a ^ 2 + 2 * a * (1 - a ^ 2) * x + (1 - a ^ 2) ^ 2 ∧
      (m + 1) * (r - a) ≤ r ^ (m + 1) - a ^ (m + 1) := by
  set b := 1 - a ^ 2 with hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S := ∑ i, ‖(a : ℂ) + b * γ i‖ with hS
  set r := S / m with hr
  have hmr : m * r = S := by rw [hr]; field_simp
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hsq : r ^ 2 ≤ a ^ 2 + 2 * a * b * x + b ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m)))
      (f := fun i ↦ ‖(a : ℂ) + b * γ i‖)
    have h2 : ∑ i, ‖(a : ℂ) + b * γ i‖ ^ 2 ≤ m * (a ^ 2 + 2 * a * b * x + b ^ 2) := by
      calc _ ≤ ∑ i, (a ^ 2 + 2 * a * b * (γ i).re + b ^ 2) :=
            sum_le_sum fun i _ ↦ norm_add_mul_sq_le a b _ (hγ i)
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← hx]
            simp
            ring
    rw [← hS, ← hmr] at h1
    simp only [card_univ, Fintype.card_fin] at h1
    have h3 : (m : ℝ) ^ 2 * r ^ 2 ≤ m ^ 2 * (a ^ 2 + 2 * a * b * x + b ^ 2) := by
      calc (m : ℝ) ^ 2 * r ^ 2 = (m * r) ^ 2 := by ring
        _ ≤ _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm'.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hbound : 1 ≤ ∫ s in (0 : ℝ)..1, ((1 - s) * a + s * r) ^ m := by
    refine hP.trans (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _))
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [norm_prod]
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have := prod_le_mean_pow (univ : Finset (Fin m)) (fun i ↦ ‖(a : ℂ) + s * b * γ i‖)
      (fun _ _ ↦ norm_nonneg _) ((1 - s) * a + s * r) (by simpa using hm) ?_
    · simpa using this
    · calc _ ≤ ∑ i, ((1 - s) * a + s * ‖(a : ℂ) + b * γ i‖) := by
            refine sum_le_sum fun i _ ↦ ?_
            have e : (a : ℂ) + s * b * γ i = ((1 - s) * a : ℝ) + (s : ℝ) * (a + b * γ i) := by
              push_cast; ring
            rw [e]
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0,
              Real.norm_of_nonneg (mul_nonneg hs1 ha0.le)]
        _ = _ := by
            rw [sum_add_distrib, ← mul_sum (f := fun i ↦ ‖(a : ℂ) + b * γ i‖), ← hS, ← hmr]
            simp
            ring
  have har : a < r := by
    by_contra hcon
    push Not at hcon
    have h1 : ∫ s in (0 : ℝ)..1, ((1 - s) * a + s * r) ^ m ≤ ∫ _s in (0 : ℝ)..1, a ^ m := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp) fun s hs ↦ ?_
      have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      refine pow_le_pow_left₀ (add_nonneg (mul_nonneg hs1 ha0.le) (mul_nonneg hs.1 hr0)) ?_ m
      nlinarith [mul_le_mul_of_nonneg_left hcon hs.1]
    have h2 : a ^ m < 1 := pow_lt_one₀ ha0.le ha1 hm.ne'
    simp at h1
    linarith
  refine ⟨r, har, hsq, ?_⟩
  rw [integral_chord_pow m har, le_div_iff₀ (mul_pos (by positivity) (sub_pos.2 har))] at hbound
  linarith

/-- The sum of the `‖1 - s a γ l‖` over the indices other than `i ≠ j` is at most `(m - 2) h` for
`s ≥ 0` and a nonnegative `h` satisfying `H`. -/
private theorem pair_sum_le {m : ℕ} (hm : 3 ≤ m) (γ : Fin m → ℂ) (hγ : ∀ i, ‖γ i‖ ≤ 1) {a x : ℝ}
    (ha0 : 0 < a) (hx : m * x = ∑ i, (γ i).re) (i j : Fin m) (hij : i ≠ j) (s h : ℝ)
    (hs : 0 ≤ s) (hh : 0 ≤ h)
    (H : (m - 2) * (1 + s ^ 2 * a ^ 2) - 2 * s * a * (m * x - 2) ≤ (m - 2) * h ^ 2) :
    ∑ l ∈ (univ.erase i).erase j, ‖1 - (s : ℂ) * a * γ l‖ ≤ (m - 2) * h := by
  have hji : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have hcard : ((univ.erase i).erase j).card = m - 2 := by
    rw [card_erase_of_mem hji, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; rfl
  have hc : (((univ.erase i).erase j).card : ℝ) = m - 2 := by
    rw [hcard, Nat.cast_sub (by omega)]; norm_num
  have h1 : ∑ l ∈ (univ.erase i).erase j, (γ l).re = m * x - (γ i).re - (γ j).re := by
    have e1 := add_sum_erase univ (fun l ↦ (γ l).re) (mem_univ i)
    have e2 := add_sum_erase (univ.erase i) (fun l ↦ (γ l).re) hji
    rw [hx]; linarith
  have h2 : ∑ l ∈ (univ.erase i).erase j, ‖1 - (s : ℂ) * a * γ l‖ ^ 2 ≤ (m - 2) * h ^ 2 := by
    suffices h0 : ∑ l ∈ (univ.erase i).erase j, (1 - 2 * s * a * (γ l).re + s ^ 2 * a ^ 2) =
        (m - 2) * (1 + s ^ 2 * a ^ 2) - 2 * s * a * (m * x - (γ i).re - (γ j).re) by
      refine (sum_le_sum fun l _ ↦ norm_one_sub_sq_le s a _ (hγ l)).trans (h0.le.trans (le_trans ?_
          H))
      have r1 := (Complex.re_le_norm (γ i)).trans (hγ i)
      have r2 := (Complex.re_le_norm (γ j)).trans (hγ j)
      nlinarith [mul_nonneg (mul_nonneg hs ha0.le) (sub_nonneg.2 (add_le_add r1 r2))]
    · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
      simp only [sum_const, nsmul_eq_mul, hc]
      ring
  have h3 := sum_le_of_sum_sq_le _ (fun l ↦ ‖1 - (s : ℂ) * a * γ l‖) h hh (by rw [hc]; exact h2)
  rwa [hc] at h3

/-- An upper bound for the norm of the product of the `1 - s a γ l` over the indices other than `i
≠ j`, at a convex combination `s` of two points `σ` and `τ`. -/
private theorem pair_prod_le {m : ℕ} (hm : 3 ≤ m) (γ : Fin m → ℂ) {a : ℝ}
    (i j : Fin m) (hij : i ≠ j) (s σ τ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hs : s = u * σ + v * τ) (h q : ℝ)
    (hσ : ∑ l ∈ (univ.erase i).erase j, ‖1 - (σ : ℂ) * a * γ l‖ ≤ (m - 2) * h)
    (hτ : ∑ l ∈ (univ.erase i).erase j, ‖1 - (τ : ℂ) * a * γ l‖ ≤ (m - 2) * q) :
    ‖∏ l ∈ (univ.erase i).erase j, (1 - (s : ℂ) * a * γ l)‖ ≤ (u * h + v * q) ^ (m - 2) := by
  have hji : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have hcard : ((univ.erase i).erase j).card = m - 2 := by
    rw [card_erase_of_mem hji, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; rfl
  have hc : (((univ.erase i).erase j).card : ℝ) = m - 2 := by
    rw [hcard, Nat.cast_sub (by omega)]; norm_num
  rw [norm_prod, ← hcard]
  refine prod_le_mean_pow _ _ (fun _ _ ↦ norm_nonneg _) _ (by rw [hcard]; omega) ?_
  rw [hc]
  calc _ ≤ ∑ l ∈ (univ.erase i).erase j,
        (u * ‖1 - (σ : ℂ) * a * γ l‖ + v * ‖1 - (τ : ℂ) * a * γ l‖) := by
        refine sum_le_sum fun l _ ↦ ?_
        have e : 1 - (s : ℂ) * a * γ l =
            (u : ℂ) * (1 - (σ : ℂ) * a * γ l) + (v : ℂ) * (1 - (τ : ℂ) * a * γ l) := by
          have : (u : ℂ) + v = 1 := by exact_mod_cast huv
          rw [hs]; push_cast
          linear_combination -this
        rw [e]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu,
          Real.norm_of_nonneg hv]
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left hσ hu, mul_le_mul_of_nonneg_left hτ hv]

/-- An upper bound for the sum of the `‖γ i - γ j‖ ^ 2`, for `‖γ i‖ ≤ 1` and `m c = ∑ γ i`. -/
private theorem sum_norm_sub_sq_le {m : ℕ} (γ : Fin m → ℂ) (hγ : ∀ i, ‖γ i‖ ≤ 1) (c : ℂ)
    (hc : m * c = ∑ i, γ i) :
    ∑ i, ∑ j, ‖γ i - γ j‖ ^ 2 ≤ 2 * m ^ 2 * (1 - ‖c‖ ^ 2) := by
  have hr : m * c.re = ∑ i, (γ i).re := by
    have := congrArg Complex.re hc
    simpa using this
  have hi : m * c.im = ∑ i, (γ i).im := by
    have := congrArg Complex.im hc
    simpa using this
  have e : ∀ i j, ‖γ i - γ j‖ ^ 2 = ‖γ i‖ ^ 2 + ‖γ j‖ ^ 2 -
      2 * ((γ i).re * (γ j).re + (γ i).im * (γ j).im) := by
    intro i j
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have e2 : ∑ i, ∑ j, ‖γ i - γ j‖ ^ 2 = 2 * m * ∑ i, ‖γ i‖ ^ 2 - 2 * (m ^ 2 * ‖c‖ ^ 2) := by
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← hr, ← hi]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    ring
  have h1 : ∑ i, ‖γ i‖ ^ 2 ≤ m := by
    calc _ ≤ ∑ _i : Fin m, (1 : ℝ) := sum_le_sum fun i _ ↦ pow_le_one₀ (norm_nonneg _) (hγ i)
      _ = m := by simp
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)]

end

/-- The conclusion of the scalar analysis: `h` and `q` bound the means of the norms at `s = 1/2` and
`s = 1`, `p` bounds the boundary term, and the constant of the variance term is at most `1/2`. -/
private def ScalarBound (m : ℕ) (a x : ℝ) : Prop :=
  ∃ h q p : ℝ, 0 ≤ h ∧ h < 1 ∧ 0 ≤ q ∧ 0 ≤ p ∧
    (m - 2) * (1 + a ^ 2 / 4) - a * (m * x - 2) ≤ (m - 2) * h ^ 2 ∧
    (m - 2) * (1 + a ^ 2) - 2 * a * (m * x - 2) ≤ (m - 2) * q ^ 2 ∧
    1 + a ^ 2 - 2 * a * x ≤ p ^ 2 ∧ p ^ (m + 1) < x * (1 - a) ∧
    (a ^ 2 * m * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m)) +
        (h ^ (m - 2) / 6 + 5 * q ^ (m - 2) / 24)) ≤ 1 / 2 ∨
      h < q ∧ a ^ 2 * m * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m)) +
        q ^ (m - 1) / (2 * (m - 1) * (q - h))) ≤ 1 / 2)

/-- The scalar consequences of the polar inequality, for `5 ≤ m`. -/
private structure PolarData (m : ℕ) (a x r : ℝ) : Prop where
  hm : 5 ≤ m
  a0 : 0 < a
  a1 : a < 1
  x1 : x ≤ 1
  r1 : 1 ≤ r
  sq : r ^ 2 ≤ 1 + (1 - a ^ 2) * (2 * a * x - a ^ 2)
  pol : (m + 1) * (r - a) ≤ r ^ (m + 1) - a ^ (m + 1)

/-- `ScalarBound` from a lower bound `d` for `2 a x - a ^ 2`, for `a` in `[a0, a1]`. -/
private theorem scalarBound_of_bounds {m : ℕ} {a x r : ℝ} (H : PolarData m a x r) (a0 a1 d g h q :
    ℝ)
    (ha0 : 0 ≤ a0) (h0 : a0 ≤ a) (h1 : a ≤ a1) (h1' : a1 ≤ 1) (hd : d ≤ 2 * a * x - a ^ 2)
    (hg : (m - 2) * g ≤ m * d - 2 * (1 - (1 - a1) ^ 2)) (hh0 : 0 ≤ h) (hh1 : h < 1) (hq : 0 ≤ q)
    (hh : 1 - g / 2 - a0 ^ 2 / 4 ≤ h ^ 2) (hqq : 1 - g ≤ q ^ 2)
    (J : a1 ^ 2 * (1 / (4 * (1 - h) ^ 2 * (m - 1)) +
        m * (h ^ (m - 2) / 6 + 5 * q ^ (m - 2) / 24)) ≤ 1 / 2)
    (P : g ≤ d → ∃ p : ℝ, 0 ≤ p ∧ 1 + a ^ 2 - 2 * a * x ≤ p ^ 2 ∧ p ^ (m + 1) < x * (1 - a)) :
    ScalarBound m a x := by
  obtain ⟨hm, ha, ha', hx, -, -, -⟩ := H
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hDa : 2 * a * x - a ^ 2 ≤ 2 * a - a ^ 2 := by nlinarith
  have hDa' : 2 * a - a ^ 2 ≤ 1 - (1 - a1) ^ 2 := by nlinarith
  have hsq0 : a0 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha0 h0 2
  have hsq1 : a ^ 2 ≤ a1 ^ 2 := pow_le_pow_left₀ ha.le h1 2
  have hgd : g ≤ d := by
    have : (m - 2 : ℝ) * g ≤ (m - 2) * d := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hkey : (m - 2 : ℝ) * g ≤ 2 * a * (m * x) - 4 * a - (m - 2) * a ^ 2 := by
    have : (m : ℝ) * d ≤ m * (2 * a * x - a ^ 2) := mul_le_mul_of_nonneg_left hd (by linarith)
    nlinarith
  obtain ⟨p, hp0, hp1, hp2⟩ := P hgd
  refine ⟨h, q, p, hh0, hh1, hq, hp0, ?_, ?_, hp1, hp2, Or.inl (le_trans ?_ J)⟩
  · have := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ m - 2 by linarith)
    have := mul_le_mul_of_nonneg_left hsq0 (show (0 : ℝ) ≤ m - 2 by linarith)
    linarith
  · have := mul_le_mul_of_nonneg_left hqq (show (0 : ℝ) ≤ m - 2 by linarith)
    linarith
  · have hne : (1 - h) ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hpos : 0 ≤ 1 / (4 * (1 - h) ^ 2 * (m - 1 : ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
    calc _ = a ^ 2 * (1 / (4 * (1 - h) ^ 2 * (m - 1)) +
          m * (h ^ (m - 2) / 6 + 5 * q ^ (m - 2) / 24)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq1 (by positivity)

/-- The lower bound `d ≤ 2 a x - a ^ 2` for `a` in a cell `[a0, a1]`. -/
private theorem le_of_cell {m : ℕ} {a x r : ℝ} (H : PolarData m a x r) (a0 a1 r0 d : ℝ)
    (ha0 : 0 ≤ a0) (h0 : a0 ≤ a) (h1 : a ≤ a1) (h1' : a1 ≤ 1) (hr0 : 1 ≤ r0) (hd0 : 0 ≤ d)
    (c1 : r0 ^ (m + 1) - (m + 1) * r0 < a1 ^ (m + 1) - (m + 1) * a1)
    (c2 : d * (1 - a0 ^ 2) ≤ r0 ^ 2 - 1) : d ≤ 2 * a * x - a ^ 2 := by
  obtain ⟨hm, ha, ha', hx, hr1, hsq, hpol⟩ := H
  by_contra hcon
  push Not at hcon
  have hsq0 : a0 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha0 h0 2
  have hb : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hr : r ≤ r0 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hcon.le hb, mul_le_mul_of_nonneg_left hsq0 hd0]
  have e1 := le_pow_sub_pow (m + 1) hr1 hr
  have e2 := pow_sub_pow_le (m + 1) ha.le h1 h1'
  push_cast at e1 e2
  linarith

/-- An upper bound for `(1 + t) ^ (n + 2)` with a second order remainder, for `0 ≤ t`. -/
private theorem one_add_pow_le (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ (n + 2) ≤ 1 + (n + 2) * t + (n + 1) * (n + 2) / 2 * (t ^ 2 * (1 + t) ^ n) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    have h1 : 1 ≤ (1 + t) ^ (n + 1) := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + t by linarith)
    have h3 : (n + 2 : ℝ) * t ^ 2 ≤ (n + 2) * (t ^ 2 * (1 + t) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg t) h1) (by positivity)
    push_cast
    calc (1 + t) ^ (n + 1 + 2) = (1 + t) * (1 + t) ^ (n + 2) := by ring
      _ ≤ _ := h2
      _ = 1 + (n + 1 + 2) * t + (n + 2) * t ^ 2 +
          (n + 1) * (n + 2) / 2 * (t ^ 2 * (1 + t) ^ (n + 1)) := by ring
      _ ≤ 1 + (n + 1 + 2) * t + (n + 2) * (t ^ 2 * (1 + t) ^ (n + 1)) +
          (n + 1) * (n + 2) / 2 * (t ^ 2 * (1 + t) ^ (n + 1)) := by linarith
      _ = _ := by ring

/-- A lower bound for `(1 - t) ^ (n + 2)` with a second order remainder, for `0 ≤ t ≤ 1`. -/
private theorem le_one_sub_pow (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (n + 2) * t + (n + 1) * (n + 2) / 2 * (t ^ 2 * (1 - t) ^ n) ≤ (1 - t) ^ (n + 2) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    have h1 : (1 - t) ^ (n + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - t by linarith)
    have h3 : (n + 2) * (t ^ 2 * (1 - t) ^ (n + 1)) ≤ (n + 2 : ℝ) * t ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg t) h1) (by positivity)
    push_cast
    calc _ = 1 - (n + 1 + 2) * t + (n + 2) * (t ^ 2 * (1 - t) ^ (n + 1)) +
          (n + 1) * (n + 2) / 2 * (t ^ 2 * (1 - t) ^ (n + 1)) := by ring
      _ ≤ 1 - (n + 1 + 2) * t + (n + 2) * t ^ 2 +
          (n + 1) * (n + 2) / 2 * (t ^ 2 * (1 - t) ^ (n + 1)) := by linarith
      _ = _ := by ring
      _ ≤ _ := h2
      _ = _ := by ring

/-- If `e ^ 2 (1 - e) ^ k ≤ t ^ 2 (1 + t) ^ k` with `0 ≤ t` and `0 < e < 1`, then `e (1 - k e) ≤
t`. -/
private theorem near_mul_le (k : ℕ) {t e : ℝ} (ht0 : 0 ≤ t) (he0 : 0 < e) (he1 : e < 1)
    (h3 : e ^ 2 * (1 - e) ^ k ≤ t ^ 2 * (1 + t) ^ k) : e * (1 - k * e) ≤ t := by
  by_contra hcon
  push Not at hcon
  have hy : 0 < 1 - k * e := by
    by_contra hneg
    push Not at hneg
    exact absurd (mul_nonpos_of_nonneg_of_nonpos he0.le hneg) (by linarith)
  have hb1 : 1 - k * e ≤ (1 - e) ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -e by linarith) k
    calc _ = 1 + (k : ℝ) * -e := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hr0 : 0 < 1 + t := by linarith
  have hrp : 0 < (1 + t) ^ k := by positivity
  have hrk : (1 + t) ^ k * (1 - k * t) ≤ 1 := by
    have h7 : t / (1 + t) ≤ t := div_le_self ht0 (by linarith)
    have h7' : t / (1 + t) ≤ 1 := by rw [div_le_one hr0]; linarith
    have h5 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(t / (1 + t)) by linarith) k
    have h6 : 1 + -(t / (1 + t)) = 1 / (1 + t) := by
      field_simp; ring
    rw [h6, one_div, inv_pow] at h5
    have h8 : 1 - (k : ℝ) * t ≤ ((1 + t) ^ k)⁻¹ := by
      have := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    calc _ ≤ (1 + t) ^ k * ((1 + t) ^ k)⁻¹ := mul_le_mul_of_nonneg_left h8 hrp.le
      _ = 1 := mul_inv_cancel₀ hrp.ne'
  have hkt : 1 - k * e * (1 - k * e) ≤ 1 - k * t := by
    have := mul_le_mul_of_nonneg_left hcon.le (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have hy0 : 0 ≤ k * e := by positivity
  generalize (k : ℝ) * e = y at *
  generalize (k : ℝ) * t = z at *
  generalize (1 - e) ^ k = A at *
  generalize (1 + t) ^ k = R at *
  have hpos : 0 < 1 - y * (1 - y) := by nlinarith
  have h9 : e ^ 2 * (A * (1 - z)) ≤ t ^ 2 := by
    calc _ = e ^ 2 * A * (1 - z) := by ring
      _ ≤ t ^ 2 * R * (1 - z) := mul_le_mul_of_nonneg_right h3 (hpos.le.trans hkt)
      _ = t ^ 2 * (R * (1 - z)) := by ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hrk (sq_nonneg t)
      _ = _ := mul_one _
  have h10 : (1 - y) * (1 - y * (1 - y)) ≤ A * (1 - z) :=
    mul_le_mul hb1 hkt hpos.le (hy.le.trans hb1)
  have h11 : t ^ 2 < (e * (1 - y)) ^ 2 := pow_lt_pow_left₀ hcon ht0 two_ne_zero
  have h12 : (1 - y) ^ 2 ≤ (1 - y) * (1 - y * (1 - y)) := by
    have : 0 ≤ (1 - y) * y ^ 2 := by positivity
    linarith [this, show (1 - y) * (1 - y * (1 - y)) - (1 - y) ^ 2 = (1 - y) * y ^ 2 by ring]
  have h13 := mul_le_mul_of_nonneg_left (h12.trans h10) (sq_nonneg e)
  have h14 : (e * (1 - y)) ^ 2 = e ^ 2 * (1 - y) ^ 2 := by ring
  linarith

/-- The lower bound `1 - (m - 1) (1 - a) ≤ 2 a x - a ^ 2`, useful for `a` near `1`. -/
private theorem le_of_near {m : ℕ} {a x r : ℝ} (H : PolarData m a x r) :
    1 - (m - 1) * (1 - a) ≤ 2 * a * x - a ^ 2 := by
  obtain ⟨hm, ha, ha', hx, hr1, hsq, hpol⟩ := H
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, a = 1 - e := ⟨1 - a, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, r = 1 + t := ⟨r - 1, by ring⟩
  have he0 : 0 < e := by linarith
  have he1 : e < 1 := by linarith
  have ht0 : 0 ≤ t := by linarith
  have h1 := one_add_pow_le k t ht0
  have h2 := le_one_sub_pow k e he0.le he1.le
  have hk : (0 : ℝ) < (k + 1) * (k + 2) / 2 := by positivity
  have h3 : e ^ 2 * (1 - e) ^ k ≤ t ^ 2 * (1 + t) ^ k := by
    refine le_of_mul_le_mul_left ?_ hk
    push_cast at hpol
    have e5 : k + 1 + 1 = k + 2 := rfl
    rw [e5] at hpol
    linarith
  have h4 := near_mul_le k ht0 he0 he1 h3
  generalize 2 * (1 - e) * x - (1 - e) ^ 2 = D at *
  push_cast
  have hb : 1 - (1 - e) ^ 2 = e * (2 - e) := by ring
  rw [hb] at hsq
  have hpos : 0 < e * (2 - e) := mul_pos he0 (by linarith)
  have h5 : 2 * t ≤ e * (2 - e) * D := by linarith [sq_nonneg t]
  have h6 : 1 - ((k : ℝ) + 1 - 1) * (1 - (1 - e)) = 1 - k * e := by ring
  rw [h6]
  refine le_of_mul_le_mul_left ?_ hpos
  rcases le_total (1 - k * e) 0 with hneg | hneg
  · have := mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
    linarith
  · have h7 : 0 ≤ e * e * (1 - k * e) := by positivity
    have h8 : e * (2 - e) * (1 - k * e) = 2 * (e * (1 - k * e)) - e * e * (1 - k * e) := by ring
    linarith

section
open Finset

/-- Two bounds for the integral of the variance term, by splitting `[0, 1]` at `1/2`. -/
private theorem variance_integral_le {m : ℕ} (hm : 3 ≤ m) (γ : Fin m → ℂ) (hγ : ∀ i, ‖γ i‖ ≤ 1)
    {a x h q : ℝ}
    (ha0 : 0 < a) (hx : m * x = ∑ i, (γ i).re) (hh0 : 0 ≤ h) (hh1 : h < 1) (hq0 : 0 ≤ q)
    (hh : (m - 2) * (1 + a ^ 2 / 4) - a * (m * x - 2) ≤ (m - 2) * h ^ 2)
    (hq : (m - 2) * (1 + a ^ 2) - 2 * a * (m * x - 2) ≤ (m - 2) * q ^ 2) :
    ‖∫ s in (0 : ℝ)..1, (s : ℂ) * ∑ i, ∑ j, (γ i - γ j) ^ 2 *
        ∏ l ∈ (univ.erase i).erase j, (1 - (s : ℂ) * a * γ l)‖ ≤
      (∑ i, ∑ j, ‖γ i - γ j‖ ^ 2) * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m)) +
        (h ^ (m - 2) / 6 + 5 * q ^ (m - 2) / 24)) ∧
    (h < q → ‖∫ s in (0 : ℝ)..1, (s : ℂ) * ∑ i, ∑ j, (γ i - γ j) ^ 2 *
        ∏ l ∈ (univ.erase i).erase j, (1 - (s : ℂ) * a * γ l)‖ ≤
      (∑ i, ∑ j, ‖γ i - γ j‖ ^ 2) * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m)) +
        q ^ (m - 1) / (2 * (m - 1) * (q - h)))) := by
  set V := ∑ i, ∑ j, ‖γ i - γ j‖ ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  set E : ℝ → ℂ := fun s ↦ ∑ i, ∑ j, (γ i - γ j) ^ 2 *
    ∏ l ∈ (univ.erase i).erase j, (1 - (s : ℂ) * a * γ l) with hE
  have hEc : Continuous E := by fun_prop
  -- pointwise bound
  have hEb : ∀ s K : ℝ, 0 ≤ s → (∀ i j, i ≠ j →
      ‖∏ l ∈ (univ.erase i).erase j, (1 - (s : ℂ) * a * γ l)‖ ≤ K) →
      ‖(s : ℂ) * E s‖ ≤ V * (s * K) := by
    intro s K hs hK
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    have : ‖E s‖ ≤ V * K := by
      rw [hE, hV, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_pow]
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_le_mul_of_nonneg_left (hK i j hij) (by positivity)
    calc s * ‖E s‖ ≤ s * (V * K) := mul_le_mul_of_nonneg_left this hs
      _ = _ := by ring
  have hm2 : ((m - 2 : ℕ) : ℝ) = m - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have S0 : ∀ i j, i ≠ j →
      ∑ l ∈ (univ.erase i).erase j, ‖1 - ((0 : ℝ) : ℂ) * a * γ l‖ ≤ (m - 2) * 1 :=
    fun i j hij ↦ pair_sum_le hm γ hγ ha0 hx i j hij 0 1 le_rfl zero_le_one (by linarith)
  have S1 : ∀ i j, i ≠ j →
      ∑ l ∈ (univ.erase i).erase j, ‖1 - ((1 / 2 : ℝ) : ℂ) * a * γ l‖ ≤ (m - 2) * h :=
    fun i j hij ↦ pair_sum_le hm γ hγ ha0 hx i j hij (1 / 2) h (by norm_num) hh0 (by linarith)
  have S2 : ∀ i j, i ≠ j →
      ∑ l ∈ (univ.erase i).erase j, ‖1 - ((1 : ℝ) : ℂ) * a * γ l‖ ≤ (m - 2) * q :=
    fun i j hij ↦ pair_sum_le hm γ hγ ha0 hx i j hij 1 q zero_le_one hq0 (by linarith)
  have hsE : Continuous fun s : ℝ ↦ (s : ℂ) * E s := Complex.continuous_ofReal.mul hEc
  -- first half
  have I1 : ‖∫ s in (0 : ℝ)..(1 / 2), (s : ℂ) * E s‖ ≤
      V * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m))) := by
    have e1 : (1 : ℝ) / (4 * (1 - h) ^ 2 * ((m - 1) * m)) =
        1 / (4 * (1 - h) ^ 2 * (((m - 2 : ℕ) + 1) * ((m - 2 : ℕ) + 2))) := by
      rw [hm2]; ring_nf
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_first_le (m - 2) hh0 hh1) hV0)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun s hs ↦ hEb s _ hs.1.le fun i j hij ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine (pair_prod_le hm γ i j hij s 0 (1 / 2) (1 - 2 * s) (2 * s) (by linarith [hs.2])
      (by linarith [hs.1]) (by ring) (by ring) 1 h (S0 i j hij) (S1 i j hij)).trans (le_of_eq ?_)
    congr 1; ring
  -- second half
  have hpp : ∀ s ∈ Set.Ioc (1 / 2 : ℝ) 1, ∀ i j, i ≠ j →
      ‖∏ l ∈ (univ.erase i).erase j, (1 - (s : ℂ) * a * γ l)‖ ≤
        ((2 - 2 * s) * h + (2 * s - 1) * q) ^ (m - 2) := fun s hs i j hij ↦
    pair_prod_le hm γ i j hij s (1 / 2) 1 (2 - 2 * s) (2 * s - 1) (by linarith [hs.2])
      (by linarith [hs.1]) (by ring) (by ring) h q (S1 i j hij) (S2 i j hij)
  have I2 : ‖∫ s in (1 / 2 : ℝ)..1, (s : ℂ) * E s‖ ≤
      V * (h ^ (m - 2) / 6 + 5 * q ^ (m - 2) / 24) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_second_half (m - 2) h q).le hV0)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun s hs ↦ hEb s _ (by linarith [hs.1]) fun i j hij ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine (hpp s hs i j hij).trans ?_
    have := (convexOn_pow (𝕜 := ℝ) (m - 2)).2 (Set.mem_Ici.2 hh0) (Set.mem_Ici.2 hq0)
      (show 0 ≤ 2 - 2 * s by linarith [hs.2]) (show 0 ≤ 2 * s - 1 by linarith [hs.1]) (by ring)
    simpa only [smul_eq_mul] using this
  have I2' : h < q → ‖∫ s in (1 / 2 : ℝ)..1, (s : ℂ) * E s‖ ≤
      V * (q ^ (m - 1) / (2 * (m - 1) * (q - h))) := by
    intro hhq
    have e1 : q ^ (m - 1) / (2 * (m - 1) * (q - h)) =
        q ^ (m - 2 + 1) / (2 * ((m - 2 : ℕ) + 1) * (q - h)) := by
      rw [hm2, show m - 2 + 1 = m - 1 by omega]; ring_nf
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_second_le (m - 2) hh0 hhq) hV0)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun s hs ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine (hEb s _ (by linarith [hs.1]) (hpp s hs)).trans (mul_le_mul_of_nonneg_left ?_ hV0)
    refine mul_le_of_le_one_left (pow_nonneg ?_ _) hs.2
    exact add_nonneg (mul_nonneg (by linarith [hs.2]) hh0) (mul_nonneg (by linarith [hs.1]) hq0)
  have hsplit : ∫ s in (0 : ℝ)..1, (s : ℂ) * E s =
      (∫ s in (0 : ℝ)..(1 / 2), (s : ℂ) * E s) + ∫ s in (1 / 2 : ℝ)..1, (s : ℂ) * E s :=
    (intervalIntegral.integral_add_adjacent_intervals (hsE.intervalIntegrable _ _)
      (hsE.intervalIntegrable _ _)).symm
  refine ⟨?_, fun hhq ↦ ?_⟩
  · rw [hsplit, mul_add]
    exact (norm_add_le _ _).trans (add_le_add I1 I2)
  · rw [hsplit, mul_add]
    exact (norm_add_le _ _).trans (add_le_add I1 (I2' hhq))

end

section
open Finset

/-- The bound `p ^ (m + 1)` for the boundary term at `s = 1`. -/
private theorem norm_boundary_le {m : ℕ} (hm : 3 ≤ m) (γ : Fin m → ℂ) (hγ : ∀ i, ‖γ i‖ ≤ 1)
    {a x p : ℝ}
    (hx : m * x = ∑ i, (γ i).re) (hp0 : 0 ≤ p) (hp : 1 + a ^ 2 - 2 * a * x ≤ p ^ 2) (c : ℂ)
    (hmcc : m * c = ∑ i, γ i) :
    ‖(1 - ((1 : ℝ) : ℂ) * a * c) * ∏ i, (1 - ((1 : ℝ) : ℂ) * a * γ i)‖ ≤ p ^ (m + 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- the boundary term
  have hmean : ∑ i, ‖1 - ((1 : ℝ) : ℂ) * a * γ i‖ ≤ m * p := by
    have := sum_le_of_sum_sq_le (univ : Finset (Fin m)) (fun i ↦ ‖1 - ((1 : ℝ) : ℂ) * a * γ i‖) p
        hp0 ?_
    · simpa using this
    · calc _ ≤ ∑ i, (1 - 2 * 1 * a * (γ i).re + 1 ^ 2 * a ^ 2) :=
            sum_le_sum fun i _ ↦ norm_one_sub_sq_le 1 a _ (hγ i)
        _ = m * (1 + a ^ 2 - 2 * a * x) := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hx]
            simp
            ring
        _ ≤ _ := by
            simpa using mul_le_mul_of_nonneg_left hp hm0.le
  have hT1le : ‖(1 - ((1 : ℝ) : ℂ) * a * c) * ∏ i, (1 - ((1 : ℝ) : ℂ) * a * γ i)‖ ≤ p ^ (m + 1) :=
      by
    rw [norm_mul, norm_prod, pow_succ']
    refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ ↦ norm_nonneg _) hp0
    · have e : (m : ℂ) * (1 - ((1 : ℝ) : ℂ) * a * c) = ∑ i, (1 - ((1 : ℝ) : ℂ) * a * γ i) := by
        rw [sum_sub_distrib, ← mul_sum, ← hmcc]
        simp
        ring
      have e2 : (m : ℝ) * ‖1 - ((1 : ℝ) : ℂ) * a * c‖ ≤ m * p := by
        calc _ = ‖(m : ℂ) * (1 - ((1 : ℝ) : ℂ) * a * c)‖ := by
              rw [norm_mul, Complex.norm_natCast]
          _ ≤ _ := by rw [e]; exact (norm_sum_le _ _).trans hmean
      exact le_of_mul_le_mul_left e2 hm0
    · have := prod_le_mean_pow (univ : Finset (Fin m)) (fun i ↦ ‖1 - ((1 : ℝ) : ℂ) * a * γ i‖)
        (fun _ _ ↦ norm_nonneg _) p (by simp; omega) (by simpa using hmean)
      simpa using this
  exact hT1le

end

section
open Finset

/-- The variance term is at most `(1 - C ^ 2) / 2` once its constant is at most `1/2`. -/
private theorem variance_le_half {m a C V J N : ℝ} (hm0 : 0 < m) (hc1 : C ≤ 1)
    (hV : V ≤ 2 * m ^ 2 * (1 - C ^ 2)) (hJ0 : 0 ≤ J) (h1 : N ≤ V * J)
    (h2 : a ^ 2 * m * J ≤ 1 / 2) (hC0 : 0 ≤ C := by positivity) :
    a ^ 2 / (2 * m) * N ≤ (1 - C ^ 2) / 2 := by
  have h3 : 0 ≤ 1 - C ^ 2 := by nlinarith
  calc _ ≤ a ^ 2 / (2 * m) * (2 * m ^ 2 * (1 - C ^ 2) * J) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hV hJ0)) (by positivity)
    _ = a ^ 2 * m * J * (1 - C ^ 2) := by field_simp
    _ ≤ 1 / 2 * (1 - C ^ 2) := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

/-- The origin inequality `hO` contradicts the conclusion `ScalarBound` of the scalar analysis. -/
private theorem false_of_scalarBound {m : ℕ} (hm : 3 ≤ m) (γ : Fin m → ℂ) (hγ : ∀ i, ‖γ i‖ ≤ 1)
    {a x : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hx : m * x = ∑ i, (γ i).re) (hC : ScalarBound m a x)
    (hO : (m + 1) * ‖∫ s in (0 : ℝ)..1, ∏ i, (1 - (s : ℂ) * a * γ i)‖ ≤ 1) : False := by
  obtain ⟨h, q, p, hh0, hh1, hq0, hp0, hh, hq, hp, hpn, hJ⟩ := hC
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  set c : ℂ := (∑ i, γ i) / m with hc
  have hmcc : m * c = ∑ i, γ i := by rw [hc]; field_simp
  have hcre : c.re = x := by
    have h1 := congrArg Complex.re hmcc
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.re_sum] at h1
    rw [← hx] at h1
    exact mul_left_cancel₀ hm0.ne' h1
  have hc1 : ‖c‖ ≤ 1 := by
    rw [hc, norm_div, Complex.norm_natCast, div_le_one hm0]
    calc _ ≤ ∑ i, ‖γ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := sum_le_sum fun i _ ↦ hγ i
      _ = m := by simp
  have hxc : x ≤ ‖c‖ := hcre ▸ Complex.re_le_norm c
  set E : ℝ → ℂ := fun s ↦ ∑ i, ∑ j, (γ i - γ j) ^ 2 *
    ∏ l ∈ (univ.erase i).erase j, (1 - (s : ℂ) * a * γ l) with hE
  have hEc : Continuous E := by fun_prop
  have main : a ^ 2 / (2 * m) * ‖∫ s in (0 : ℝ)..1, (s : ℂ) * E s‖ ≤ (1 - ‖c‖ ^ 2) / 2 := by
    obtain ⟨P1, P2⟩ := variance_integral_le hm γ hγ ha0 hx hh0 hh1 hq0 hh hq
    have hVle := sum_norm_sub_sq_le γ hγ c hmcc
    have hJ1 : 0 ≤ 1 / (4 * (1 - h) ^ 2 * (((m : ℝ) - 1) * m)) :=
      div_nonneg zero_le_one (mul_nonneg (by positivity) (mul_nonneg (by linarith) hm0.le))
    rcases hJ with hJ | ⟨hhq, hJ⟩
    · exact variance_le_half hm0 hc1 hVle (add_nonneg hJ1 (by positivity)) P1 hJ
    · exact variance_le_half hm0 hc1 hVle (add_nonneg hJ1 (div_nonneg (pow_nonneg hq0 _)
        (mul_nonneg (by linarith) (by linarith)))) (P2 hhq) hJ
  -- the integrated identity
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_weighted_prod (by omega) γ a c hmcc s)
    (a := (0 : ℝ)) (b := 1) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsE : Continuous fun s : ℝ ↦ (s : ℂ) * E s := Complex.continuous_ofReal.mul hEc
  have hTc : Continuous fun s : ℝ ↦ ∏ i, (1 - (s : ℂ) * a * γ i) := by fun_prop
  rw [intervalIntegral.integral_sub ((hTc.const_mul _).intervalIntegrable _ _)
    ((hsE.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at key
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, prod_const_one, mul_one] at key
  set I := ∫ s in (0 : ℝ)..1, ∏ i, (1 - (s : ℂ) * a * γ i) with hI
  set F := ∫ s in (0 : ℝ)..1, (s : ℂ) * E s with hF
  set T1 := (1 - ((1 : ℝ) : ℂ) * a * c) * ∏ i, (1 - ((1 : ℝ) : ℂ) * a * γ i) with hT1
  have hone : (1 : ℂ) = T1 + (a * (m + 1) * c) * I + a ^ 2 / (2 * m) * F := by
    linear_combination key
  have hT1le : ‖T1‖ ≤ p ^ (m + 1) := norm_boundary_le hm γ hγ hx hp0 hp c hmcc
  have hmid : ‖(a * (m + 1) * c : ℂ) * I‖ ≤ a * ‖c‖ := by
    have e : ‖(a * (m + 1) * c : ℂ)‖ = a * (m + 1) * ‖c‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      congr 2
      exact_mod_cast Complex.norm_natCast (m + 1)
    rw [norm_mul, e]
    calc _ = a * ‖c‖ * ((m + 1) * ‖I‖) := by ring
      _ ≤ a * ‖c‖ * 1 := mul_le_mul_of_nonneg_left hO (by positivity)
      _ = _ := mul_one _
  have hlast : ‖(a ^ 2 / (2 * m) : ℂ) * F‖ ≤ (1 - ‖c‖ ^ 2) / 2 := by
    have e : ‖(a ^ 2 / (2 * m) : ℂ)‖ = a ^ 2 / (2 * m) := by
      simp [abs_of_pos ha0]
    rw [norm_mul, e]
    exact main
  have hfin : 1 ≤ p ^ (m + 1) + a * ‖c‖ + (1 - ‖c‖ ^ 2) / 2 := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖T1 + (a * (m + 1) * c) * I + a ^ 2 / (2 * m) * F‖ := by rw [← hone]
      _ ≤ _ := (norm_add₃_le).trans (add_le_add (add_le_add hT1le hmid) hlast)
  nlinarith [mul_le_mul_of_nonneg_right hxc (sub_nonneg.2 ha1.le), sq_nonneg (1 - ‖c‖)]

end

/-- A candidate upper bound for the square root of `T`, by seven Newton cellSteps from `10000`. -/
private def sqrtUp (T : ℕ) : ℕ :=
  (fun H ↦ (H * H + T + 2 * H) / (2 * H + 1) + 1)^[7] 10000

/-- The check that `H` and `Q` are admissible values of `h` and `q`, in units of `1/10000`, and that
the constant of the variance term is at most `1/2`, for `a` between `A0` and `A1`. -/
private def constOK (m g A0 A1 H Q : ℕ) : Bool :=
  4 * 10000 ^ 2 ≤ 4 * H ^ 2 + 2 * g * 10000 + A0 ^ 2 && 10000 ^ 2 ≤ Q ^ 2 + g * 10000 &&
  H < 10000 &&
  A1 ^ 2 * (6 * 10000 ^ 2 * 10000 ^ (m - 2) +
    m * (m - 1) * (10000 - H) ^ 2 * (4 * H ^ (m - 2) + 5 * Q ^ (m - 2))) ≤
    12 * 10000 ^ 2 * (10000 - H) ^ 2 * (m - 1) * 10000 ^ (m - 2)

/-- In units of `1/10000`, a candidate lower bound `g` for `(m - 2) g ≤ m d - 2 (1 - E ^ 2)`,
certified under the hypotheses of `gapOf_sound`. -/
private def gapOf (m d E : ℕ) : ℕ := (m * d * 10000 - 2 * (10000 ^ 2 - E ^ 2)) / ((m - 2) * 10000)

/-- The check of the cell `1 - E0 / 10000 ≤ a ≤ 1 - E1 / 10000`, with `r` compared to `1 + R /
10000`. -/
private def cellOK (m E1 E0 R : ℕ) : Bool :=
  let d := 10000 * (R * (20000 + R)) / (E0 * (20000 - E0))
  let g := gapOf m d E1
  let H := sqrtUp ((4 * 10000 ^ 2 - 2 * g * 10000 - (10000 - E0) ^ 2 + 3) / 4)
  let Q := sqrtUp (10000 ^ 2 - g * 10000)
  E1 < E0 && E0 ≤ 10000 &&
  (10000 + R) ^ (m + 1) < (10000 - E1) ^ (m + 1) + (m + 1) * (R + E1) * 10000 ^ m &&
  (10000 ^ 2 < d * 10000 + E1 ^ 2 ||
    (2 * (10000 ^ 2 - E1 ^ 2) ≤ m * d * 10000 && constOK m g (10000 - E0) (10000 - E1) H Q &&
      2 * Q ^ (m + 1) * (10000 - E1) < (d * 10000 + (10000 - E0) ^ 2) * E1 * 10000 ^ (m - 1)))

/-- The check of the range `1 - E / 10000 ≤ a < 1`. -/
private def nearOK (m E : ℕ) : Bool :=
  let d := 10000 - (m - 1) * E
  let g := gapOf m d 0
  let H := sqrtUp ((4 * 10000 ^ 2 - 2 * g * 10000 - (10000 - E) ^ 2 + 3) / 4)
  let Q := sqrtUp (10000 ^ 2 - g * 10000)
  (m - 1) * E ≤ 10000 && 2 * 10000 ^ 2 ≤ m * d * 10000 && constOK m g (10000 - E) 10000 H Q &&
    2 * (m - 1) * Q ^ (m - 1) < (d * 10000 + (10000 - E) ^ 2) * 10000 ^ (m - 3)

/-- Bisection for the largest `R` that satisfies the comparison of powers in `cellOK`. -/
private def findR (m E1 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    let R := (lo + hi) / 2
    if (10000 + R) ^ (m + 1) < (10000 - E1) ^ (m + 1) + (m + 1) * (R + E1) * 10000 ^ m
    then findR m E1 f R hi else findR m E1 f lo R

/-- The ratios, in percent, by which `cellsOK` tries to enlarge `1 - a` from one cell to the next.
-/
private def cellSteps : List ℕ := [400, 300, 200, 150, 130, 120, 110, 106, 103, 102, 101]

/-- The check of `0 < a ≤ 1 - E1 / 10000` by successive cells, with at most the given number of
cells. -/
private def cellsOK (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, E1 =>
    let R := findR m E1 14 0 10000
    match cellSteps.find? fun c ↦ cellOK m E1 (min 10000 (E1 * c / 100 + 1)) R with
    | none => false
    | some c => let E0 := min 10000 (E1 * c / 100 + 1); E0 == 10000 || cellsOK m f E0

/-- The values, in units of `1/10000`, of `(m - 1) (1 - a)` tried by `degreeOK` for the range near
`1`. -/
private def nearStarts : List ℕ := [6000, 5000, 4000, 3000, 2500, 1900, 1300, 620, 560, 500]

/-- The check of all `0 < a < 1` for one `m`. -/
private def degreeOK (m : ℕ) : Bool :=
  match nearStarts.find? fun y ↦ nearOK m (y / (m - 1)) with
  | none => false
  | some y => cellsOK m 120 (y / (m - 1))

/-- The real inequalities given by `constOK`. -/
private theorem constOK_sound {m g A0 A1 H Q : ℕ} (hm : 5 ≤ m) (h : constOK m g A0 A1 H Q = true) :
    (H : ℝ) / 10000 < 1 ∧
    1 - (g / 10000 : ℝ) / 2 - (A0 / 10000 : ℝ) ^ 2 / 4 ≤ (H / 10000 : ℝ) ^ 2 ∧
    1 - (g / 10000 : ℝ) ≤ (Q / 10000 : ℝ) ^ 2 ∧
    (A1 / 10000 : ℝ) ^ 2 * (1 / (4 * (1 - (H / 10000 : ℝ)) ^ 2 * (m - 1)) +
      m * ((H / 10000 : ℝ) ^ (m - 2) / 6 + 5 * (Q / 10000 : ℝ) ^ (m - 2) / 24)) ≤ 1 / 2 := by
  simp only [constOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' : (4 * 10000 ^ 2 : ℝ) ≤ 4 * H ^ 2 + 2 * g * 10000 + A0 ^ 2 := by exact_mod_cast h1
  have h2' : (10000 ^ 2 : ℝ) ≤ Q ^ 2 + g * 10000 := by exact_mod_cast h2
  have h3' : (H : ℝ) < 10000 := by exact_mod_cast h3
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hH : ((10000 - H : ℕ) : ℝ) = 10000 - H := by rw [Nat.cast_sub h3.le]; norm_num
  have h4' : (A1 ^ 2 * (6 * 10000 ^ 2 * 10000 ^ (m - 2) +
      m * (m - 1) * (10000 - H) ^ 2 * (4 * H ^ (m - 2) + 5 * Q ^ (m - 2))) : ℝ) ≤
      12 * 10000 ^ 2 * (10000 - H) ^ 2 * (m - 1) * 10000 ^ (m - 2) := by
    rw [← hm1, ← hH]; exact_mod_cast h4
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow (H : ℝ), div_pow (Q : ℝ)]
  have hW : (0 : ℝ) < 10000 ^ (m - 2) := by positivity
  generalize (10000 : ℝ) ^ (m - 2) = W at *
  generalize (H : ℝ) ^ (m - 2) = U at *
  generalize (Q : ℝ) ^ (m - 2) = Z at *
  have hu : (0 : ℝ) < 10000 - H := by linarith
  have hu' : 1 - (H : ℝ) / 10000 = (10000 - H) / 10000 := by ring
  rw [hu']
  generalize (10000 : ℝ) - H = u at *
  have hm1' : (0 : ℝ) < m - 1 := by linarith
  generalize (m : ℝ) - 1 = M at *
  have e : (A1 / 10000 : ℝ) ^ 2 * (1 / (4 * (u / 10000) ^ 2 * M) +
      m * (U / W / 6 + 5 * (Z / W) / 24)) =
      (A1 ^ 2 * (6 * 10000 ^ 2 * W + m * M * u ^ 2 * (4 * U + 5 * Z))) /
        (24 * 10000 ^ 2 * u ^ 2 * M * W) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- The real inequality satisfied by `gapOf`. -/
private theorem gapOf_sound {m d E : ℕ} (hm : 5 ≤ m) (hE : E ≤ 10000)
    (h : 2 * (10000 ^ 2 - E ^ 2) ≤ m * d * 10000) :
    ((m : ℝ) - 2) * (gapOf m d E / 10000 : ℝ) ≤
      m * (d / 10000 : ℝ) - 2 * (1 - (E / 10000 : ℝ) ^ 2) := by
  have h1 : gapOf m d E * ((m - 2) * 10000) ≤ m * d * 10000 - 2 * (10000 ^ 2 - E ^ 2) :=
    Nat.div_mul_le_self _ _
  have hE2 : E ^ 2 ≤ 10000 ^ 2 := Nat.pow_le_pow_left hE 2
  have h2 : ((gapOf m d E * ((m - 2) * 10000) : ℕ) : ℝ) ≤
      ((m * d * 10000 - 2 * (10000 ^ 2 - E ^ 2) : ℕ) : ℝ) := by exact_mod_cast h1
  have e1 : ((10000 ^ 2 - E ^ 2 : ℕ) : ℝ) = 10000 ^ 2 - (E : ℝ) ^ 2 := by
    rw [Nat.cast_sub hE2]; norm_num
  have e2 : ((m - 2 : ℕ) : ℝ) = m - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    e1, e2] at h2
  norm_num at h2 ⊢
  linarith

/-- The bound of the boundary term for `a` in one cell of the check `cellOK`. -/
private theorem boundary_lt_of_cell {m : ℕ} (hm : 1 ≤ m) {Q D E0 E1 a x : ℝ} (hE0 : E0 ≤ 10000)
    (hE10 : 0 ≤ E1)
    (hE1 : E1 < 10000) (ha : 0 < a) (h0 : (10000 - E0) / 10000 ≤ a) (h1 : a ≤ 1 - E1 / 10000)
    (hD : D / 10000 ≤ 2 * a * x - a ^ 2) (hq : 2 * Q ^ (m + 1) * (10000 - E1) <
      (D * 10000 + (10000 - E0) ^ 2) * E1 * 10000 ^ (m - 1)) (hQ : 0 ≤ Q := by positivity)
    (hD0 : 0 ≤ D := by positivity) :
    (Q / 10000) ^ (m + 1) < x * (1 - a) := by
  have ha1 : (0 : ℝ) < 10000 - E1 := by linarith
  have hW : (0 : ℝ) < 10000 ^ (m - 1) := by positivity
  have e4 : (10000 : ℝ) ^ (m + 1) = 10000 ^ (m - 1) * 10000 ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, e4, div_lt_iff₀ (by positivity)]
  generalize (10000 : ℝ) ^ (m - 1) = W at *
  have hZ : 0 ≤ Q ^ (m + 1) := by positivity
  generalize Q ^ (m + 1) = Z at *
  have hx1 : D / 10000 + ((10000 - E0) / 10000) ^ 2 ≤ 2 * a * x := by
    have : ((10000 - E0) / 10000) ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by linarith) (by norm_num)) h0 2
    linarith
  have hx0 : 0 ≤ x := by
    have h5 : 0 ≤ 2 * a * x := le_trans (by positivity) hx1
    exact nonneg_of_mul_nonneg_right h5 (by positivity)
  have hx2 : D * 10000 + (10000 - E0) ^ 2 ≤ 2 * ((10000 - E1) * 10000 * x) := by
    have h6 : a * x ≤ (1 - E1 / 10000) * x := mul_le_mul_of_nonneg_right h1 hx0
    have e : D * 10000 + (10000 - E0) ^ 2 =
        10000 ^ 2 * (D / 10000 + ((10000 - E0) / 10000) ^ 2) := by ring
    have e' : 2 * ((10000 - E1) * 10000 * x) = 10000 ^ 2 * (2 * ((1 - E1 / 10000) * x)) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hx3 : E1 * x ≤ 10000 * (x * (1 - a)) := by
    have : (E1 / 10000) * x ≤ (1 - a) * x := mul_le_mul_of_nonneg_right (by linarith) hx0
    linarith
  have h7 : 2 * (10000 - E1) * Z < 2 * (10000 - E1) * (x * (1 - a) * (W * 10000 ^ 2)) := by
    calc _ = 2 * Z * (10000 - E1) := by ring
      _ < _ := hq
      _ ≤ 2 * ((10000 - E1) * 10000 * x) * E1 * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx2 hE10) hW.le
      _ = 2 * (10000 - E1) * 10000 * W * (E1 * x) := by ring
      _ ≤ 2 * (10000 - E1) * 10000 * W * (10000 * (x * (1 - a))) :=
        mul_le_mul_of_nonneg_left hx3 (by positivity)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h7 (by positivity)

/-- Soundness of `cellOK`. -/
private theorem cellOK_sound {m E1 E0 R : ℕ} (h : cellOK m E1 E0 R = true) {a x r : ℝ}
    (H : PolarData m a x r) (h0 : 1 - (E0 : ℝ) / 10000 ≤ a) (h1 : a ≤ 1 - (E1 : ℝ) / 10000) :
    ScalarBound m a x := by
  have hm := H.hm
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [cellOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hE, hE0⟩, hc1⟩, hc⟩ := h
  set d := 10000 * (R * (20000 + R)) / (E0 * (20000 - E0)) with hd
  have hdle : d * (E0 * (20000 - E0)) ≤ 10000 * (R * (20000 + R)) := Nat.div_mul_le_self _ _
  have hE1R : (E1 : ℝ) < E0 := by exact_mod_cast hE
  have hE0R : (E0 : ℝ) ≤ 10000 := by exact_mod_cast hE0
  have hdR : (d : ℝ) * (E0 * (20000 - E0)) ≤ 10000 * (R * (20000 + R)) := by
    have : ((d * (E0 * (20000 - E0)) : ℕ) : ℝ) ≤ ((10000 * (R * (20000 + R)) : ℕ) : ℝ) := by
      exact_mod_cast hdle
    push_cast [Nat.cast_sub (show E0 ≤ 20000 by omega)] at this
    exact this
  have hA1 : ((10000 - E1 : ℕ) : ℝ) = 10000 - E1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hA0 : ((10000 - E0 : ℕ) : ℝ) = 10000 - E0 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc1R : (10000 + R : ℝ) ^ (m + 1) <
      (10000 - E1) ^ (m + 1) + (m + 1) * (R + E1) * 10000 ^ m := by
    rw [← hA1]; exact_mod_cast hc1
  have hD : (d : ℝ) / 10000 ≤ 2 * a * x - a ^ 2 := by
    refine le_of_cell H (1 - E0 / 10000) (1 - E1 / 10000) (1 + R / 10000) (d / 10000)
      (by linarith) h0 h1 (by linarith [show (0 : ℝ) ≤ E1 / 10000 by positivity])
      (by linarith [show (0 : ℝ) ≤ R / 10000 by positivity]) (by positivity) ?_ (by linarith)
    have e1 : (1 + R / 10000 : ℝ) = (10000 + R) / 10000 := by ring
    have e2 : (1 - E1 / 10000 : ℝ) = (10000 - E1) / 10000 := by ring
    have hS : (0 : ℝ) < 10000 ^ m := by positivity
    rw [e1, e2, div_pow, div_pow, ← sub_pos]
    have e3 : ((10000 - E1 : ℝ) ^ (m + 1) / 10000 ^ (m + 1) - (m + 1) * ((10000 - E1) / 10000) -
        ((10000 + R) ^ (m + 1) / 10000 ^ (m + 1) - (m + 1) * ((10000 + R) / 10000))) =
        ((10000 - E1) ^ (m + 1) + (m + 1) * (R + E1) * 10000 ^ m - (10000 + R) ^ (m + 1)) /
          10000 ^ (m + 1) := by
      rw [pow_succ (10000 : ℝ) m]
      field_simp
      ring
    rw [e3]
    exact div_pos (by linarith) (by positivity)
  have hDa : 2 * a * x - a ^ 2 ≤ 1 - (E1 / 10000 : ℝ) ^ 2 := by
    have h2 : 2 * a * x ≤ 2 * a := by nlinarith [H.x1, H.a0]
    have h3 : (E1 / 10000 : ℝ) ^ 2 ≤ (1 - a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  rcases hc with hc | ⟨⟨hg, hp⟩, hq⟩
  · exfalso
    have : (10000 ^ 2 : ℝ) < d * 10000 + E1 ^ 2 := by exact_mod_cast hc
    linarith
  · obtain ⟨p1, p2, p3, p4⟩ := constOK_sound hm hp
    have hgs := gapOf_sound hm (by omega) hg
    rw [hA0] at p2
    rw [hA1] at p4
    generalize gapOf m d E1 = g at *
    generalize sqrtUp ((4 * 10000 ^ 2 - 2 * g * 10000 - (10000 - E0) ^ 2 + 3) / 4) = HH at *
    generalize sqrtUp (10000 ^ 2 - g * 10000) = Q at *
    have e1 : (1 - E1 / 10000 : ℝ) = (10000 - E1) / 10000 := by ring
    have e0 : (1 - E0 / 10000 : ℝ) = (10000 - E0) / 10000 := by ring
    refine scalarBound_of_bounds H ((10000 - E0) / 10000) ((10000 - E1) / 10000) (d / 10000)
        (g / 10000)
      (HH / 10000) (Q / 10000) (by linarith) (by linarith) (by linarith)
      (by linarith [show (0 : ℝ) ≤ E1 by positivity]) hD ?_ (by positivity) p1 (by positivity)
      p2 p3 p4 fun hgd ↦ ⟨Q / 10000, by positivity, by linarith, ?_⟩
    · have : (1 - (10000 - E1) / 10000 : ℝ) = E1 / 10000 := by ring
      rw [this]; exact hgs
    · have hqR : (2 * Q ^ (m + 1) * (10000 - E1) : ℝ) <
          (d * 10000 + (10000 - E0) ^ 2) * E1 * 10000 ^ (m - 1) := by
        rw [← hA1, ← hA0]; exact_mod_cast hq
      exact boundary_lt_of_cell (by omega) (by linarith) (by positivity) (by linarith) H.a0
        (by linarith) (by linarith) (by linarith) hqR

section
open Real

/-- The bound of the boundary term for `a` near `1`. -/
private theorem boundary_lt_of_near {m : ℕ} (hm : 5 ≤ m) {a x r d a0 q : ℝ} (H : PolarData m a x r)
    (ha0 : 0 ≤ a0)
    (h0 : a0 ≤ a) (hd : d ≤ 2 * a * x - a ^ 2) (hq0 : 0 ≤ q) (hqd : 1 - d ≤ q ^ 2)
    (hq : 2 * (m - 1) * q ^ (m - 1) < d + a0 ^ 2) (hd0 : 0 ≤ d) :
    ∃ p : ℝ, 0 ≤ p ∧ 1 + a ^ 2 - 2 * a * x ≤ p ^ 2 ∧ p ^ (m + 1) < x * (1 - a) := by
  have hn := le_of_near H
  have ha := H.a0
  have ha1 := H.a1
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hD1 : 2 * a * x - a ^ 2 ≤ 1 := by nlinarith [H.x1, sq_nonneg (1 - a)]
  have hx0 : 2 * a * x ≤ 2 * x := by
    have : 0 ≤ x := by
      have : 0 ≤ a * x := by linarith [sq_nonneg a]
      exact nonneg_of_mul_nonneg_right this ha
    nlinarith
  have hx : d + a0 ^ 2 ≤ 2 * x := by linarith [pow_le_pow_left₀ ha0 h0 2]
  set D := 2 * a * x - a ^ 2 with hD
  have hr : 0 ≤ 1 - D := by linarith
  refine ⟨√(1 - D), sqrt_nonneg _, by rw [sq_sqrt hr, hD]; linarith, ?_⟩
  have hpq : √(1 - D) ≤ q := by
    refine le_of_sq_le_sq ?_ hq0
    rw [sq_sqrt hr]; linarith
  have e : m + 1 = 2 + (m - 1) := by omega
  rw [e, pow_add, sq_sqrt hr]
  have he : 0 < 1 - a := by linarith
  calc (1 - D) * √(1 - D) ^ (m - 1) ≤ ((m - 1) * (1 - a)) * q ^ (m - 1) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (sqrt_nonneg _) hpq _) (by positivity)
          (mul_nonneg (by linarith) he.le)
    _ = ((m - 1) * q ^ (m - 1)) * (1 - a) := by ring
    _ < x * (1 - a) := mul_lt_mul_of_pos_right (by linarith) he

/-- Soundness of `nearOK`. -/
private theorem nearOK_sound {m E : ℕ} (h : nearOK m E = true) {a x r : ℝ}
    (H : PolarData m a x r) (h0 : 1 - (E : ℝ) / 10000 ≤ a) : ScalarBound m a x := by
  have hm := H.hm
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [nearOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hE, hg⟩, hp⟩, hq⟩ := h
  have hE1 : E ≤ 10000 := le_trans (Nat.le_mul_of_pos_left E (by omega)) hE
  have hgs := gapOf_sound hm (Nat.zero_le _) (E := 0) (by simpa using hg)
  obtain ⟨p1, p2, p3, p4⟩ := constOK_sound hm hp
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hd : ((10000 - (m - 1) * E : ℕ) : ℝ) = 10000 - (m - 1) * E := by
    rw [Nat.cast_sub hE, Nat.cast_mul, hm1]; norm_num
  have hd0 : (0 : ℝ) ≤ ((10000 - (m - 1) * E : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA0 : ((10000 - E : ℕ) : ℝ) = 10000 - E := by rw [Nat.cast_sub hE1]; norm_num
  have hE1R : (E : ℝ) ≤ 10000 := by exact_mod_cast hE1
  generalize gapOf m (10000 - (m - 1) * E) 0 = g at *
  generalize sqrtUp ((4 * 10000 ^ 2 - 2 * g * 10000 - (10000 - E) ^ 2 + 3) / 4) = HH at *
  generalize sqrtUp (10000 ^ 2 - g * 10000) = Q at *
  have hqR : (2 * (m - 1) * Q ^ (m - 1) : ℝ) <
      ((10000 - (m - 1) * E : ℕ) * 10000 + (10000 - E) ^ 2) * 10000 ^ (m - 3) := by
    rw [← hm1, ← hA0]; exact_mod_cast hq
  generalize 10000 - (m - 1) * E = d at *
  have hD : (d : ℝ) / 10000 ≤ 2 * a * x - a ^ 2 := by
    refine le_trans ?_ (le_of_near H)
    rw [hd]
    have := mul_le_mul_of_nonneg_left (show 1 - a ≤ E / 10000 by linarith)
      (show (0 : ℝ) ≤ m - 1 by linarith)
    linarith
  rw [hA0] at p2
  norm_num at p4 hgs
  refine scalarBound_of_bounds H ((10000 - E) / 10000) 1 (d / 10000) (g / 10000) (HH / 10000)
      (Q / 10000)
    (by linarith) (by linarith) H.a1.le le_rfl hD (by linarith) (by positivity) p1 (by positivity)
    p2 p3 (by simpa using p4) fun hgd ↦ ?_
  refine boundary_lt_of_near hm H (a0 := (10000 - E) / 10000) (d := d / 10000) (q := Q / 10000)
    (by linarith) (by linarith) hD (by positivity) (by linarith) ?_ (by positivity)
  have hW : (0 : ℝ) < 10000 ^ (m - 3) := by positivity
  have e4 : (10000 : ℝ) ^ (m - 1) = 10000 ^ (m - 3) * 10000 ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, e4]
  generalize (10000 : ℝ) ^ (m - 3) = W at *
  generalize (Q : ℝ) ^ (m - 1) = Z at *
  have e5 : (d : ℝ) / 10000 + ((10000 - E) / 10000) ^ 2 =
      ((d * 10000 + (10000 - E) ^ 2) * W) / (W * 10000 ^ 2) := by field_simp
  rw [e5, ← mul_div_assoc]
  exact div_lt_div_of_pos_right hqR (by positivity)

/-- Soundness of `cellsOK`. -/
private theorem cellsOK_sound {m : ℕ} {a x r : ℝ} (H : PolarData m a x r) : ∀ f E1 : ℕ, cellsOK m f
    E1 = true →
    a ≤ 1 - (E1 : ℝ) / 10000 → ScalarBound m a x := by
  intro f
  induction f with
  | zero => intro E1 h; simp [cellsOK] at h
  | succ f ih =>
    intro E1 h h1
    simp only [cellsOK] at h
    split at h
    · simp at h
    · rename_i c hc
      have hcell := List.find?_some hc
      by_cases h0 : 1 - ((min 10000 (E1 * c / 100 + 1) : ℕ) : ℝ) / 10000 ≤ a
      · exact cellOK_sound hcell H h0 h1
      · push Not at h0
        rw [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h
        · rw [h] at h0
          norm_num at h0
          linarith [H.a0]
        · exact ih _ h h0.le

/-- Soundness of `degreeOK`. -/
private theorem degreeOK_sound {m : ℕ} (h : degreeOK m = true) {a x r : ℝ} (H : PolarData m a x r) :
    ScalarBound m a x := by
  simp only [degreeOK] at h
  split at h
  · simp at h
  · rename_i y hy
    have hnear := List.find?_some hy
    rcases le_total (1 - ((y / (m - 1) : ℕ) : ℝ) / 10000) a with h0 | h0
    · exact nearOK_sound hnear H h0
    · exact cellsOK_sound H _ _ h h0

end

/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_0 : (List.range 14).all (fun k ↦ degreeOK (k + 5)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_1 : (List.range 16).all (fun k ↦ degreeOK (k + 19)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_2 : (List.range 30).all (fun k ↦ degreeOK (k + 35)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_3 : (List.range 35).all (fun k ↦ degreeOK (k + 65)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_4 : (List.range 35).all (fun k ↦ degreeOK (k + 100)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_5 : (List.range 32).all (fun k ↦ degreeOK (k + 135)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_6 : (List.range 30).all (fun k ↦ degreeOK (k + 167)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_7 : (List.range 27).all (fun k ↦ degreeOK (k + 197)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_8 : (List.range 26).all (fun k ↦ degreeOK (k + 224)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_9 : (List.range 26).all (fun k ↦ degreeOK (k + 250)) = true := by
  decide +kernel
/-- The check `degreeOK` for a range of values of `m`, by evaluation in the kernel. -/
private theorem degrees_ok_10 : (List.range 24).all (fun k ↦ degreeOK (k + 276)) = true := by
  decide +kernel

/-- For `1 ≤ z0 ≤ z`, `z exp (-z) ≤ z0 exp (-z0)`, in quotient form. -/
private theorem exp_neg_le {z z0 : ℝ} (h0 : 1 ≤ z0) (h : z0 ≤ z) :
    Real.exp (-z) ≤ Real.exp (-z0) * (z0 / z) := by
  have hz : 0 < z := by linarith
  have h1 : z / z0 ≤ Real.exp (z - z0) := by
    refine le_trans ?_ (Real.add_one_le_exp (z - z0))
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h)]
  have h2 : Real.exp (-z) = Real.exp (-z0) * (Real.exp (z - z0))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← inv_div]
  exact inv_anti₀ (by positivity) h1

/-- A rational upper bound for `exp (-n)`. -/
private theorem exp_neg_nat (n : ℕ) : Real.exp (-n) ≤ (10 / 27) ^ n := by
  have h : Real.exp (-1) ≤ 10 / 27 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  calc Real.exp (-n) = Real.exp (-1) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h n

/-- If `0 ≤ u ≤ 1` and `u ^ 2 ≤ 1 - v`, then `u ^ n ≤ exp (-(n v / 2))`. -/
private theorem pow_le_exp_neg {u v : ℝ} (hu : 0 ≤ u) (h : u ^ 2 ≤ 1 - v) (hu1 : u ≤ 1) (n : ℕ) :
    u ^ n ≤ Real.exp (-(n * (v / 2))) := by
  have h1 : u ≤ Real.exp (-(v / 2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  calc u ^ n ≤ Real.exp (-(v / 2)) ^ n := pow_le_pow_left₀ hu h1 n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The contribution of `[0, 1/2]` to the constant of the variance term is at most `1/4` for large
`m`. -/
private theorem large_first_half {m a δ h : ℝ} (hmR : 300 ≤ m) (ha0 : 0 < a) (hy : 8 ≤ (m - 2) * δ)
    (hδ0 : 0 < δ) (hh1 : h < 1) (hh : h ^ 2 = 1 - δ / 2 - a ^ 2 / 4) :
    a ^ 2 * m * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m))) ≤ 1 / 4 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hm1 : 0 < m - 1 := by linarith
  have hh1' : 0 < 1 - h := by linarith
  have hu : δ / 4 + a ^ 2 / 8 ≤ 1 - h := by linarith [sq_nonneg (1 - h)]
  have hu2 : δ * a ^ 2 / 8 ≤ (1 - h) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 2)
    linarith [sq_nonneg (δ / 4 - a ^ 2 / 8)]
  have hpos : 0 < (1 - h) ^ 2 := by positivity
  have e : a ^ 2 * m * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m))) =
      a ^ 2 / (4 * (1 - h) ^ 2 * (m - 1)) := by
    have : m ≠ 0 := by linarith
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : 8 ≤ (m - 1) * δ := by linarith
  have h2 : 8 * a ^ 2 ≤ (m - 1) * δ * a ^ 2 := mul_le_mul_of_nonneg_right h1 ha2.le
  have h3 := mul_le_mul_of_nonneg_left hu2 hm1.le
  linarith

/-- A numerical upper bound for `exp (-4)`. -/
private theorem exp_neg_four_le : Real.exp (-4) ≤ 0.0189 := by
  have := exp_neg_nat 4
  norm_num at this ⊢
  linarith

/-- A numerical upper bound for `exp (-3)`. -/
private theorem exp_neg_three_le : Real.exp (-3) ≤ 0.051 := by
  have := exp_neg_nat 3
  norm_num at this ⊢
  linarith

/-- A bound for the contribution of `h ^ (m - 2)` to the constant of the variance term for large
`m`. -/
private theorem large_second_half_left {m : ℕ} (hm : 300 ≤ m) {a δ h : ℝ} (ha0 : 0 < a)
    (hy : 8 ≤ (m - 2) * δ)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hh : h ^ 2 = 1 - δ / 2 - a ^ 2 / 4) :
    a ^ 2 * m * (h ^ (m - 2) / 6) ≤ 0.069 := by
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : ((m - 2 : ℕ) : ℝ) = m - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hhk : h ^ (m - 2) ≤ Real.exp (-2) * Real.exp (-((m - 2) * a ^ 2 / 8)) := by
    have := pow_le_exp_neg hh0 (show h ^ 2 ≤ 1 - (δ / 2 + a ^ 2 / 4) by linarith) hh1 (m - 2)
    rw [hk] at this
    refine this.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hB : (m - 2) * a ^ 2 * Real.exp (-((m - 2) * a ^ 2 / 8)) ≤ 8 * Real.exp (-1) := by
    have h1 := Real.add_one_le_exp ((m - 2) * a ^ 2 / 8 - 1)
    have h2 : Real.exp ((m - 2) * a ^ 2 / 8 - 1) =
        Real.exp (-1) * Real.exp ((m - 2) * a ^ 2 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hmk : (m : ℝ) ≤ 1.007 * (m - 2) := by linarith
  have hX : a ^ 2 * m ≤ a ^ 2 * (1.007 * (m - 2)) := mul_le_mul_of_nonneg_left hmk (sq_nonneg a)
  have hX0 : 0 ≤ a ^ 2 * (1.007 * ((m : ℝ) - 2)) := by
    have : (0 : ℝ) ≤ m - 2 := by linarith
    positivity
  have h1 : a ^ 2 * m * h ^ (m - 2) ≤ 1.007 * (8 * Real.exp (-3)) := by
    calc a ^ 2 * m * h ^ (m - 2) ≤ a ^ 2 * (1.007 * (m - 2)) *
          (Real.exp (-2) * Real.exp (-((m - 2) * a ^ 2 / 8))) :=
          mul_le_mul hX hhk (by positivity) hX0
      _ = 1.007 * Real.exp (-2) * ((m - 2) * a ^ 2 * Real.exp (-((m - 2) * a ^ 2 / 8))) := by
          ring
      _ ≤ 1.007 * Real.exp (-2) * (8 * Real.exp (-1)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 1.007 * (8 * (Real.exp (-2) * Real.exp (-1))) := by ring
      _ = _ := by rw [← Real.exp_add]; norm_num
  linarith [exp_neg_three_le]

/-- An exponential bound for `q ^ (m - 2)`. -/
private theorem large_pow_le {m : ℕ} (hm : 300 ≤ m) {δ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ^ 2 = 1 - δ) : q ^ (m - 2) ≤ Real.exp (-((m - 2) * δ / 2)) := by
  have hk : ((m - 2 : ℕ) : ℝ) = m - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have := pow_le_exp_neg hq0 hq.le hq1 (m - 2)
  rw [hk] at this
  refine this.trans (le_of_eq ?_); congr 1; ring

/-- A bound for the contribution of `q ^ (m - 2)` to the constant of the variance term for large
`m`, when `a ^ 2 ≤ 4 δ`. -/
private theorem large_second_half_right {m : ℕ} (hm : 300 ≤ m) {a δ q : ℝ} (hy : 8 ≤ (m - 2) * δ)
    (hδ0 : 0 < δ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ^ 2 = 1 - δ) (hc : a ^ 2 ≤ 4 * δ) :
    a ^ 2 * m * (5 * q ^ (m - 2) / 24) ≤ 0.128 := by
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < m - 2 := by linarith
  have hyexp : Real.exp (-((m - 2) * δ / 2)) ≤ Real.exp (-4) * (8 / ((m - 2) * δ)) := by
    have := exp_neg_le (z := (m - 2) * δ / 2) (z0 := 4) (by norm_num) (by linarith)
    refine this.trans (le_of_eq ?_)
    congr 1
    field_simp
    norm_num
  have hmk : (m : ℝ) ≤ 1.007 * (m - 2) := by linarith
  have h1 : a ^ 2 * m * q ^ (m - 2) ≤ 1.007 * (32 * Real.exp (-4)) := by
    calc a ^ 2 * m * q ^ (m - 2) ≤ 4 * δ * (1.007 * (m - 2)) *
          (Real.exp (-4) * (8 / ((m - 2) * δ))) :=
          mul_le_mul (mul_le_mul hc hmk (by positivity) (by positivity))
            ((large_pow_le hm hq0 hq1 hq).trans hyexp) (by positivity) (by positivity)
      _ = _ := by
          field_simp
          norm_num
  linarith [exp_neg_four_le]

/-- A bound for the contribution of `[1/2, 1]` to the constant of the variance term for large `m`,
when `4 δ < a ^ 2`. -/
private theorem large_second_half_of_lt {m : ℕ} (hm : 300 ≤ m) {a δ h q : ℝ} (ha0 : 0 < a)
    (hy : 8 ≤ (m - 2) * δ)
    (hh : h ^ 2 = 1 - δ / 2 - a ^ 2 / 4) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ^ 2 = 1 - δ) (hc : 4 * δ < a ^ 2) :
    h < q ∧ a ^ 2 * m * (q ^ (m - 1) / (2 * (m - 1) * (q - h))) ≤ 0.16 := by
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have ha2 : 0 < a ^ 2 := by positivity
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have h1 : a ^ 2 / 8 ≤ q ^ 2 - h ^ 2 := by linarith
  have hlt : h < q := by
    by_contra hcon
    push Not at hcon
    have := pow_le_pow_left₀ hq0 hcon 2
    linarith
  have hqh : 0 < q - h := by linarith
  have h2 : a ^ 2 / 16 ≤ q - h := by
    linarith [mul_nonneg hqh.le (show 0 ≤ 2 - (q + h) by linarith)]
  refine ⟨hlt, ?_⟩
  have h3 : q ^ (m - 1) ≤ 0.0189 := by
    have e : m - 1 = m - 2 + 1 := by omega
    rw [e, pow_succ]
    calc q ^ (m - 2) * q ≤ q ^ (m - 2) * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ ≤ Real.exp (-((m - 2) * δ / 2)) := by rw [mul_one]; exact large_pow_le hm hq0 hq1 hq
      _ ≤ Real.exp (-4) := by rw [Real.exp_le_exp]; linarith
      _ ≤ _ := exp_neg_four_le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hmk : (m : ℝ) ≤ 1.007 * (m - 1) := by linarith
  calc a ^ 2 * m * q ^ (m - 1) ≤ a ^ 2 * (1.007 * (m - 1)) * 0.0189 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmk ha2.le) h3 (by positivity) (by positivity)
    _ ≤ 0.16 * (2 * (m - 1) * (a ^ 2 / 16)) := by linarith [mul_pos ha2 hm1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
        (by norm_num)

/-- The constant of the variance term is at most `1/2` for large `m`. -/
private theorem large_constant {m : ℕ} (hm : 300 ≤ m) {a δ h q : ℝ} (ha0 : 0 < a)
    (hy : 8 ≤ (m - 2) * δ) (hδ0 : 0 < δ) (hh0 : 0 ≤ h) (hh1 : h < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : h ^ 2 = 1 - δ / 2 - a ^ 2 / 4) (hq : q ^ 2 = 1 - δ) :
    a ^ 2 * m * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m)) +
        (h ^ (m - 2) / 6 + 5 * q ^ (m - 2) / 24)) ≤ 1 / 2 ∨
      h < q ∧ a ^ 2 * m * (1 / (4 * (1 - h) ^ 2 * ((m - 1) * m)) +
        q ^ (m - 1) / (2 * (m - 1) * (q - h))) ≤ 1 / 2 := by
  have main := large_first_half (by exact_mod_cast hm) ha0 hy hδ0 hh1 hh
  rcases le_or_gt (a ^ 2) (4 * δ) with hc | hc
  · left
    have t1 := large_second_half_left hm ha0 hy hh0 hh1.le hh
    have t2 := large_second_half_right hm hy hδ0 hq0 hq1 hq hc
    rw [mul_add, mul_add]
    linarith
  · right
    obtain ⟨hlt, t⟩ := large_second_half_of_lt hm ha0 hy hh hq0 hq1 hq hc
    refine ⟨hlt, ?_⟩
    rw [mul_add]
    linarith

section
open Real

/-- The number `D = 2 a x - a ^ 2` lies in `[0, 1]`, and the exponential form of the polar
inequality. -/
private theorem large_facts {m : ℕ} {a x r : ℝ} (H : PolarData m a x r) :
    0 ≤ 2 * a * x - a ^ 2 ∧ 2 * a * x - a ^ 2 ≤ 1 ∧
      (m + 1) * (1 - a) + a ^ (m + 1) ≤
        exp ((m + 1) * (1 - a ^ 2) * (2 * a * x - a ^ 2) / 2) := by
  obtain ⟨hm, ha, ha', hx, hr1, hsq, hpol⟩ := H
  have hb : 0 < 1 - a ^ 2 := by nlinarith
  have h1 : 0 ≤ 2 * a * x - a ^ 2 := by
    have : 0 ≤ (1 - a ^ 2) * (2 * a * x - a ^ 2) := by nlinarith
    exact nonneg_of_mul_nonneg_right this hb
  have h2 : 2 * a * x - a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - a)]
  refine ⟨h1, h2, ?_⟩
  generalize 2 * a * x - a ^ 2 = D at *
  have h3 : r ≤ exp ((1 - a ^ 2) * D / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    calc r ^ 2 ≤ 1 + (1 - a ^ 2) * D := hsq
      _ ≤ exp ((1 - a ^ 2) * D) := by linarith [add_one_le_exp ((1 - a ^ 2) * D)]
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h4 : r ^ (m + 1) ≤ exp ((m + 1) * (1 - a ^ 2) * D / 2) := by
    calc _ ≤ exp ((1 - a ^ 2) * D / 2) ^ (m + 1) := pow_le_pow_left₀ (by linarith) h3 _
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h5 : (m + 1 : ℝ) * (1 - a) ≤ (m + 1) * (r - a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- `ScalarBound` for large `m`, from `10 ≤ m D` with `D = 2 a x - a ^ 2` and a bound of the
boundary term. -/
private theorem bound_of_large {m : ℕ} (hm : 300 ≤ m) {a x r : ℝ} (H : PolarData m a x r)
    (h10 : 10 ≤ m * (2 * a * x - a ^ 2))
    (hP : exp (-((m + 1) * (2 * a * x - a ^ 2) / 2)) < x * (1 - a) ∨
      ∃ p : ℝ, 0 ≤ p ∧ p ^ 2 = 1 - (2 * a * x - a ^ 2) ∧ p ^ (m + 1) < x * (1 - a)) :
    ScalarBound m a x := by
  obtain ⟨hD0, hD1, -⟩ := large_facts H
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have ha := H.a0
  have ha' := H.a1
  have hm2 : (0 : ℝ) < m - 2 := by linarith
  have hDa : 2 * a * x - a ^ 2 ≤ 2 * a - a ^ 2 := by nlinarith [H.x1]
  have ha1 : 2 * a - a ^ 2 ≤ 1 := by linarith [sq_nonneg (1 - a)]
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha'.le
  set D := 2 * a * x - a ^ 2 with hD
  set δ := (m * D - 2 * (2 * a - a ^ 2)) / (m - 2) with hδ
  have hkδ : (m - 2) * δ = m * D - 2 * (2 * a - a ^ 2) := by rw [hδ]; field_simp
  have hy : 8 ≤ (m - 2) * δ := by rw [hkδ]; linarith
  have hδ0 : 0 < δ := by
    by_contra hcon
    push Not at hcon
    linarith [mul_nonpos_of_nonneg_of_nonpos hm2.le hcon]
  have hδD : δ ≤ D := by
    refine le_of_mul_le_mul_left ?_ hm2
    rw [hkδ]; linarith
  have hrad : 0 ≤ 1 - δ / 2 - a ^ 2 / 4 := by linarith
  have hrad' : 0 ≤ 1 - δ := by linarith
  have hh := sq_sqrt hrad
  have hq := sq_sqrt hrad'
  set h := √(1 - δ / 2 - a ^ 2 / 4)
  set q := √(1 - δ)
  have hh0 : 0 ≤ h := sqrt_nonneg _
  have hq0 : 0 ≤ q := sqrt_nonneg _
  have hh1 : h < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [hh]; linarith [sq_nonneg a]
  have hq1 : q ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [hq]; linarith
  have hp : ∃ p : ℝ, 0 ≤ p ∧ p ^ 2 = 1 - D ∧ p ^ (m + 1) < x * (1 - a) := by
    rcases hP with hP | hP
    · have hr : 0 ≤ 1 - D := by linarith
      refine ⟨√(1 - D), sqrt_nonneg _, sq_sqrt hr, lt_of_le_of_lt ?_ hP⟩
      have hs1 : √(1 - D) ≤ 1 := by
        refine le_of_sq_le_sq ?_ zero_le_one
        rw [sq_sqrt hr]; linarith
      refine (pow_le_exp_neg (sqrt_nonneg _) (sq_sqrt hr).le hs1 (m + 1)).trans (le_of_eq ?_)
      congr 1; push_cast; ring
    · exact hP
  obtain ⟨p, hp0, hp1, hp2⟩ := hp
  refine ⟨h, q, p, hh0, hh1, hq0, hp0, ?_, ?_, ?_, hp2,
    large_constant hm ha hy hδ0 hh0 hh1 hq0 hq1 hh hq⟩
  · rw [hh]
    have : m * D = 2 * a * (m * x) - m * a ^ 2 := by rw [hD]; ring
    linarith
  · rw [hq]
    have : m * D = 2 * a * (m * x) - m * a ^ 2 := by rw [hD]; ring
    linarith
  · rw [hp1, hD]; linarith

end

section
open Real

/-- If `0 < a` and `0 ≤ 2 a x - a ^ 2`, then `a / 2 ≤ x`. -/
private theorem half_le_of_nonneg {a x : ℝ} (ha : 0 < a) (hD : 0 ≤ 2 * a * x - a ^ 2) : a / 2 ≤ x :=
    by
  have : a * (a / 2) ≤ a * x := by linarith
  exact le_of_mul_le_mul_left this ha

/-- `ScalarBound` for large `m` when `(m - 1) (1 - a) ≤ 3 / 5`. -/
private theorem region_near {m : ℕ} (hm : 300 ≤ m) {a x r : ℝ} (H : PolarData m a x r)
    (h : (m - 1) * (1 - a) ≤ 3 / 5) : ScalarBound m a x := by
  obtain ⟨hD0, hD1, -⟩ := large_facts H
  have hn := le_of_near H
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have he : 0 < 1 - a := by linarith [H.a1]
  have hx := half_le_of_nonneg H.a0 hD0
  have ha9 : 0.98 ≤ a := by nlinarith
  refine bound_of_large hm H (by nlinarith) (Or.inr ?_)
  generalize 2 * a * x - a ^ 2 = D at *
  have hr : 0 ≤ 1 - D := by linarith
  refine ⟨√(1 - D), sqrt_nonneg _, sq_sqrt hr, ?_⟩
  have hs1 : √(1 - D) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [sq_sqrt hr]; linarith
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h1 : √(1 - D) ^ (m - 1) ≤ exp (-((m - 1) / 5)) := by
    refine (pow_le_exp_neg (sqrt_nonneg _) (sq_sqrt hr).le hs1 (m - 1)).trans ?_
    rw [exp_le_exp, hm1]
    nlinarith
  have h2 : (m - 1) * exp (-((m - 1) / 5) : ℝ) ≤ 0.2 := by
    have h3 := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ (m - 1) / 5 by linarith)
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    nlinarith
  have e : m + 1 = 2 + (m - 1) := by omega
  rw [e, pow_add, sq_sqrt hr]
  calc (1 - D) * √(1 - D) ^ (m - 1) ≤ ((m - 1) * (1 - a)) * exp (-((m - 1) / 5)) :=
        mul_le_mul (by linarith) h1 (by positivity) (mul_nonneg (by linarith) he.le)
    _ = ((m - 1) * exp (-((m - 1) / 5))) * (1 - a) := by ring
    _ < x * (1 - a) := mul_lt_mul_of_pos_right (by linarith) he

/-- With `t = (m + 1) (1 - a)` and `D = 2 a x - a ^ 2`, `t + a ^ (m + 1) ≤ exp (t D)`. -/
private theorem exp_t_ge {m : ℕ} {a x r : ℝ} (H : PolarData m a x r) :
    (m + 1) * (1 - a) + a ^ (m + 1) ≤ exp ((m + 1) * (1 - a) * (2 * a * x - a ^ 2)) := by
  obtain ⟨hD0, hD1, h⟩ := large_facts H
  refine h.trans (exp_le_exp.2 ?_)
  have he : 0 < 1 - a := by linarith [H.a1]
  have : 0 ≤ (m + 1 : ℝ) * (1 - a) ^ 2 * (2 * a * x - a ^ 2) := by positivity
  have e : (m + 1 : ℝ) * (1 - a) * (2 * a * x - a ^ 2) -
      (m + 1) * (1 - a ^ 2) * (2 * a * x - a ^ 2) / 2 =
      (m + 1) * (1 - a) ^ 2 * (2 * a * x - a ^ 2) / 2 := by ring
  linarith

/-- The bound of the boundary term from `2 c ≤ n e D`. -/
private theorem boundary_lt_of_mid {n e D c z0 x : ℝ} (he : 0 < e) (hz0 : 1 ≤ z0)
    (hc : 2 * c ≤ n * e * D) (h1 : z0 * e ≤ c) (h2 : exp (-z0) * z0 < c * x) :
    exp (-(n * D / 2)) < x * e := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) h1
  have h3 : z0 ≤ c / e := by rwa [le_div_iff₀ he]
  have h4 : c / e ≤ n * D / 2 := by rw [div_le_iff₀ he]; linarith
  calc exp (-(n * D / 2)) ≤ exp (-(c / e)) := exp_le_exp.2 (by linarith)
    _ ≤ exp (-z0) * (z0 / (c / e)) := exp_neg_le hz0 h3
    _ = exp (-z0) * z0 / c * e := by field_simp
    _ < x * e := by
        refine mul_lt_mul_of_pos_right ?_ he
        rw [div_lt_iff₀ hc0]; linarith

/-- A numerical lower bound for `exp (-0.6)`. -/
private theorem exp_six_tenths : 0.54 ≤ exp (-0.6) := by
  have h1 : exp 0.6 ≤ 1.85 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← exp_nat_mul]
    have : exp ((5 : ℕ) * 0.6) = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3
      _ ≤ _ := by norm_num
  rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
  exact h1.trans (by norm_num)

/-- `ScalarBound` for large `m` when `3 / 5 ≤ (m + 1) (1 - a) ≤ 2`. -/
private theorem region_mid1 {m : ℕ} (hm : 300 ≤ m) {a x r : ℝ} (H : PolarData m a x r)
    (h : 3 / 5 ≤ (m + 1) * (1 - a)) (h2 : (m + 1) * (1 - a) ≤ 2) : ScalarBound m a x := by
  obtain ⟨hD0, hD1, -⟩ := large_facts H
  have hE := exp_t_ge H
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have he : 0 < 1 - a := by linarith [H.a1]
  have ha0 := H.a0
  have hx := half_le_of_nonneg H.a0 hD0
  have he2 : 1 - a ≤ 0.00665 := by nlinarith
  generalize hDD : 2 * a * x - a ^ 2 = D at *
  have hG : 1.13 ≤ (m + 1) * (1 - a) + a ^ (m + 1) := by
    have hA : exp (-(1.007 * ((m + 1) * (1 - a)))) ≤ a ^ (m + 1) := by
      have h3 : exp (-(1.007 * (1 - a))) ≤ a := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) ha0]
        refine le_trans ?_ (add_one_le_exp _)
        rw [inv_le_iff_one_le_mul₀ ha0]
        nlinarith
      calc _ = exp (-(1.007 * (1 - a))) ^ (m + 1) := by
            rw [← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h3 _
    generalize (m + 1 : ℝ) * (1 - a) = t at *
    rcases le_total 1.2 t with h4 | h4
    · have : 0 < a ^ (m + 1) := by positivity
      linarith
    · have h5 : 0.54 * (1.6 - 1.007 * t) ≤ exp (-(1.007 * t)) := by
        have h6 : exp (-(1.007 * t)) = exp (-0.6) * exp (0.6 - 1.007 * t) := by
          rw [← exp_add]; congr 1; ring
        rw [h6]
        exact mul_le_mul exp_six_tenths (by linarith [add_one_le_exp (0.6 - 1.007 * t)])
          (by linarith) (exp_pos _).le
      linarith
  have htD : 0.115 ≤ (m + 1) * (1 - a) * D := by
    have h3 := add_one_le_exp (-((m + 1) * (1 - a) * D))
    have h4 : exp (-((m + 1) * (1 - a) * D)) ≤ 1 / 1.13 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num at hG hE ⊢
      linarith
    norm_num at h4 ⊢
    linarith
  have hD5 : 0.0575 ≤ D := by nlinarith
  refine bound_of_large hm H (by rw [hDD]; nlinarith) (Or.inl ?_)
  rw [hDD]
  have e8 := exp_neg_nat 8
  norm_num at e8
  refine boundary_lt_of_mid (c := 0.0575) (z0 := 8) he (by norm_num) (by linarith) (by linarith) ?_
  linarith

/-- `ScalarBound` for large `m` when `2 ≤ (m + 1) (1 - a)` and `1 - a ≤ 1 / 10`. -/
private theorem region_mid2 {m : ℕ} (hm : 300 ≤ m) {a x r : ℝ} (H : PolarData m a x r)
    (h : 2 ≤ (m + 1) * (1 - a)) (h2 : 1 - a ≤ 1 / 10) : ScalarBound m a x := by
  obtain ⟨hD0, hD1, -⟩ := large_facts H
  have hE := exp_t_ge H
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have he : 0 < 1 - a := by linarith [H.a1]
  have ha0 := H.a0
  have hx := half_le_of_nonneg H.a0 hD0
  generalize hDD : 2 * a * x - a ^ 2 = D at *
  have hA : 0 < a ^ (m + 1) := by positivity
  have hE' : (m + 1) * (1 - a) ≤ exp ((m + 1) * (1 - a) * D) := by linarith
  have l2 := log_two_gt_d9
  have h3 : 0.69 ≤ (m + 1) * (1 - a) * D := by
    have : log 2 ≤ (m + 1) * (1 - a) * D := by
      rw [log_le_iff_le_exp (by norm_num)]; linarith
    linarith
  have h10 : 10 ≤ m * D := by
    rcases le_total ((m + 1) * (1 - a)) 4 with h4 | h4
    · have : 0.17 ≤ D := by nlinarith
      nlinarith
    · have h5 : 1.38 ≤ (m + 1) * (1 - a) * D := by
        have h6 : log 4 ≤ (m + 1) * (1 - a) * D := by
          rw [log_le_iff_le_exp (by norm_num)]; linarith
        have h7 : log 4 = 2 * log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
        linarith
      have h8 : (m + 1) * (1 - a) * D ≤ 1 / 10 * ((m + 1) * D) := by
        have : 0 ≤ (m + 1) * D := by positivity
        calc _ = (1 - a) * ((m + 1) * D) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 this
      linarith
  refine bound_of_large hm H (by rw [hDD]; exact h10) (Or.inl ?_)
  rw [hDD]
  have e3 := exp_neg_nat 3
  norm_num at e3
  refine boundary_lt_of_mid (c := 0.345) (z0 := 3) he (by norm_num) (by linarith) (by linarith) ?_
  linarith

/-- A rational upper bound for `exp n`. -/
private theorem exp_upper (n : ℕ) : exp n ≤ 2.7182818286 ^ n := by
  calc exp n = exp 1 ^ n := by rw [← exp_nat_mul]; simp
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le n

/-- The bound `10 ≤ m D` for large `m` when `1 / 10 ≤ 1 - a`. -/
private theorem region_far10 {m : ℕ} (hm : 300 ≤ m) {a D : ℝ} (ha0 : 0 < a)
    (h2 : 1 / 10 ≤ 1 - a) (hE : (m + 1) * (1 - a) ≤ exp ((m + 1) * (1 - a ^ 2) * D / 2)) :
    10 ≤ m * D := by
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra hcon
  push Not at hcon
  have h1 : (m + 1) * D / 2 ≤ 5.017 := by nlinarith
  have hb : 0 ≤ 1 - a ^ 2 := by nlinarith
  have key : ∀ u v : ℝ, 1 - a ^ 2 ≤ u → 5.017 * u ≤ v → (m + 1) * (1 - a) ≤ exp v := by
    intro u v hu hv
    refine hE.trans (exp_le_exp.2 ?_)
    calc _ = (1 - a ^ 2) * ((m + 1) * D / 2) := by ring
      _ ≤ (1 - a ^ 2) * 5.017 := mul_le_mul_of_nonneg_left h1 hb
      _ ≤ _ := by linarith
  have low : ∀ u : ℝ, u ≤ 1 - a → 301 * u ≤ (m + 1) * (1 - a) := by
    intro u hu; nlinarith
  rcases le_total (1 - a) (3 / 10) with h3 | h3
  · have := key 0.51 (3 : ℕ) (by nlinarith) (by norm_num)
    have h4 := exp_upper 3
    have := low _ h2
    norm_num at *
    linarith
  rcases le_total (1 - a) (1 / 2) with h5 | h5
  · have := key 0.75 (4 : ℕ) (by nlinarith) (by norm_num)
    have h4 := exp_upper 4
    have := low _ h3
    norm_num at *
    linarith
  rcases le_total (1 - a) (3 / 5) with h6 | h6
  · have := key 0.84 (5 : ℕ) (by nlinarith) (by norm_num)
    have h4 := exp_upper 5
    have := low _ h5
    norm_num at *
    linarith
  · have h7 := key 1 5.017 (by linarith [sq_nonneg a]) (by norm_num)
    have h4 := exp_upper 5
    have h8 := low _ h6
    have h9 : exp 5.017 ≤ exp (5 : ℕ) * 1.02 := by
      have e : exp 5.017 = exp (5 : ℕ) * exp 0.017 := by rw [← exp_add]; norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have h10 := add_one_le_exp (-0.017 : ℝ)
      have h11 : exp 0.017 = (exp (-0.017))⁻¹ := by rw [← exp_neg]; norm_num
      rw [h11, inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num at h10 ⊢
      linarith
    norm_num at *
    linarith

/-- `ScalarBound` for large `m` when `1 / 10 ≤ 1 - a`. -/
private theorem region_far {m : ℕ} (hm : 300 ≤ m) {a x r : ℝ} (H : PolarData m a x r)
    (h2 : 1 / 10 ≤ 1 - a) : ScalarBound m a x := by
  obtain ⟨hD0, hD1, hE⟩ := large_facts H
  have hmR : (300 : ℝ) ≤ m := by exact_mod_cast hm
  have ha0 := H.a0
  have hx := half_le_of_nonneg H.a0 hD0
  have hxD : 2 * a * x - a ^ 2 ≤ x ^ 2 := by linarith [sq_nonneg (x - a)]
  generalize hDD : 2 * a * x - a ^ 2 = D at *
  have hA : 0 < a ^ (m + 1) := by positivity
  have hE' : (m + 1) * (1 - a) ≤ exp ((m + 1) * (1 - a ^ 2) * D / 2) := by linarith
  have h10 := region_far10 hm ha0 h2 hE'
  refine bound_of_large hm H (by rw [hDD]; exact h10) (Or.inl ?_)
  rw [hDD]
  have hE2 : (m + 1) * (1 - a) ≤ exp ((m + 1) * D / 2) := by
    refine hE'.trans (exp_le_exp.2 ?_)
    have : 0 ≤ (m + 1) * D * a ^ 2 := by positivity
    linarith
  have hy : 10 ≤ (m + 1) * D := by linarith
  have h5 : exp (-((m + 1) * D / 2)) ≤ 0.0071 := by
    have e5 := exp_neg_nat 5
    refine (exp_le_exp.2 (show -((m + 1) * D / 2) ≤ -(5 : ℕ) by push_cast; linarith)).trans ?_
    norm_num at e5 ⊢
    linarith
  have hEpos := exp_pos (-((m + 1) * D / 2))
  have h6 : exp (-((m + 1) * D / 2)) * ((m + 1) * (1 - a)) ≤ 1 := by
    calc _ ≤ exp (-((m + 1) * D / 2)) * exp ((m + 1) * D / 2) :=
          mul_le_mul_of_nonneg_left hE2 hEpos.le
      _ = 1 := by rw [← exp_add]; simp
  generalize exp (-((m + 1) * D / 2)) = E at *
  by_contra hcon
  push Not at hcon
  have he : 0 < 1 - a := by linarith
  have h7 : (x * (1 - a)) ^ 2 ≤ E ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) he.le) hcon 2
  have h8 : D * (1 - a) ^ 2 ≤ E ^ 2 := by
    refine le_trans ?_ h7
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hxD (sq_nonneg _)
  have h9 : (m + 1) * D * (1 - a) ^ 3 ≤ E := by
    calc _ = D * (1 - a) ^ 2 * ((m + 1) * (1 - a)) := by ring
      _ ≤ E ^ 2 * ((m + 1) * (1 - a)) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = E * (E * ((m + 1) * (1 - a))) := by ring
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left h6 hEpos.le
      _ = E := mul_one E
  have h11 : (1 / 10 : ℝ) ^ 3 ≤ (1 - a) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  have h12 : 10 * (1 / 10 : ℝ) ^ 3 ≤ (m + 1) * D * (1 - a) ^ 3 :=
    mul_le_mul hy h11 (by norm_num) (by linarith)
  norm_num at h12
  linarith

/-- `ScalarBound` for all `300 ≤ m`. -/
private theorem large_all {m : ℕ} (hm : 300 ≤ m) {a x r : ℝ} (H : PolarData m a x r) : ScalarBound m
    a x := by
  have he : 0 < 1 - a := by linarith [H.a1]
  rcases le_total ((m - 1) * (1 - a)) (3 / 5) with h | h
  · exact region_near hm H h
  rcases le_total (1 - a) (1 / 10) with h2 | h2
  · rcases le_total ((m + 1) * (1 - a)) 2 with h3 | h3
    · exact region_mid1 hm H (by linarith) h3
    · exact region_mid2 hm H h3 h2
  · exact region_far hm H h2

end

/-- `ScalarBound` for all `5 ≤ m`: the kernel checks for `m < 300`, the analytic estimates above. -/
private theorem scalar_all {m : ℕ} {a x r : ℝ} (H : PolarData m a x r) : ScalarBound m a x := by
  have hm := H.hm
  rcases le_or_gt 300 m with h | h
  · exact large_all h H
  refine degreeOK_sound ?_ H
  have key : ∀ s n : ℕ, (List.range n).all (fun k ↦ degreeOK (k + s)) = true → s ≤ m → m < s + n →
      degreeOK m = true := by
    intro s n h1 h2 h3
    have := List.all_eq_true.1 h1 (m - s) (List.mem_range.2 (by omega))
    rwa [Nat.sub_add_cancel h2] at this
  rcases lt_or_ge m 19 with h0 | h0
  · exact key _ _ degrees_ok_0 (by omega) (by omega)
  rcases lt_or_ge m 35 with h1 | h1
  · exact key _ _ degrees_ok_1 (by omega) (by omega)
  rcases lt_or_ge m 65 with h2 | h2
  · exact key _ _ degrees_ok_2 (by omega) (by omega)
  rcases lt_or_ge m 100 with h3 | h3
  · exact key _ _ degrees_ok_3 (by omega) (by omega)
  rcases lt_or_ge m 135 with h4 | h4
  · exact key _ _ degrees_ok_4 (by omega) (by omega)
  rcases lt_or_ge m 167 with h5 | h5
  · exact key _ _ degrees_ok_5 (by omega) (by omega)
  rcases lt_or_ge m 197 with h6 | h6
  · exact key _ _ degrees_ok_6 (by omega) (by omega)
  rcases lt_or_ge m 224 with h7 | h7
  · exact key _ _ degrees_ok_7 (by omega) (by omega)
  rcases lt_or_ge m 250 with h8 | h8
  · exact key _ _ degrees_ok_8 (by omega) (by omega)
  rcases lt_or_ge m 276 with h9 | h9
  · exact key _ _ degrees_ok_9 (by omega) (by omega)
  exact key _ _ degrees_ok_10 (by omega) (by omega)

/-- For `1 ≤ m ≤ 4`, that is in degrees two to five, the polar inequality alone is contradictory. -/
private theorem false_of_small {m : ℕ} (hm0 : 1 ≤ m) (hm : m ≤ 4) {a x r : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1)
    (hx : x ≤ 1) (har : a < r) (hsq : r ^ 2 ≤ a ^ 2 + 2 * a * (1 - a ^ 2) * x + (1 - a ^ 2) ^ 2)
    (hpol : (m + 1) * (r - a) ≤ r ^ (m + 1) - a ^ (m + 1)) : False := by
  obtain ⟨e, rfl⟩ : ∃ e, a = 1 - e := ⟨1 - a, by ring⟩
  have he0 : 0 < e := by linarith
  have he1 : e < 1 := by linarith
  have hb : 0 ≤ 1 - (1 - e) ^ 2 := by nlinarith
  have hr : r ≤ 1 + e - e ^ 2 := by
    refine le_of_sq_le_sq ?_ (by nlinarith)
    have : (1 - e) * (1 - (1 - e) ^ 2) * x ≤ (1 - e) * (1 - (1 - e) ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg ha0.le hb)
    linarith [show (1 + e - e ^ 2) ^ 2 = (1 - e) ^ 2 + 2 * ((1 - e) * (1 - (1 - e) ^ 2) * 1) +
      (1 - (1 - e) ^ 2) ^ 2 by ring]
  have hr0 : 0 < r := by linarith
  have hd : 0 < r - (1 - e) := by linarith
  set R := 1 + e - e ^ 2 with hR
  have h2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0.le hr 2
  have h3 : r ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hr0.le hr 3
  have h4 : r ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ hr0.le hr 4
  have key : ∀ s : ℝ, s < m + 1 → r ^ (m + 1) - (1 - e) ^ (m + 1) = (r - (1 - e)) * s → False := by
    intro s hs h
    rw [h] at hpol
    nlinarith
  have p2 : 0 < e ^ 2 := by positivity
  have p3 : 0 < e ^ 3 := by positivity
  interval_cases m
  · refine key (r + (1 - e)) ?_ (by push_cast; ring)
    push_cast; nlinarith
  · refine key (r ^ 2 + r * (1 - e) + (1 - e) ^ 2) ?_ (by push_cast; ring)
    have h1 : r * (1 - e) ≤ R * (1 - e) := mul_le_mul_of_nonneg_right hr ha0.le
    have : R ^ 2 + R * (1 - e) + (1 - e) ^ 2 = 3 - e ^ 2 * (2 + e - e ^ 2) := by rw [hR]; ring
    have : 0 < e ^ 2 * (2 + e - e ^ 2) := mul_pos p2 (by nlinarith)
    push_cast; linarith
  · refine key (r ^ 3 + r ^ 2 * (1 - e) + r * (1 - e) ^ 2 + (1 - e) ^ 3) ?_ (by push_cast; ring)
    have h1 : r * (1 - e) ^ 2 ≤ R * (1 - e) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)
    have h1' : r ^ 2 * (1 - e) ≤ R ^ 2 * (1 - e) := mul_le_mul_of_nonneg_right h2 ha0.le
    have : R ^ 3 + R ^ 2 * (1 - e) + R * (1 - e) ^ 2 + (1 - e) ^ 3 =
        4 - e ^ 2 * (2 + 4 * e - 2 * e ^ 2 - 2 * e ^ 3 + e ^ 4) := by rw [hR]; ring
    have : 0 < e ^ 2 * (2 + 4 * e - 2 * e ^ 2 - 2 * e ^ 3 + e ^ 4) := by
      refine mul_pos p2 ?_
      have : e ^ 3 ≤ e := by nlinarith [mul_pos he0 he0]
      nlinarith [mul_pos he0 he0, sq_nonneg (e ^ 2)]
    push_cast; linarith
  · refine key (r ^ 4 + r ^ 3 * (1 - e) + r ^ 2 * (1 - e) ^ 2 + r * (1 - e) ^ 3 + (1 - e) ^ 4) ?_
      (by push_cast; ring)
    have h1 : r * (1 - e) ^ 3 ≤ R * (1 - e) ^ 3 := mul_le_mul_of_nonneg_right hr (by positivity)
    have h1' : r ^ 2 * (1 - e) ^ 2 ≤ R ^ 2 * (1 - e) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h1'' : r ^ 3 * (1 - e) ≤ R ^ 3 * (1 - e) := mul_le_mul_of_nonneg_right h3 ha0.le
    have : R ^ 4 + R ^ 3 * (1 - e) + R ^ 2 * (1 - e) ^ 2 + R * (1 - e) ^ 3 + (1 - e) ^ 4 =
        5 - e ^ 3 * (10 - e - 8 * e ^ 2 + e ^ 3 + 3 * e ^ 4 - e ^ 5) := by rw [hR]; ring
    have : 0 < e ^ 3 * (10 - e - 8 * e ^ 2 + e ^ 3 + 3 * e ^ 4 - e ^ 5) := by
      refine mul_pos p3 ?_
      have q2 : e ^ 2 < 1 := pow_lt_one₀ he0.le he1 (by norm_num)
      have q5 : e ^ 5 < 1 := pow_lt_one₀ he0.le he1 (by norm_num)
      have : 0 < e ^ 4 := by positivity
      linarith
    push_cast; linarith

/-- For `2 ≤ n` and `0 ≤ x < y < 1`, `y ^ n - x ^ n < n (y - x)`. -/
private theorem pow_sub_pow_lt {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y < 1) :
    y ^ n - x ^ n < n * (y - x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : y ^ k - x ^ k ≤ k * (y - x) := by
    clear hn hk
    induction k with
    | zero => simp
    | succ n ih =>
      have h1 : y ^ n ≤ 1 := pow_le_one₀ (hx.trans hxy.le) hy.le
      have h2 : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy.le n
      rw [pow_succ, pow_succ]; push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hxy.le) (sub_nonneg.2 (h2.trans h1)),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy.le)]
  have h2 : x ^ k ≤ 1 := pow_le_one₀ hx (hxy.trans hy).le
  have h3 : 0 < k * (y - x) := mul_pos hk (sub_pos.2 hxy)
  rw [pow_succ, pow_succ]; push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 (hx.trans hxy.le), mul_lt_mul_of_pos_right hy h3,
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hxy.le)]

section
open Polynomial Finset

/-- The origin and polar inequalities. Let `f` have degree `m + 1 ≥ 2` and all its zeros in the
closed unit disk, let `lam` be a zero with `‖lam‖ < 1`, and suppose that every critical point is at
distance more than one from `lam`. Then `lam ≠ 0`, and the numbers `γ i = (lam / ‖lam‖) / (lam - ζ
i)`, for `ζ i` the critical points, have norm at most one and satisfy the two integral
inequalities. -/
private theorem origin_polar (f : ℂ[X]) {m : ℕ} (hm : 1 ≤ m) (hf : f.natDegree = m + 1)
    (hroots : ∀ z, f.eval z = 0 → ‖z‖ ≤ 1) (lam : ℂ) (hlam : f.eval lam = 0) (h1 : ‖lam‖ < 1)
    (hcrit : ∀ c, f.derivative.eval c = 0 → 1 < ‖c - lam‖) :
    0 < ‖lam‖ ∧ ∃ γ : Fin m → ℂ, (∀ i, ‖γ i‖ ≤ 1) ∧
      (m + 1) * ‖∫ s in (0 : ℝ)..1, ∏ i, (1 - (s : ℂ) * (‖lam‖ : ℝ) * γ i)‖ ≤ 1 ∧
      1 ≤ ‖∫ s in (0 : ℝ)..1, ∏ i, (((‖lam‖ : ℝ) : ℂ) + s * (1 - ‖lam‖ ^ 2 : ℝ) * γ i)‖ := by
  obtain ⟨L, z, ζ, hL, hz, hζ, hfe, hde⟩ := exists_factorizations f m hf lam hlam
  have hz1 : ∀ i, ‖z i‖ ≤ 1 := fun i ↦ hroots _ (hz i)
  set p : Fin m → ℂ := fun i ↦ lam - ζ i with hp
  have hp1 : ∀ i, 1 < ‖p i‖ := fun i ↦ by
    rw [hp]; simp only; rw [norm_sub_rev]; exact hcrit _ (hζ i)
  have hp0 : ∀ i, p i ≠ 0 := fun i ↦ norm_pos_iff.1 (by linarith [hp1 i])
  have hP1 : 1 ≤ ‖∏ i, p i‖ := by
    rw [norm_prod]
    calc (1 : ℝ) = ∏ _i : Fin m, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ (hp1 i).le
  have hn0 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hnn : ‖(m : ℂ) + 1‖ = m + 1 := by exact_mod_cast Complex.norm_natCast (m + 1)
  -- the derivative at `lam`
  have hder : ∏ i, (lam - z i) = (m + 1) * ∏ i, p i := by
    have d1 := f.hasDerivAt lam
    have d2 : HasDerivAt (fun w ↦ f.eval w) (L * ∏ i, (lam - z i)) lam := by
      have hg : HasDerivAt (fun w : ℂ ↦ ∏ i, (w - z i)) _ lam :=
        HasDerivAt.fun_finsetProd fun i _ ↦ (hasDerivAt_id' lam).sub_const (z i)
      have := (((hasDerivAt_id' lam).sub_const lam).mul hg).const_mul L
      simp only [sub_self, zero_mul, add_zero, one_mul] at this
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ hfe w)
    have := d1.unique d2
    rw [hde] at this
    exact (mul_left_cancel₀ hL (by rw [← this]; ring)).symm
  -- the integral representation of the quotient
  have hint : ∀ w, w ≠ lam → ∏ i, (w - z i) =
      (m + 1) * ∫ t in (0 : ℝ)..1, ∏ i, (p i + t * (w - lam)) := by
    intro w hw
    have h2 := eval_eq_integral f lam w hlam
    simp only [hfe w, hde] at h2
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : (w - lam) * L ≠ 0 := mul_ne_zero (sub_ne_zero.2 hw) hL
    refine mul_left_cancel₀ h3 ?_
    have e : ∀ t : ℝ, ∏ i, (lam + t * (w - lam) - ζ i) = ∏ i, (p i + t * (w - lam)) := fun t ↦
      prod_congr rfl fun i _ ↦ by rw [hp]; ring
    simp only [e] at h2
    linear_combination h2
  have hz0 : ‖∏ i, (0 - z i)‖ ≤ 1 := by
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    simpa using hz1 i
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [hder, norm_mul, hnn] at hz0
    nlinarith
  have ha : 0 < ‖lam‖ := norm_pos_iff.2 hlam0
  refine ⟨ha, ?_⟩
  set a := ‖lam‖ with ha'
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hconj : (starRingEnd ℂ) lam * lam = (a : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  set μ := (starRingEnd ℂ) lam with hμ
  have hμa : ‖μ‖ = a := by rw [hμ, RCLike.norm_conj]
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (by rw [hμa]; exact ha)
  set γ : Fin m → ℂ := fun i ↦ lam / a / p i with hγ
  have hγp : ∀ i, a * γ i * p i = lam := fun i ↦ by
    have := hp0 i
    rw [hγ]; field_simp
  refine ⟨γ, fun i ↦ ?_, ?_, ?_⟩
  · rw [hγ]; simp only
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, ← ha', div_self ha.ne',
      div_le_one (by linarith [hp1 i])]
    exact (hp1 i).le
  · rw [hint 0 (Ne.symm hlam0)] at hz0
    have e : ∀ t : ℝ, ∏ i, (p i + t * (0 - lam)) =
        (∏ i, p i) * ∏ i, (1 - (t : ℂ) * a * γ i) := fun t ↦ by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by linear_combination (t : ℂ) * hγp i
    simp only [e] at hz0
    rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, hnn] at hz0
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hz0
    exact le_mul_of_one_le_left (norm_nonneg _) hP1
  · have hwl : μ⁻¹ ≠ lam := by
      intro h
      have h2 : ‖μ⁻¹‖ = a := by rw [h]
      rw [norm_inv, hμa] at h2
      have : 1 < a⁻¹ := (one_lt_inv₀ ha).2 h1
      linarith
    have h3 := hint μ⁻¹ hwl
    have h4 : ∏ i, (1 - μ * z i) = μ ^ m * ∏ i, (μ⁻¹ - z i) := by
      have : μ ^ m = ∏ _i : Fin m, μ := by simp
      rw [this, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by field_simp
    have e : ∀ t : ℝ, μ ^ m * ∏ i, (p i + t * (μ⁻¹ - lam)) =
        (∏ i, p i) * (μ / a) ^ m * ∏ i, ((a : ℂ) + t * (1 - a ^ 2 : ℝ) * γ i) := fun t ↦ by
      have h5 : ∀ u : ℂ, u ^ m = ∏ _i : Fin m, u := fun u ↦ by simp
      rw [h5 μ, h5 (μ / a), ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      have h6 : p i * γ i = lam / a := by
        have := hp0 i
        rw [hγ]; field_simp
      have h7 : p i * (μ / a) * ((a : ℂ) + t * (1 - a ^ 2 : ℝ) * γ i) =
          μ * p i + t * (1 - a ^ 2 : ℝ) * (μ / a * (p i * γ i)) := by field_simp
      rw [h7, h6]
      have h8 : μ / a * (lam / a) = 1 := by
        rw [div_mul_div_comm, hconj]; field_simp
      rw [h8]
      push_cast
      rw [← hconj]
      field_simp
    have h9 : ∏ i, (1 - μ * z i) = (m + 1) * ((∏ i, p i) * (μ / a) ^ m *
        ∫ t in (0 : ℝ)..1, ∏ i, ((a : ℂ) + t * (1 - a ^ 2 : ℝ) * γ i)) := by
      rw [h4, h3, ← intervalIntegral.integral_const_mul (𝕜 := ℂ) ((∏ i, p i) * (μ / a) ^ m)]
      simp only [← e]
      rw [intervalIntegral.integral_const_mul]
      ring
    have h10 : ‖∏ i, (lam - z i)‖ ≤ ‖∏ i, (1 - μ * z i)‖ := by
      rw [norm_prod, norm_prod]
      refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have hzi : ‖z i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz1 i)
      have hli : ‖lam‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.le
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hzi hli
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply, hμ]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_nonneg (sub_nonneg.2 hzi) (sub_nonneg.2 hli)]
    have h11 : ‖μ / a‖ = 1 := by
      rw [norm_div, hμa, Complex.norm_real, Real.norm_of_nonneg ha.le, div_self ha.ne']
    rw [hder, h9, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, h11, one_pow, mul_one,
      hnn] at h10
    have h12 := le_of_mul_le_mul_left h10 (by positivity)
    have hP0 : 0 < ‖∏ i, p i‖ := by linarith
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact h12) hP0

end

section
open Polynomial Finset

/-- For a complex polynomial of degree at least two with all zeros in the closed unit disk, no zero
in the open unit disk can be farther than one from every critical point. -/
private theorem false_of_interior
    (f : ℂ[X]) {m : ℕ} (hm : 1 ≤ m) (hf : f.natDegree = m + 1)
    (hroots : ∀ z, f.eval z = 0 → ‖z‖ ≤ 1) (lam : ℂ) (hlam : f.eval lam = 0) (h1 : ‖lam‖ < 1)
    (hcrit : ∀ c, f.derivative.eval c = 0 → 1 < ‖c - lam‖) : False := by
  obtain ⟨ha, γ, hγ, hO, hP⟩ := origin_polar f hm hf hroots lam hlam h1 hcrit
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  generalize ‖lam‖ = a at *
  set x := (∑ i, (γ i).re) / m with hxdef
  have hx : m * x = ∑ i, (γ i).re := by rw [hxdef]; field_simp
  have hx1 : x ≤ 1 := by
    rw [hxdef, div_le_one hm0]
    calc _ ≤ ∑ _i : Fin m, (1 : ℝ) :=
          sum_le_sum fun i _ ↦ (Complex.re_le_norm _).trans (hγ i)
      _ = m := by simp
  obtain ⟨r, har, hsq, hpol⟩ := polar_scalar (by omega) γ hγ ha h1 hx hP
  rcases le_or_gt m 4 with hm4 | hm4
  · exact false_of_small hm hm4 ha h1 hx1 har hsq hpol
  · refine false_of_scalarBound (by omega) γ hγ ha h1 hx (scalar_all ⟨hm4, ha, h1, hx1, ?_,
        by linarith, hpol⟩) hO
    by_contra hr
    push Not at hr
    have := pow_sub_pow_lt (n := m + 1) (by omega) ha.le har hr
    push_cast at this
    linarith

/-- For a complex polynomial of degree at least two with all zeros in the closed unit disk, each
zero is within distance one of a critical point. Shrink a putative counterexample slightly and
apply `false_of_interior`. -/
private theorem exists_critical_point
    (f : ℂ[X]) {m : ℕ} (hm : 1 ≤ m) (hf : f.natDegree = m + 1)
    (hroots : ∀ z, f.eval z = 0 → ‖z‖ ≤ 1) (lam : ℂ) (hlam : f.eval lam = 0) :
    ∃ c, f.derivative.eval c = 0 ∧ ‖c - lam‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hd0 : f.derivative ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  -- shrink the picture slightly, so that the zero lies in the open disk
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ c ∈ f.derivative.roots.toFinset, 1 < t * ‖c - lam‖ := by
    have h2 : ∀ᶠ t : ℝ in nhdsWithin 1 (Set.Iio 1),
        ∀ c ∈ f.derivative.roots.toFinset, 1 < t * ‖c - lam‖ := by
      rw [Filter.eventually_all_finset]
      intro c hc
      have hc' : f.derivative.eval c = 0 := (mem_roots hd0).1 (Multiset.mem_toFinset.1 hc)
      have : Filter.Tendsto (fun t : ℝ ↦ t * ‖c - lam‖) (nhdsWithin 1 (Set.Iio 1))
          (nhds (1 * ‖c - lam‖)) :=
        ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
      rw [one_mul] at this
      exact this.eventually_const_lt (hcon c hc')
    have h3 : ∀ᶠ t : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < t :=
      nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨t, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
    exact ⟨t, h5, h6, h4⟩
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hev : ∀ w, (f.comp (C (t : ℂ)⁻¹ * X)).eval w = f.eval ((t : ℂ)⁻¹ * w) := fun w ↦ by
    simp [eval_comp]
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  refine false_of_interior (f.comp (C (t : ℂ)⁻¹ * X)) hm ?_ ?_ (t * lam) ?_ ?_ ?_
  · rw [natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero htC), mul_one, hf]
  · intro w hw
    rw [hev] at hw
    have h2 := hroots _ hw
    rw [norm_mul, norm_inv, hnt, inv_mul_le_iff₀ ht0, mul_one] at h2
    linarith
  · rw [hev, inv_mul_cancel_left₀ htC, hlam]
  · rw [norm_mul, hnt]
    calc t * ‖lam‖ ≤ t * 1 := mul_le_mul_of_nonneg_left (hroots _ hlam) ht0.le
      _ < 1 := by linarith
  · intro w hw
    have h2 : f.derivative.eval ((t : ℂ)⁻¹ * w) = 0 := by
      rw [derivative_comp, eval_mul, eval_comp] at hw
      simpa [htC] using hw
    have h3 := ht _ (Multiset.mem_toFinset.2 ((mem_roots hd0).2 h2))
    have h4 : w - t * lam = t * ((t : ℂ)⁻¹ * w - lam) := by field_simp
    rwa [h4, norm_mul, hnt]

end

/-- The radius `1` is admissible in Sendov's problem for every degree `n ≥ 2`. -/
public theorem isAdmissibleRadius_one : IsAdmissibleRadius 1 := by
  refine ⟨one_pos, fun n hn f hf hroots lam hlam ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact exists_critical_point f (by omega) hf hroots lam hlam

/--
**Sendov's conjecture, as a statement to prove.** The statement that the Sendov radius is at most
$1$, that is, `sendovConjecture`.

T. Tao writes: "The following conjecture was first introduced by Sendov in 1958 (see [17, p. 267]),
and first reported in the literature by Hayman [11, Problem 4.5], who incorrectly attributed it to
Ilieff who was presenting the conjecture." and "The conjecture is known for low degrees, and
specifically for all $n<9$ [3]." (*Acta Math.* 229 (2022), 347–392, Introduction, p. 347; [3] is
Brown and Xiang); his Theorem 1.2 reads "Sendov's conjecture is true for all sufficiently large
$n$."

Mazur's preprint (unrefereed) states: "We present a computer-assisted proof." (*A Computer-Assisted
Proof of Sendov's Conjecture*, 5 August 2026, Abstract).

Source: T. Tao, "Sendov's conjecture for sufficiently-high-degree polynomials", Acta Math. 229(2)
(2022), 347–392, https://doi.org/10.4310/acta.2022.v229.n2.a3, Introduction and Theorem 1.2;
J. E. Brown and G. Xiang, "Proof of the Sendov conjecture for polynomials of degree at most eight",
J. Math. Anal. Appl. 232(2) (1999), 272–292, https://doi.org/10.1006/jmaa.1999.6267 (reference [3]
of Tao's paper); L. Mazur, "A Computer-Assisted Proof of Sendov's Conjecture", unrefereed preprint
dated 5 August 2026,
https://www.proofatlas.ai/papers/sendov-conjecture/SENDOV_CONJECTURE_PROOF_AUGUST_5_2026.pdf.
-/
public theorem sendovConjecture_holds : sendovConjecture :=
  sendovRadius_le_of_isAdmissibleRadius isAdmissibleRadius_one

end MathlibExt.Analysis.SendovRadiusConstantWanted
