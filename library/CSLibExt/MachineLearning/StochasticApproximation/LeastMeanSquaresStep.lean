/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi

import CSLibExt.MachineLearning.Perceptron
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The largest step of the least-mean-squares rule

The least-mean-squares rule fits a linear predictor by a step of stochastic gradient descent on the
squared error of one example at a time. How large can its step be, and why does the answer depend
on the dimension and on the tails of the inputs?

The examples are pairs $(x, y)$ with $y = \langle w^*, x \rangle + v$. The input $x \in \mathbb R^d$
has independent coordinates, each with law $\nu$, $\int x \, d\nu = 0$,
$\int x^2 \, d\nu = \sigma^2$ and $\int x^4 \, d\nu = \kappa \sigma^4$; the noise $v$ has law
$\tau$, $\int v \, d\tau = 0$ and $\int v^2 \, d\tau = s^2$, and is independent of $x$. The rule
$w \leftarrow w + \eta x (y - \langle w, x \rangle)$ moves the error $e = w - w^*$ to
$e - \eta (\langle x, e \rangle - v) x$. Each step uses a fresh example, independent of the past.
Write $q = 1 - 2\eta\sigma^2 + \eta^2\sigma^4(d - 1 + \kappa)$. The thresholds below are for
$d \ge 1$ and $\sigma^2 > 0$; for $\sigma^2 = 0$ the formulas give a mean error $e_0$ and a mean
squared error $|e_0|^2$ at every step.

* `lmsStep`: one step of the rule, on the error.
* `errorLaw`: the law of the error after $t$ steps.
* `growthFactor`: the factor $q$.
* `mean_error`: the mean error after $t$ steps is $(1 - \eta\sigma^2)^t e_0$; it tends to $0$ from
  every start exactly when $0 < \eta\sigma^2 < 2$.
* `second_moment`: the mean squared error after $t$ steps is
  $q^t |e_0|^2 + \eta^2 d \sigma^2 s^2 (1 + q + \dots + q^{t-1})$; $\kappa \ge 1$; $q < 1$ exactly
  when $0 < \eta\sigma^2$ and $\eta\sigma^2(d - 1 + \kappa) < 2$, and then the mean squared error
  tends to $\eta d s^2/(2 - \eta\sigma^2(d - 1 + \kappa))$; for $q \ge 1$, $s^2 > 0$ and
  $\eta \ne 0$ it tends to $\infty$.

**Reading.** The mean error converges for every step with $0 < \eta\sigma^2 < 2$, but with noise,
$s^2 > 0$, and $\eta \ne 0$ the mean squared error converges only for $0 < \eta\sigma^2 < 2/(d - 1 +
\kappa)$ and tends to $\infty$ otherwise: more dimensions and heavier tails force a smaller step.
When $d - 1 + \kappa > 1$, that is unless $d = 1$ and $\kappa = 1$, there are steps with $2/(d - 1 +
\kappa) \le \eta\sigma^2 < 2$, for which the error converges in the mean and not in mean square when
$s^2 > 0$. For Gaussian inputs $\kappa = 3$ and the threshold is $2/(d + 2)$, so $2/3$ in one
dimension.

## References

* B. Widrow and M. E. Hoff, *Adaptive switching circuits*, IRE WESCON Convention Record, Part 4
  (1960), 96–104.
* A. Feuer and E. Weinstein, *Convergence analysis of LMS filters with uncorrelated Gaussian data*,
  IEEE Transactions on Acoustics, Speech, and Signal Processing 33 (1985), 222–230.
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.LeastMeanSquaresStep

open MeasureTheory Filter Topology Finset

variable {d : ℕ}

/-- **One step of the least-mean-squares rule, on the error.** For a step $\eta$, an error
$e = w - w^*$ and an example with input $x$ and noise $v$, so that
$y - \langle w, x \rangle = v - \langle x, e \rangle$, the new error is
$e - \eta (\langle x, e \rangle - v) x$.

Source: the rule of B. Widrow and M. E. Hoff, *Adaptive switching circuits*, IRE WESCON Convention
Record, Part 4 (1960), 96–104, written here for the error. -/
def lmsStep (η : ℝ) (e : Fin d → ℝ) (w : (Fin d → ℝ) × ℝ) : Fin d → ℝ :=
  e - (η * (w.1 ⬝ᵥ e - w.2)) • w.1

/-- **Law of the error of the least-mean-squares rule.** For a step $\eta$, a law $\nu$ of each
coordinate of the input, a law $\tau$ of the noise and a start $e_0 \in \mathbb R^d$: the law after
$0$ steps is the point mass at $e_0$, and the law after $t + 1$ steps is the image under one step of
the product of the law after $t$ steps, the law of $d$ independent coordinates of law $\nu$, and
$\tau$. So the error, the input and the noise of each step are independent.

Source: the rule of B. Widrow and M. E. Hoff, *Adaptive switching circuits*, IRE WESCON Convention
Record, Part 4 (1960), 96–104; the independence of the inputs as in A. Feuer and E. Weinstein,
*Convergence analysis of LMS filters with uncorrelated Gaussian data*, IEEE Transactions on
Acoustics, Speech, and Signal Processing 33 (1985), 222–230, in substance. -/
noncomputable def errorLaw (η : ℝ) (ν τ : Measure ℝ) (e₀ : Fin d → ℝ) :
    ℕ → Measure (Fin d → ℝ)
  | 0 => Measure.dirac e₀
  | t + 1 => ((errorLaw η ν τ e₀ t).prod ((Measure.pi fun _ : Fin d => ν).prod τ)).map
      (fun p => lmsStep η p.1 p.2)

/-- **Growth factor of the mean squared error.** For a dimension $d$, a step $\eta$, a variance
$\sigma^2$ and a ratio $\kappa$ of the fourth moment to $\sigma^4$, the number
$q = 1 - 2\eta\sigma^2 + \eta^2\sigma^4(d - 1 + \kappa)$.

Source: for Gaussian inputs, $\kappa = 3$, in substance in A. Feuer and E. Weinstein, *Convergence
analysis of LMS filters with uncorrelated Gaussian data*, IEEE Transactions on Acoustics, Speech,
and Signal Processing 33 (1985), 222–230. -/
def growthFactor (d : ℕ) (η σ2 κ : ℝ) : ℝ :=
  1 - 2 * η * σ2 + η ^ 2 * σ2 ^ 2 * (d - 1 + κ)

/-! ### Moments of the inputs -/

section Moments

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

-- Powers up to the fourth of a variable with a finite fourth moment are integrable.
private lemma integrable_pow_of_le_four (hν : Integrable (fun x => x ^ 4) ν) {n : ℕ}
    (hn : n ≤ 4) : Integrable (fun x : ℝ => x ^ n) ν := by
  have h1 : Integrable (fun x : ℝ => x ^ 4 + 1) ν := hν.add (integrable_const 1)
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h4 : |x| ^ 4 = x ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
  rcases le_or_gt |x| 1 with h | h
  · have : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have : |x| ^ n ≤ |x| ^ 4 := pow_le_pow_right₀ h.le hn
    linarith

-- A product of powers of the coordinates of independent inputs.
private lemma monomial (hν : Integrable (fun x => x ^ 4) ν) (a : Fin d → ℕ)
    (ha : ∀ m, a m ≤ 4) :
    Integrable (fun x : Fin d → ℝ => ∏ m, x m ^ a m) (Measure.pi fun _ => ν) ∧
      ∫ x, ∏ m, x m ^ a m ∂(Measure.pi fun _ => ν) = ∏ m, ∫ y, y ^ a m ∂ν :=
  ⟨Integrable.fintype_prod (f := fun m y => y ^ a m)
      (fun m => integrable_pow_of_le_four hν (ha m)),
    integral_fintype_prod_eq_prod (f := fun m y => y ^ a m)⟩

-- The exponent vector of one coordinate.
private def oneAt (j : Fin d) : Fin d → ℕ := fun m => if j = m then 1 else 0

-- The monomial of a sum of exponent vectors is the product of their monomials.
private lemma prod_pow_add (x : Fin d → ℝ) (a b : Fin d → ℕ) :
    ∏ m, x m ^ (a m + b m) = (∏ m, x m ^ a m) * ∏ m, x m ^ b m := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => pow_add _ _ _

-- The monomial of one coordinate is that coordinate.
private lemma prod_pow_oneAt (x : Fin d → ℝ) (j : Fin d) : ∏ m, x m ^ oneAt j m = x j := by
  simp [oneAt]

variable {σ2 κ : ℝ}

-- First moments of the coordinates.
private lemma moment_one (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0) (j : Fin d) :
    Integrable (fun x : Fin d → ℝ => x j) (Measure.pi fun _ => ν) ∧
      ∫ x, x j ∂(Measure.pi fun _ => ν) = 0 := by
  have hm := monomial hν (oneAt j) (fun m => by simp only [oneAt]; split_ifs <;> omega)
  simp only [prod_pow_oneAt] at hm
  refine ⟨hm.1, ?_⟩
  rw [hm.2]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [oneAt, hν1])

-- Second moments of the coordinates.
private lemma moment_two (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (j k : Fin d) :
    Integrable (fun x : Fin d → ℝ => x j * x k) (Measure.pi fun _ => ν) ∧
      ∫ x, x j * x k ∂(Measure.pi fun _ => ν) = if j = k then σ2 else 0 := by
  have hm := monomial hν (fun m => oneAt j m + oneAt k m)
    (fun m => by simp only [oneAt]; split_ifs <;> omega)
  simp only [prod_pow_add, prod_pow_oneAt] at hm
  refine ⟨hm.1, ?_⟩
  rw [hm.2]
  split_ifs with hjk
  · subst hjk
    have : ∀ m, ∫ y, y ^ (oneAt j m + oneAt j m) ∂ν = if j = m then σ2 else 1 := by
      intro m
      by_cases h : j = m
      · simp [oneAt, h, ← hν2]
      · simp [oneAt, h]
    simp only [this, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [oneAt, Ne.symm hjk, hν1])

-- Third moments of the coordinates are finite.
private lemma moment_three (hν : Integrable (fun x => x ^ 4) ν) (j l : Fin d) :
    Integrable (fun x : Fin d → ℝ => x j * (x l * x l)) (Measure.pi fun _ => ν) := by
  have hm := monomial hν (fun m => oneAt j m + (oneAt l m + oneAt l m))
    (fun m => by simp only [oneAt]; split_ifs <;> omega)
  simp only [prod_pow_add, prod_pow_oneAt] at hm
  exact hm.1

-- Fourth monomials of the coordinates are integrable.
private lemma integrable_four (hν : Integrable (fun x => x ^ 4) ν) (j k l : Fin d) :
    Integrable (fun x : Fin d → ℝ => x j * x k * (x l * x l)) (Measure.pi fun _ => ν) := by
  have hm := monomial hν (fun m => oneAt j m + oneAt k m + (oneAt l m + oneAt l m))
    (fun m => by simp only [oneAt]; split_ifs <;> omega)
  simp only [prod_pow_add, prod_pow_oneAt] at hm
  exact hm.1

-- Fourth moments of the coordinates.
private lemma moment_four (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hν4 : ∫ x, x ^ 4 ∂ν = κ * σ2 ^ 2) (j k l : Fin d) :
    Integrable (fun x : Fin d → ℝ => x j * x k * (x l * x l)) (Measure.pi fun _ => ν) ∧
      ∫ x, x j * x k * (x l * x l) ∂(Measure.pi fun _ => ν) =
        if j = k then (if j = l then κ * σ2 ^ 2 else σ2 ^ 2) else 0 := by
  have hm := monomial hν (fun m => oneAt j m + oneAt k m + (oneAt l m + oneAt l m))
    (fun m => by simp only [oneAt]; split_ifs <;> omega)
  simp only [prod_pow_add, prod_pow_oneAt] at hm
  refine ⟨hm.1, ?_⟩
  rw [hm.2]
  by_cases hjk : j = k
  · subst hjk
    by_cases hjl : j = l
    · subst hjl
      have : ∀ m, ∫ y, y ^ (oneAt j m + oneAt j m + (oneAt j m + oneAt j m)) ∂ν =
          if j = m then κ * σ2 ^ 2 else 1 := by
        intro m
        by_cases h : j = m
        · simp [oneAt, h, ← hν4]
        · simp [oneAt, h]
      simp only [this, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
    · have : ∀ m, ∫ y, y ^ (oneAt j m + oneAt j m + (oneAt l m + oneAt l m)) ∂ν =
          (if j = m then σ2 else 1) * (if l = m then σ2 else 1) := by
        intro m
        by_cases h : j = m
        · subst h
          simp [oneAt, Ne.symm hjl, ← hν2]
        · by_cases h' : l = m
          · subst h'
            simp [oneAt, h, ← hν2]
          · simp [oneAt, h, h']
      simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte,
        hjl]
      ring
  · simp only [hjk, ↓reduceIte]
    by_cases hlj : l = j
    · subst hlj
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [oneAt, hjk, hν1])
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [oneAt, Ne.symm hjk, hlj, hν1])

end Moments

/-! ### Forms of the input -/

section Forms

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ2 κ : ℝ}

-- The linear form of the input has mean `0`.
private lemma form_lin (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (e : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => x ⬝ᵥ e) (Measure.pi fun _ => ν) ∧
      ∫ x, x ⬝ᵥ e ∂(Measure.pi fun _ => ν) = 0 := by
  have hi : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x : Fin d → ℝ => x j * e j) (Measure.pi fun _ => ν) :=
    fun j _ => (moment_one hν hν1 j).1.mul_const (e j)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  change ∫ x, ∑ j, x j * e j ∂(Measure.pi fun _ => ν) = 0
  rw [integral_finsetSum _ hi]
  simp [integral_mul_const, (moment_one hν hν1 _).2]

-- The linear form of the input times one coordinate.
private lemma form_lin_coord (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (e : Fin d → ℝ) (j : Fin d) :
    Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ e) * x j) (Measure.pi fun _ => ν) ∧
      ∫ x, (x ⬝ᵥ e) * x j ∂(Measure.pi fun _ => ν) = σ2 * e j := by
  have hf : (fun x : Fin d → ℝ => (x ⬝ᵥ e) * x j) =
      fun x => ∑ k, e k * (x k * x j) := by
    funext x
    change (∑ k, x k * e k) * x j = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hi : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x : Fin d → ℝ => e k * (x k * x j)) (Measure.pi fun _ => ν) :=
    fun k _ => (moment_two hν hν1 hν2 k j).1.const_mul (e k)
  rw [hf]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, (moment_two hν hν1 hν2 _ j).2, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

-- The square of the linear form of the input.
private lemma form_sq (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (e : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ e) ^ 2) (Measure.pi fun _ => ν) ∧
      ∫ x, (x ⬝ᵥ e) ^ 2 ∂(Measure.pi fun _ => ν) = σ2 * (e ⬝ᵥ e) := by
  have hf : (fun x : Fin d → ℝ => (x ⬝ᵥ e) ^ 2) =
      fun x => ∑ j, ∑ k, e j * e k * (x j * x k) := by
    funext x
    change (∑ j, x j * e j) ^ 2 = _
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hi : ∀ j k, Integrable (fun x : Fin d → ℝ => e j * e k * (x j * x k))
      (Measure.pi fun _ => ν) :=
    fun j k => (moment_two hν hν1 hν2 j k).1.const_mul (e j * e k)
  have hi' : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable
      (fun x : Fin d → ℝ => ∑ k, e j * e k * (x j * x k)) (Measure.pi fun _ => ν) :=
    fun j _ => integrable_finsetSum _ fun k _ => hi j k
  rw [hf]
  refine ⟨integrable_finsetSum _ hi', ?_⟩
  rw [integral_finsetSum _ hi']
  simp only [integral_finsetSum _ fun k _ => hi _ k, integral_const_mul,
    (moment_two hν hν1 hν2 _ _).2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  change _ = σ2 * ∑ j, e j * e j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

-- The squared norm of the input.
private lemma form_norm (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) :
    Integrable (fun x : Fin d → ℝ => x ⬝ᵥ x) (Measure.pi fun _ => ν) ∧
      ∫ x : Fin d → ℝ, x ⬝ᵥ x ∂(Measure.pi fun _ => ν) = d * σ2 := by
  have hi : ∀ l ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x : Fin d → ℝ => x l * x l) (Measure.pi fun _ => ν) :=
    fun l _ => (moment_two hν hν1 hν2 l l).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  change ∫ x, ∑ l, x l * x l ∂(Measure.pi fun _ => ν) = _
  rw [integral_finsetSum _ hi]
  simp [(moment_two hν hν1 hν2 _ _).2]

-- The linear form times the squared norm of the input is integrable.
private lemma form_cube (hν : Integrable (fun x => x ^ 4) ν) (e : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ e) * (x ⬝ᵥ x)) (Measure.pi fun _ => ν) := by
  have hf : (fun x : Fin d → ℝ => (x ⬝ᵥ e) * (x ⬝ᵥ x)) =
      fun x => ∑ j, ∑ l, e j * (x j * (x l * x l)) := by
    funext x
    change (∑ j, x j * e j) * (∑ l, x l * x l) = _
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hf]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    (moment_three hν j l).const_mul (e j)

-- A sum over one index of two values, one on the diagonal.
private lemma sum_ite_diag (j : Fin d) (A B : ℝ) :
    ∑ l : Fin d, (if j = l then A else B) = A + (d - 1) * B := by
  have h : ∀ l : Fin d, (if j = l then A else B) = B + (if j = l then A - B else 0) :=
    fun l => by split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

-- The square of the linear form times the squared norm of the input.
private lemma form_quartic (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hν4 : ∫ x, x ^ 4 ∂ν = κ * σ2 ^ 2) (e : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ e) ^ 2 * (x ⬝ᵥ x)) (Measure.pi fun _ => ν) ∧
      ∫ x, (x ⬝ᵥ e) ^ 2 * (x ⬝ᵥ x) ∂(Measure.pi fun _ => ν) =
        (d - 1 + κ) * σ2 ^ 2 * (e ⬝ᵥ e) := by
  have hf : (fun x : Fin d → ℝ => (x ⬝ᵥ e) ^ 2 * (x ⬝ᵥ x)) =
      fun x => ∑ j, ∑ k, ∑ l, e j * e k * (x j * x k * (x l * x l)) := by
    funext x
    change (∑ j, x j * e j) ^ 2 * (∑ l, x l * x l) = _
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hi : ∀ j k l, Integrable (fun x : Fin d → ℝ => e j * e k * (x j * x k * (x l * x l)))
      (Measure.pi fun _ => ν) :=
    fun j k l => (moment_four hν hν1 hν2 hν4 j k l).1.const_mul (e j * e k)
  have hi2 : ∀ j k, Integrable (fun x : Fin d → ℝ => ∑ l, e j * e k * (x j * x k * (x l * x l)))
      (Measure.pi fun _ => ν) :=
    fun j k => integrable_finsetSum _ fun l _ => hi j k l
  have hi3 : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable
      (fun x : Fin d → ℝ => ∑ k, ∑ l, e j * e k * (x j * x k * (x l * x l)))
      (Measure.pi fun _ => ν) :=
    fun j _ => integrable_finsetSum _ fun k _ => hi2 j k
  rw [hf]
  refine ⟨integrable_finsetSum _ hi3, ?_⟩
  rw [integral_finsetSum _ hi3]
  simp only [integral_finsetSum _ fun k _ => hi2 _ k, integral_finsetSum _ fun l _ => hi _ _ l,
    integral_const_mul, (moment_four hν hν1 hν2 hν4 _ _ _).2]
  have h : ∀ j k : Fin d, ∑ l : Fin d, e j * e k *
      (if j = k then (if j = l then κ * σ2 ^ 2 else σ2 ^ 2) else 0) =
      if j = k then e j * e k * ((d - 1 + κ) * σ2 ^ 2) else 0 := by
    intro j k
    split_ifs with hjk
    · rw [← Finset.mul_sum, sum_ite_diag]
      ring
    · simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change _ = (d - 1 + κ) * σ2 ^ 2 * ∑ j, e j * e j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

-- The square of the squared norm of the input is integrable.
private lemma form_norm_sq (hν : Integrable (fun x => x ^ 4) ν) :
    Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ x) ^ 2) (Measure.pi fun _ => ν) := by
  have hf : (fun x : Fin d → ℝ => (x ⬝ᵥ x) ^ 2) =
      fun x => ∑ j, ∑ l, x j * x j * (x l * x l) := by
    funext x
    change (∑ j, x j * x j) ^ 2 = _
    rw [sq, Finset.sum_mul_sum]
  rw [hf]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    integrable_four hν j j l

end Forms

/-! ### One step of the rule -/

section Step

variable {ν τ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] {σ2 κ s2 : ℝ}

-- The noise is integrable.
private lemma integrable_noise (hτ : Integrable (fun v => v ^ 2) τ) :
    Integrable (fun v : ℝ => v) τ :=
  ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hτ).integrable one_le_two

-- A product of a function of the input and a function of the noise.
private lemma prod_term {P : Measure (Fin d → ℝ)} [IsProbabilityMeasure P]
    (f : (Fin d → ℝ) → ℝ) (g : ℝ → ℝ) (hf : Integrable f P) (hg : Integrable g τ) :
    Integrable (fun w : (Fin d → ℝ) × ℝ => f w.1 * g w.2) (P.prod τ) ∧
      ∫ w, f w.1 * g w.2 ∂(P.prod τ) = (∫ x, f x ∂P) * ∫ v, g v ∂τ :=
  ⟨hf.mul_prod hg, integral_prod_mul f g⟩

-- The coordinates of one step.
private lemma step_apply (η : ℝ) (e : Fin d → ℝ) (w : (Fin d → ℝ) × ℝ) (j : Fin d) :
    lmsStep η e w j = e j - η * (w.1 ⬝ᵥ e - w.2) * w.1 j := rfl

-- The squared norm after one step.
private lemma dot_step (η : ℝ) (e : Fin d → ℝ) (w : (Fin d → ℝ) × ℝ) :
    lmsStep η e w ⬝ᵥ lmsStep η e w = e ⬝ᵥ e - 2 * (η * (w.1 ⬝ᵥ e - w.2)) * (w.1 ⬝ᵥ e) +
      (η * (w.1 ⬝ᵥ e - w.2)) ^ 2 * (w.1 ⬝ᵥ w.1) := by
  change ∑ i, (e i - η * (w.1 ⬝ᵥ e - w.2) * w.1 i) * (e i - η * (w.1 ⬝ᵥ e - w.2) * w.1 i) = _
  have h : ∀ i, (e i - η * (w.1 ⬝ᵥ e - w.2) * w.1 i) * (e i - η * (w.1 ⬝ᵥ e - w.2) * w.1 i) =
      e i * e i - 2 * (η * (w.1 ⬝ᵥ e - w.2)) * (w.1 i * e i) +
        (η * (w.1 ⬝ᵥ e - w.2)) ^ 2 * (w.1 i * w.1 i) := fun i => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

-- A dot product of a vector with itself is nonnegative.
private lemma dot_self_nonneg (a : Fin d → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

-- One step of the rule is continuous in the error and the data.
private lemma continuous_step (η : ℝ) :
    Continuous (fun p : (Fin d → ℝ) × ((Fin d → ℝ) × ℝ) => lmsStep η p.1 p.2) := by
  refine continuous_pi fun j => ?_
  simp only [step_apply, dotProduct]
  fun_prop

-- The mean of one coordinate after one step, for a fixed error.
private lemma inner_coord (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hτ : Integrable (fun v => v ^ 2) τ) (hτ1 : ∫ v, v ∂τ = 0)
    (η : ℝ) (e : Fin d → ℝ) (j : Fin d) :
    ∫ w, lmsStep η e w j ∂((Measure.pi fun _ => ν).prod τ) = (1 - η * σ2) * e j := by
  obtain ⟨i1, h1⟩ := prod_term (τ := τ) (P := Measure.pi fun _ => ν) (fun _ => e j)
    (fun _ => 1) (integrable_const _) (integrable_const _)
  obtain ⟨i2, h2⟩ := prod_term (τ := τ) (fun x => -η * ((x ⬝ᵥ e) * x j)) (fun _ => 1)
    ((form_lin_coord hν hν1 hν2 e j).1.const_mul _) (integrable_const _)
  obtain ⟨i3, h3⟩ := prod_term (τ := τ) (fun x => η * x j) (fun v => v)
    ((moment_one hν hν1 j).1.const_mul _) (integrable_noise hτ)
  have hf : (fun w : (Fin d → ℝ) × ℝ => lmsStep η e w j) =
      (fun w : (Fin d → ℝ) × ℝ => e j * 1) +
        (fun w : (Fin d → ℝ) × ℝ => -η * ((w.1 ⬝ᵥ e) * w.1 j) * 1) +
        (fun w : (Fin d → ℝ) × ℝ => η * w.1 j * w.2) := by
    funext w
    simp only [step_apply, Pi.add_apply]
    ring
  rw [hf, integral_add' (i1.add i2) i3, integral_add' i1 i2]
  rw [h1, h2, h3, integral_const_mul, integral_const_mul, (form_lin_coord hν hν1 hν2 e j).2,
    (moment_one hν hν1 j).2, hτ1]
  simp
  ring

-- The mean squared norm after one step, for a fixed error.
private lemma inner_sq (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hν4 : ∫ x, x ^ 4 ∂ν = κ * σ2 ^ 2)
    (hτ : Integrable (fun v => v ^ 2) τ) (hτ1 : ∫ v, v ∂τ = 0) (hτ2 : ∫ v, v ^ 2 ∂τ = s2)
    (η : ℝ) (e : Fin d → ℝ) :
    ∫ w, lmsStep η e w ⬝ᵥ lmsStep η e w ∂((Measure.pi fun _ => ν).prod τ) =
      growthFactor d η σ2 κ * (e ⬝ᵥ e) + η ^ 2 * d * σ2 * s2 := by
  obtain ⟨i1, h1⟩ := prod_term (τ := τ) (P := Measure.pi fun _ => ν) (fun _ => e ⬝ᵥ e)
    (fun _ => 1) (integrable_const _) (integrable_const _)
  obtain ⟨i2, h2⟩ := prod_term (τ := τ) (fun x => -2 * η * (x ⬝ᵥ e) ^ 2) (fun _ => 1)
    ((form_sq hν hν1 hν2 e).1.const_mul _) (integrable_const _)
  obtain ⟨i3, h3⟩ := prod_term (τ := τ) (fun x => 2 * η * (x ⬝ᵥ e)) (fun v => v)
    ((form_lin hν hν1 e).1.const_mul _) (integrable_noise hτ)
  obtain ⟨i4, h4⟩ := prod_term (τ := τ) (fun x => η ^ 2 * ((x ⬝ᵥ e) ^ 2 * (x ⬝ᵥ x)))
    (fun _ => 1) ((form_quartic hν hν1 hν2 hν4 e).1.const_mul _) (integrable_const _)
  obtain ⟨i5, h5⟩ := prod_term (τ := τ) (fun x => -2 * η ^ 2 * ((x ⬝ᵥ e) * (x ⬝ᵥ x)))
    (fun v => v) ((form_cube hν e).const_mul _) (integrable_noise hτ)
  obtain ⟨i6, h6⟩ := prod_term (τ := τ) (fun x => η ^ 2 * (x ⬝ᵥ x)) (fun v => v ^ 2)
    ((form_norm hν hν1 hν2).1.const_mul _) hτ
  beta_reduce at i1 i2 i3 i4 i5 i6 h1 h2 h3 h4 h5 h6
  have hf : (fun w : (Fin d → ℝ) × ℝ => lmsStep η e w ⬝ᵥ lmsStep η e w) =
      (fun w : (Fin d → ℝ) × ℝ => e ⬝ᵥ e * 1) +
        (fun w : (Fin d → ℝ) × ℝ => -2 * η * (w.1 ⬝ᵥ e) ^ 2 * 1) +
        (fun w : (Fin d → ℝ) × ℝ => 2 * η * (w.1 ⬝ᵥ e) * w.2) +
        (fun w : (Fin d → ℝ) × ℝ => η ^ 2 * ((w.1 ⬝ᵥ e) ^ 2 * (w.1 ⬝ᵥ w.1)) * 1) +
        (fun w : (Fin d → ℝ) × ℝ => -2 * η ^ 2 * ((w.1 ⬝ᵥ e) * (w.1 ⬝ᵥ w.1)) * w.2) +
        (fun w : (Fin d → ℝ) × ℝ => η ^ 2 * (w.1 ⬝ᵥ w.1) * w.2 ^ 2) := by
    funext w
    simp only [Pi.add_apply]
    rw [dot_step]
    ring
  rw [hf, integral_add' ((((i1.add i2).add i3).add i4).add i5) i6,
    integral_add' (((i1.add i2).add i3).add i4) i5, integral_add' ((i1.add i2).add i3) i4,
    integral_add' (i1.add i2) i3, integral_add' i1 i2]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [integral_const_mul, (form_sq hν hν1 hν2 e).2, (form_lin hν hν1 e).2,
    (form_quartic hν hν1 hν2 hν4 e).2, (form_norm hν hν1 hν2).2, hτ1, hτ2]
  simp [growthFactor]
  ring

-- The squared norm after one step is integrable for an error law with a finite second moment.
private lemma integrable_step_sq (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hτ : Integrable (fun v => v ^ 2) τ) (η : ℝ)
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] (hμ : Integrable (fun e => e ⬝ᵥ e) μ) :
    Integrable (fun p : (Fin d → ℝ) × ((Fin d → ℝ) × ℝ) =>
      lmsStep η p.1 p.2 ⬝ᵥ lmsStep η p.1 p.2) (μ.prod ((Measure.pi fun _ => ν).prod τ)) := by
  obtain ⟨g1, -⟩ := prod_term (τ := τ) (P := Measure.pi fun _ => ν)
    (fun x => (x ⬝ᵥ x) ^ 2) (fun _ => 1) (form_norm_sq hν) (integrable_const _)
  obtain ⟨g2, -⟩ := prod_term (τ := τ) (P := Measure.pi fun _ => ν)
    (fun x => x ⬝ᵥ x) (fun v => v ^ 2) (form_norm hν hν1 hν2).1 hτ
  have hG1 : Integrable (fun w : (Fin d → ℝ) × ℝ => 2 + 4 * η ^ 2 * (w.1 ⬝ᵥ w.1) ^ 2)
      ((Measure.pi fun _ => ν).prod τ) := by
    refine (integrable_const 2).add ((g1.const_mul (4 * η ^ 2)).congr ?_)
    exact Eventually.of_forall fun w => by simp
  have hG2 : Integrable (fun w : (Fin d → ℝ) × ℝ => 4 * η ^ 2 * (w.2 ^ 2 * (w.1 ⬝ᵥ w.1)))
      ((Measure.pi fun _ => ν).prod τ) := by
    refine (g2.const_mul (4 * η ^ 2)).congr ?_
    exact Eventually.of_forall fun w => by simp only; ring
  have hD := (hμ.mul_prod hG1).add ((integrable_const (1 : ℝ)).mul_prod hG2)
  refine hD.mono' ((continuous_step η).dotProduct (continuous_step η)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  obtain ⟨e, x, v⟩ := p
  rw [Real.norm_eq_abs, abs_of_nonneg (dot_self_nonneg _), dot_step]
  simp only [Pi.add_apply]
  set c := η * (x ⬝ᵥ e - v)
  have h0 : 0 ≤ e ⬝ᵥ e + 2 * c * (x ⬝ᵥ e) + c ^ 2 * (x ⬝ᵥ x) := by
    have := dot_self_nonneg (fun i => e i + c * x i)
    have hexp : (fun i => e i + c * x i) ⬝ᵥ (fun i => e i + c * x i) =
        e ⬝ᵥ e + 2 * c * (x ⬝ᵥ e) + c ^ 2 * (x ⬝ᵥ x) := by
      change ∑ i, (e i + c * x i) * (e i + c * x i) = _
      have h : ∀ i, (e i + c * x i) * (e i + c * x i) =
          e i * e i + 2 * c * (x i * e i) + c ^ 2 * (x i * x i) := fun i => by ring
      simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    linarith
  have hcs := Perceptron.dotProduct_sq_le x e
  have hxx := dot_self_nonneg x
  have hee := dot_self_nonneg e
  have hc : c ^ 2 ≤ 2 * η ^ 2 * ((x ⬝ᵥ x) * (e ⬝ᵥ e) + v ^ 2) := by
    have : c ^ 2 = η ^ 2 * (x ⬝ᵥ e - v) ^ 2 := by ring
    rw [this]
    have h2 : (x ⬝ᵥ e - v) ^ 2 ≤ 2 * ((x ⬝ᵥ e) ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (x ⬝ᵥ e + v)]
    have hη : 0 ≤ η ^ 2 := sq_nonneg η
    nlinarith
  have hc2 : c ^ 2 * (x ⬝ᵥ x) ≤ 2 * η ^ 2 * ((x ⬝ᵥ x) * (e ⬝ᵥ e) + v ^ 2) * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_right hc hxx
  nlinarith

end Step

/-! ### The law of the error -/

section Law

variable {ν τ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] {σ2 κ s2 : ℝ}

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] in
-- The law of the error after `t + 1` steps.
private lemma errorLaw_succ (η : ℝ) (e₀ : Fin d → ℝ) (t : ℕ) :
    errorLaw η ν τ e₀ (t + 1) = ((errorLaw η ν τ e₀ t).prod
      ((Measure.pi fun _ : Fin d => ν).prod τ)).map (fun p => lmsStep η p.1 p.2) := rfl

-- The law of the error is a probability law with a finite second moment.
private lemma errorLaw_facts (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hτ : Integrable (fun v => v ^ 2) τ) (η : ℝ)
    (e₀ : Fin d → ℝ) : ∀ t, IsProbabilityMeasure (errorLaw η ν τ e₀ t) ∧
      Integrable (fun e => e ⬝ᵥ e) (errorLaw η ν τ e₀ t)
  | 0 => by
    change IsProbabilityMeasure (Measure.dirac e₀) ∧ Integrable _ (Measure.dirac e₀)
    exact ⟨inferInstance, integrable_dirac (by simp)⟩
  | t + 1 => by
    obtain ⟨hP, hI⟩ := errorLaw_facts hν hν1 hν2 hτ η e₀ t
    rw [errorLaw_succ]
    have := hP
    exact ⟨inferInstance,
      (integrable_map_measure (continuous_id.dotProduct continuous_id).aestronglyMeasurable
        (continuous_step η).measurable.aemeasurable).2
        (integrable_step_sq hν hν1 hν2 hτ η hI)⟩

-- An integral against the law after `t + 1` steps, as an integral against the law after `t`.
private lemma integral_errorLaw_succ (η : ℝ) (e₀ : Fin d → ℝ) (t : ℕ)
    [IsProbabilityMeasure (errorLaw η ν τ e₀ t)] (f : (Fin d → ℝ) → ℝ) (hf : Continuous f)
    (hi : Integrable (fun p : (Fin d → ℝ) × ((Fin d → ℝ) × ℝ) => f (lmsStep η p.1 p.2))
      ((errorLaw η ν τ e₀ t).prod ((Measure.pi fun _ => ν).prod τ))) :
    ∫ e, f e ∂(errorLaw η ν τ e₀ (t + 1)) =
      ∫ e, ∫ w, f (lmsStep η e w) ∂((Measure.pi fun _ => ν).prod τ) ∂(errorLaw η ν τ e₀ t) := by
  rw [errorLaw_succ, integral_map (continuous_step η).measurable.aemeasurable
    hf.aestronglyMeasurable]
  exact integral_prod _ hi

-- One coordinate after one step is integrable for an error law with a finite second moment.
private lemma integrable_step_coord (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hτ : Integrable (fun v => v ^ 2) τ) (η : ℝ)
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] (hμ : Integrable (fun e => e ⬝ᵥ e) μ)
    (j : Fin d) :
    Integrable (fun p : (Fin d → ℝ) × ((Fin d → ℝ) × ℝ) => lmsStep η p.1 p.2 j)
      (μ.prod ((Measure.pi fun _ => ν).prod τ)) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_step_sq hν hν1 hν2 hτ η hμ)).mono'
    ((continuous_apply j).comp (continuous_step η)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have h1 : lmsStep η p.1 p.2 j * lmsStep η p.1 p.2 j ≤
      lmsStep η p.1 p.2 ⬝ᵥ lmsStep η p.1 p.2 :=
    Finset.single_le_sum (f := fun i => lmsStep η p.1 p.2 i * lmsStep η p.1 p.2 i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [abs_nonneg (lmsStep η p.1 p.2 j), sq_abs (lmsStep η p.1 p.2 j)]

-- The mean error in closed form.
private lemma mean_closed (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hτ : Integrable (fun v => v ^ 2) τ) (hτ1 : ∫ v, v ∂τ = 0)
    (η : ℝ) (e₀ : Fin d → ℝ) (j : Fin d) :
    ∀ t, ∫ e, e j ∂(errorLaw η ν τ e₀ t) = (1 - η * σ2) ^ t * e₀ j
  | 0 => by
    change ∫ e, e j ∂(Measure.dirac e₀) = _
    simp
  | t + 1 => by
    obtain ⟨hP, hI⟩ := errorLaw_facts hν hν1 hν2 hτ η e₀ t
    rw [integral_errorLaw_succ η e₀ t (fun e => e j) (continuous_apply j)
      (integrable_step_coord hν hν1 hν2 hτ η hI j)]
    simp only [inner_coord hν hν1 hν2 hτ hτ1]
    rw [integral_const_mul, mean_closed hν hν1 hν2 hτ hτ1 η e₀ j t]
    ring

-- The mean squared norm of the error in closed form.
private lemma second_closed (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hν4 : ∫ x, x ^ 4 ∂ν = κ * σ2 ^ 2)
    (hτ : Integrable (fun v => v ^ 2) τ) (hτ1 : ∫ v, v ∂τ = 0) (hτ2 : ∫ v, v ^ 2 ∂τ = s2)
    (η : ℝ) (e₀ : Fin d → ℝ) :
    ∀ t, ∫ e, e ⬝ᵥ e ∂(errorLaw η ν τ e₀ t) = growthFactor d η σ2 κ ^ t * (e₀ ⬝ᵥ e₀) +
      η ^ 2 * d * σ2 * s2 * ∑ k ∈ range t, growthFactor d η σ2 κ ^ k
  | 0 => by
    change ∫ e, e ⬝ᵥ e ∂(Measure.dirac e₀) = _
    simp
  | t + 1 => by
    obtain ⟨hP, hI⟩ := errorLaw_facts hν hν1 hν2 hτ η e₀ t
    rw [integral_errorLaw_succ η e₀ t (fun e => e ⬝ᵥ e) (continuous_id.dotProduct continuous_id)
      (integrable_step_sq hν hν1 hν2 hτ η hI)]
    simp only [inner_sq hν hν1 hν2 hν4 hτ hτ1 hτ2]
    rw [integral_add (hI.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      second_closed hν hν1 hν2 hν4 hτ hτ1 hτ2 η e₀ t]
    have hS : ∑ k ∈ range (t + 1), growthFactor d η σ2 κ ^ k =
        growthFactor d η σ2 κ * ∑ k ∈ range t, growthFactor d η σ2 κ ^ k + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ, mul_comm]
    rw [hS]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring

-- The fourth moment of a coordinate is at least the square of its second moment.
private lemma one_le_kappa (hν : Integrable (fun x => x ^ 4) ν) (hν2 : ∫ x, x ^ 2 ∂ν = σ2)
    (hν4 : ∫ x, x ^ 4 ∂ν = κ * σ2 ^ 2) (hσ : 0 < σ2) : 1 ≤ κ := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) ν := integrable_pow_of_le_four hν (by norm_num)
  have hf : (fun x : ℝ => (x ^ 2 - σ2) ^ 2) =
      fun x => x ^ 4 + (-2 * σ2) * x ^ 2 + σ2 ^ 2 := by
    funext x
    ring
  have hint : ∫ x, (x ^ 2 - σ2) ^ 2 ∂ν = κ * σ2 ^ 2 - σ2 ^ 2 := by
    have i1 : Integrable (fun x : ℝ => x ^ 4 + -2 * σ2 * x ^ 2) ν := hν.add (h2.const_mul _)
    rw [hf, integral_add i1 (integrable_const _), integral_add hν (h2.const_mul _),
      integral_const_mul, hν2, hν4, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have h0 : 0 ≤ ∫ x, (x ^ 2 - σ2) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  rw [hint] at h0
  nlinarith [sq_pos_of_pos hσ]

end Law

/-- **For inputs with independent centred coordinates of variance $\sigma^2$ and a centred noise
independent of them, the mean error after $t$ steps is $(1 - \eta\sigma^2)^t e_0$; for $d \ge 1$ and
$\sigma^2 > 0$ it tends to $0$ from every start exactly when $0 < \eta\sigma^2 < 2$.** Let the law
$\nu$ of each coordinate have a finite fourth moment, $\int x \, d\nu = 0$ and
$\int x^2 \, d\nu = \sigma^2$, and let the law $\tau$ of the noise have a finite second moment and
$\int v \, d\tau = 0$. Then:
1. for every start $e_0$, every $t$ and every coordinate $j$, the mean of the coordinate $j$ of the
   error after $t$ steps is $(1 - \eta\sigma^2)^t e_{0,j}$;
2. if $d \ge 1$ and $\sigma^2 > 0$, the mean error tends to $0$ for every start if and only if
   $0 < \eta\sigma^2 < 2$.

Source: the rule is that of B. Widrow and M. E. Hoff, *Adaptive switching circuits*, IRE WESCON
Convention Record, Part 4 (1960), 96–104. The mean of the error for Gaussian inputs is in substance
in A. Feuer and E. Weinstein, *Convergence analysis of LMS filters with uncorrelated Gaussian data*,
IEEE Transactions on Acoustics, Speech, and Signal Processing 33 (1985), 222–230. The statements for
independent coordinates are derived here. -/
theorem mean_error {ν τ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    {σ2 : ℝ} (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hτ : Integrable (fun v => v ^ 2) τ) (hτ1 : ∫ v, v ∂τ = 0)
    (η : ℝ) :
    (∀ (e₀ : Fin d → ℝ) t j, ∫ e, e j ∂(errorLaw η ν τ e₀ t) = (1 - η * σ2) ^ t * e₀ j) ∧
    (0 < d → 0 < σ2 → ((∀ (e₀ : Fin d → ℝ) j,
      Tendsto (fun t => ∫ e, e j ∂(errorLaw η ν τ e₀ t)) atTop (𝓝 0)) ↔
        0 < η * σ2 ∧ η * σ2 < 2)) := by
  refine ⟨fun e₀ t j => mean_closed hν hν1 hν2 hτ hτ1 η e₀ j t, fun hd hσ => ?_⟩
  constructor
  · intro h
    have h0 := h (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩
    simp only [mean_closed hν hν1 hν2 hτ hτ1, Pi.single_eq_same, mul_one,
      tendsto_pow_atTop_nhds_zero_iff, abs_lt] at h0
    constructor <;> linarith [h0.1, h0.2]
  · rintro ⟨h1, h2⟩ e₀ j
    simp only [mean_closed hν hν1 hν2 hτ hτ1]
    have h : |1 - η * σ2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    simpa using (tendsto_pow_atTop_nhds_zero_iff.2 h).mul_const (e₀ j)

/-- **For inputs with independent centred coordinates of variance $\sigma^2$ and fourth moment
$\kappa\sigma^4$ and a centred noise of variance $s^2$ independent of them, the mean squared error
after $t$ steps is $q^t |e_0|^2 + \eta^2 d \sigma^2 s^2 (1 + q + \dots + q^{t-1})$; for $d \ge 1$
and $\sigma^2 > 0$ it converges when $\eta\sigma^2 > 0$ and $\eta\sigma^2(d - 1 + \kappa) < 2$,
and tends to $\infty$ when $q \ge 1$, $s^2 > 0$ and $\eta \ne 0$.** Let the law $\nu$ of each
coordinate have a finite fourth moment, $\int x \, d\nu = 0$, $\int x^2 \, d\nu = \sigma^2$ and
$\int x^4 \, d\nu = \kappa\sigma^4$, and let the law $\tau$ of the noise have a finite second
moment, $\int v \, d\tau = 0$ and $\int v^2 \, d\tau = s^2$. Write
$q = 1 - 2\eta\sigma^2 + \eta^2\sigma^4(d - 1 + \kappa)$ and $|e|^2 = e \cdot e$. Then:
1. for every $t$, the mean of $|e|^2$ under the law of the error after $t$ steps is
   $q^t |e_0|^2 + \eta^2 d \sigma^2 s^2 \sum_{k < t} q^k$;
2. if $\sigma^2 > 0$, then $\kappa \ge 1$;
3. if $d \ge 1$ and $\sigma^2 > 0$, then $q < 1$ if and only if $\eta\sigma^2 > 0$ and
   $\eta\sigma^2(d - 1 + \kappa) < 2$;
4. if $d \ge 1$, $\sigma^2 > 0$, $\eta\sigma^2 > 0$ and $\eta\sigma^2(d - 1 + \kappa) < 2$, the mean
   squared error tends to $\eta d s^2/(2 - \eta\sigma^2(d - 1 + \kappa))$;
5. if $d \ge 1$, $\sigma^2 > 0$, $s^2 > 0$, $\eta \ne 0$ and $q \ge 1$, the mean squared error tends
   to $\infty$.

Source: the mean-square analysis for Gaussian inputs, $\kappa = 3$, is in substance in A. Feuer and
E. Weinstein, *Convergence analysis of LMS filters with uncorrelated Gaussian data*, IEEE
Transactions on Acoustics, Speech, and Signal Processing 33 (1985), 222–230. The form with $d$ and
$\kappa$ for independent coordinates and items 2 to 5 are derived here. -/
theorem second_moment {ν τ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    {σ2 κ s2 : ℝ} (hν : Integrable (fun x => x ^ 4) ν) (hν1 : ∫ x, x ∂ν = 0)
    (hν2 : ∫ x, x ^ 2 ∂ν = σ2) (hν4 : ∫ x, x ^ 4 ∂ν = κ * σ2 ^ 2)
    (hτ : Integrable (fun v => v ^ 2) τ) (hτ1 : ∫ v, v ∂τ = 0) (hτ2 : ∫ v, v ^ 2 ∂τ = s2)
    (η : ℝ) (e₀ : Fin d → ℝ) :
    (∀ t, ∫ e, e ⬝ᵥ e ∂(errorLaw η ν τ e₀ t) = growthFactor d η σ2 κ ^ t * (e₀ ⬝ᵥ e₀) +
      η ^ 2 * d * σ2 * s2 * ∑ k ∈ range t, growthFactor d η σ2 κ ^ k) ∧
    (0 < σ2 → 1 ≤ κ) ∧
    (0 < d → 0 < σ2 →
      (growthFactor d η σ2 κ < 1 ↔ 0 < η * σ2 ∧ η * σ2 * (d - 1 + κ) < 2)) ∧
    (0 < d → 0 < σ2 → 0 < η * σ2 → η * σ2 * (d - 1 + κ) < 2 →
      Tendsto (fun t => ∫ e, e ⬝ᵥ e ∂(errorLaw η ν τ e₀ t)) atTop
        (𝓝 (η * d * s2 / (2 - η * σ2 * (d - 1 + κ))))) ∧
    (0 < d → 0 < σ2 → 0 < s2 → η ≠ 0 → 1 ≤ growthFactor d η σ2 κ →
      Tendsto (fun t => ∫ e, e ⬝ᵥ e ∂(errorLaw η ν τ e₀ t)) atTop atTop) := by
  have hcl := second_closed hν hν1 hν2 hν4 hτ hτ1 hτ2 η e₀
  have hq : growthFactor d η σ2 κ - 1 = η * σ2 * (η * σ2 * (d - 1 + κ) - 2) := by
    unfold growthFactor
    ring
  have hm : ∀ {σ}, 0 < σ → σ = σ2 → 0 < d → 1 ≤ (d : ℝ) - 1 + κ := by
    intro σ hσ' he hd
    subst he
    have := one_le_kappa hν hν2 hν4 hσ'
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨hcl, one_le_kappa hν hν2 hν4, fun hd hσ => ?_, fun hd hσ ha hb => ?_,
    fun hd hσ hs hη hq1 => ?_⟩
  · have hm1 := hm hσ rfl hd
    constructor
    · intro h
      have hneg : η * σ2 * (η * σ2 * (d - 1 + κ) - 2) < 0 := by linarith
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · nlinarith
    · rintro ⟨h1, h2⟩
      have : η * σ2 * (η * σ2 * (d - 1 + κ) - 2) < 0 := mul_neg_of_pos_of_neg h1 (by linarith)
      linarith
  · have hm1 := hm hσ rfl hd
    have hq1 : growthFactor d η σ2 κ < 1 := by
      have : η * σ2 * (η * σ2 * (d - 1 + κ) - 2) < 0 := mul_neg_of_pos_of_neg ha (by linarith)
      linarith
    have hq0 : 0 ≤ growthFactor d η σ2 κ := by
      have hqm : growthFactor d η σ2 κ * ((d : ℝ) - 1 + κ) =
          (η * σ2 * (d - 1 + κ) - 1) ^ 2 + ((d : ℝ) - 1 + κ - 1) := by
        unfold growthFactor
        ring
      have : 0 ≤ growthFactor d η σ2 κ * ((d : ℝ) - 1 + κ) := by
        rw [hqm]
        nlinarith [sq_nonneg (η * σ2 * (d - 1 + κ) - 1)]
      exact nonneg_of_mul_nonneg_left this (by linarith)
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (e₀ ⬝ᵥ e₀)).add
      (((hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat).const_mul
        (η ^ 2 * d * σ2 * s2))
    have hval : 0 * (e₀ ⬝ᵥ e₀) + η ^ 2 * d * σ2 * s2 * (1 - growthFactor d η σ2 κ)⁻¹ =
        η * d * s2 / (2 - η * σ2 * (d - 1 + κ)) := by
      have hη : η ≠ 0 := by
        rintro rfl
        simp at ha
      have h2 : 2 - η * σ2 * (d - 1 + κ) ≠ 0 := by linarith
      rw [show 1 - growthFactor d η σ2 κ = η * σ2 * (2 - η * σ2 * (d - 1 + κ)) by
        linarith]
      field_simp
      ring
    rw [← hval]
    exact hlim.congr fun t => (hcl t).symm
  · have hc : 0 < η ^ 2 * d * σ2 * s2 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      have : 0 < η ^ 2 := by positivity
      positivity
    have hbound : ∀ t : ℕ, η ^ 2 * d * σ2 * s2 * t ≤ ∫ e, e ⬝ᵥ e ∂(errorLaw η ν τ e₀ t) := by
      intro t
      rw [hcl t]
      have hS : (t : ℝ) ≤ ∑ k ∈ range t, growthFactor d η σ2 κ ^ k := by
        calc (t : ℝ) = ∑ k ∈ range t, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun k _ => one_le_pow₀ hq1
      have h0 : 0 ≤ growthFactor d η σ2 κ ^ t * (e₀ ⬝ᵥ e₀) :=
        mul_nonneg (pow_nonneg (by linarith) t) (dot_self_nonneg e₀)
      nlinarith
    exact tendsto_atTop_mono hbound (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

end Cslib.MachineLearning.StochasticApproximation.LeastMeanSquaresStep
