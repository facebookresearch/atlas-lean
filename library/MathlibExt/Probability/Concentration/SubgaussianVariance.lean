/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.McDiarmidPi
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A sub-Gaussian variance proxy bounds the variance

If a real random variable `X` on a probability space has a sub-Gaussian moment-generating function
with parameter `c` (Mathlib's `HasSubgaussianMGF X c μ`: `E[exp (t X)] ≤ exp (c t² / 2)` for every
real `t`), then `X` has a finite second moment, `E[X²] ≤ c` and `Var X ≤ c`. Applied to
McDiarmid's inequality in sub-Gaussian form, this bounds the variance of a function with bounded
differences `c i` of independent coordinates by `(∑ i, c i ²) / 4`.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.memLp_two_and_integral_sq_le_and_variance_le`: the
  second-moment and variance bound.
* `ProbabilityTheory.memLp_two_and_variance_le_of_bounded_differences`: the variance of a function
  with bounded differences under a product of probability measures.

## Implementation notes

The finiteness of the second moment is Mathlib's `ProbabilityTheory.HasSubgaussianMGF.memLp`; what
is new is the bound. For `t ≠ 0`, the inequality `y² ≤ exp y + exp (-y) - 2` (from the series of
`cosh`) at `y = t X` and the bound on the moment-generating function at `t` and `-t` give
`t² E[X²] ≤ 2 (exp (c t² / 2) - 1) ≤ c t² exp (c t² / 2)`. Dividing by `t²` and letting `t → 0`
gives `E[X²] ≤ c`. The variance is at most the second moment. The mean is `0`
(`ProbabilityTheory.HasSubgaussianMGF.integral_eq_zero`), but the proof does not need it.

The two elementary inequalities `y² ≤ exp y + exp (-y) - 2` and `exp s - 1 ≤ s exp s` are also
private helpers of `CSLibExt.Crypto.Lattice.DiscreteGaussianMoments`, which a `MathlibExt` module
cannot import; a shared public lemma would serve both.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013 (not read; unverified), as background.
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989,
  London Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989,
  148–188 (not read; unverified), for the bounded-differences inequality.
-/

@[expose] public section

open MeasureTheory Real Filter Topology

open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

-- The pointwise inequality `y² ≤ exp y + exp (-y) - 2`, that is `cosh y ≥ 1 + y² / 2`.
private theorem sq_le_exp_add_exp_neg_sub_two (y : ℝ) : y ^ 2 ≤ exp y + exp (-y) - 2 := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity) :
      ∀ n ∉ Finset.range 2, 0 ≤ y ^ (2 * n) / ((2 * n).factorial : ℝ))
    (Real.hasSum_cosh y)
  simp [Finset.sum_range_succ, Real.cosh_eq] at h
  linarith

namespace HasSubgaussianMGF

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

-- For `t ≠ 0`, `E[X²] ≤ c exp (c t² / 2)`.
private theorem integral_sq_le_mul_exp [IsProbabilityMeasure μ] (h : HasSubgaussianMGF X c μ)
    {t : ℝ} (ht : t ≠ 0) :
    ∫ ω, X ω ^ 2 ∂μ ≤ c * exp (c * t ^ 2 / 2) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hsq : Integrable (fun ω => X ω ^ 2) μ := (h.memLp 2).integrable_sq
  have hpos := h.integrable_exp_mul t
  have hneg := h.integrable_exp_mul (-t)
  -- `t² E[X²] ≤ mgf t + mgf (-t) - 2`
  have hmono : ∫ ω, t ^ 2 * X ω ^ 2 ∂μ ≤
      ∫ ω, (exp (t * X ω) + exp ((-t) * X ω) - 2) ∂μ := by
    refine integral_mono (hsq.const_mul _) ((hpos.add hneg).sub (integrable_const 2))
      fun ω => ?_
    have := sq_le_exp_add_exp_neg_sub_two (t * X ω)
    simp only [neg_mul] at this ⊢
    nlinarith [this]
  rw [integral_const_mul, integral_sub (f := fun ω => exp (t * X ω) + exp ((-t) * X ω))
    (g := fun _ => (2 : ℝ)) (hpos.add hneg) (integrable_const 2), integral_add hpos hneg] at hmono
  have hm1 : ∫ ω, exp (t * X ω) ∂μ ≤ exp (c * t ^ 2 / 2) := h.mgf_le t
  have hm2 : ∫ ω, exp ((-t) * X ω) ∂μ ≤ exp (c * t ^ 2 / 2) := by
    have := h.mgf_le (-t)
    rwa [mgf, neg_sq] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  -- `exp s - 1 ≤ s exp s` with `s = c t² / 2`
  set s := (c : ℝ) * t ^ 2 / 2 with hs
  have hes : exp s - 1 ≤ s * exp s := by
    have h1 := add_one_le_exp (-s)
    have h2 : exp (-s) * exp s = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    nlinarith [exp_pos s]
  have key : t ^ 2 * ∫ ω, X ω ^ 2 ∂μ ≤ t ^ 2 * (c * exp s) := by
    have : t ^ 2 * (c * exp s) = 2 * (s * exp s) := by rw [hs]; ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_left key ht2

/-- **A sub-Gaussian variance proxy bounds the second moment and the variance.** Let $X$ be a real
random variable on a probability space and $c \ge 0$, and suppose that for every real $t$ the
variable $e^{tX}$ is integrable with $\mathbb{E}[e^{tX}] \le e^{c t^2 / 2}$. Then $X$ has a finite
second moment, $\mathbb{E}[X^2] \le c$, and the variance of $X$ is at most $c$.

Source: derived here. Background: S. Boucheron, G. Lugosi and P. Massart, *Concentration
Inequalities: A Nonasymptotic Theory of Independence*, Oxford University Press, 2013 (not read;
unverified). -/
theorem memLp_two_and_integral_sq_le_and_variance_le [IsProbabilityMeasure μ]
    (h : HasSubgaussianMGF X c μ) :
    MemLp X 2 μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ c ∧ variance X μ ≤ c := by
  have hsq : ∫ ω, X ω ^ 2 ∂μ ≤ c := by
    -- let `t → 0` in `E[X²] ≤ c exp (c t² / 2)`, `t ≠ 0`
    have hlim : Tendsto (fun t : ℝ => (c : ℝ) * exp (c * t ^ 2 / 2)) (𝓝[≠] 0) (𝓝 c) := by
      have hc : Continuous fun t : ℝ => (c : ℝ) * exp (c * t ^ 2 / 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht =>
      h.integral_sq_le_mul_exp ht)
  refine ⟨h.memLp 2, hsq, ?_⟩
  refine (variance_le_expectation_sq h.aestronglyMeasurable).trans ?_
  simpa only [Pi.pow_apply] using hsq

end HasSubgaussianMGF

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, Ω i) → ℝ} {c : Fin n → ℝ≥0}

/-- **Variance of a function with bounded differences.** Let $\mu_0, \dots, \mu_{n-1}$ be
probability measures on measurable spaces $\Omega_0, \dots, \Omega_{n-1}$ and $\mu$ their product
measure on $\prod_{i<n} \Omega_i$, let $c_0, \dots, c_{n-1} \ge 0$, and let
$f : \prod_{i<n} \Omega_i \to \mathbb{R}$ be measurable with $|f(x') - f(x)| \le c_i$ whenever
$x'$ is obtained from $x$ by changing its $i$-th coordinate only. Then $f$ has a finite second
moment under $\mu$ and its variance under $\mu$ is at most $\frac14 \sum_{i<n} c_i^2$.

Source: the bound applies McDiarmid's bounded-differences inequality: C. McDiarmid, *On the method
of bounded differences*, Surveys in Combinatorics 1989, London Mathematical Society Lecture Note
Series 141, Cambridge University Press, 1989, 148–188 (not read; unverified). The variance bound is
derived here. -/
theorem memLp_two_and_variance_le_of_bounded_differences (hf : Measurable f)
    (hfc : ∀ x i y, |f (Function.update x i y) - f x| ≤ c i) :
    MemLp f 2 (Measure.pi μ) ∧ variance f (Measure.pi μ) ≤ (∑ i, (c i : ℝ) ^ 2) / 4 := by
  obtain ⟨hmem, -, hvar⟩ := HasSubgaussianMGF.memLp_two_and_integral_sq_le_and_variance_le
    (hasSubgaussianMGF_sub_integral_of_bounded_differences (μ := μ) hf hfc)
  have hsum : ((∑ i, c i ^ 2 / 4 : ℝ≥0) : ℝ) = (∑ i, (c i : ℝ) ^ 2) / 4 := by
    push_cast
    rw [Finset.sum_div]
  refine ⟨?_, ?_⟩
  · convert hmem.add (memLp_const (μ := Measure.pi μ) (∫ y, f y ∂Measure.pi μ)) using 1
    funext x
    simp
  · rw [variance_sub_const hf.aestronglyMeasurable, hsum] at hvar
    exact hvar

end ProbabilityTheory
