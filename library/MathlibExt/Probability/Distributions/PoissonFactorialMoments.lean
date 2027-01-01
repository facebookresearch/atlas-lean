/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Probability.HasLaw
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Factorial moments of the Poisson law

For a random variable $Z$ with the Poisson law of mean $\lambda \ge 0$ and $k \in \mathbb{N}$, the
falling factorial $(Z)_k = Z(Z-1)\cdots(Z-k+1)$ is integrable and has mean $\lambda^k$.

## Main statement

* `MathlibExt.Probability.poisson_factorial_moments`: integrability of $(Z)_k$ and
  $\mathbb{E}[(Z)_k] = \lambda^k$.

## References

* [M. J. Zhang, V. Ntranos and D. Tse, *Determining sequencing depth in a single-cell RNA-seq
  experiment* (Supplementary Information, Supplementary Note 5, Section 5.1, Fact 1,
  p. 34)][zhang2020sequencing] (not read; unverified)
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Nat

namespace MathlibExt.Probability

/-- The Poisson weights times the $k$-th falling factorial sum to $r^k$. The Domains library has
the same series as
`MathlibExt.Biology.Dynamics.StochasticCRNRegeneration.hasSum_poisson_mul_descFactorial`, which
this library may not import. -/
private lemma hasSum_poisson_mul_descFactorial (r : ℝ≥0) (k : ℕ) :
    HasSum (fun n : ℕ ↦ Real.exp (-r) * r ^ n / n ! * (n.descFactorial k : ℝ)) ((r : ℝ) ^ k) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ range k, Real.exp (-r) * r ^ i / i ! * (i.descFactorial k : ℝ) = 0 :=
    sum_eq_zero fun i hi ↦ by simp [Nat.descFactorial_eq_zero_iff_lt.2 (mem_range.1 hi)]
  rw [hzero, sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ k)
  rw [mul_one] at h
  convert h using 1
  funext n
  have hfac : ((n ! : ℕ) : ℝ) * ((n + k).descFactorial k : ℝ) = ((n + k)! : ℝ) := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hn : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hnk : (((n + k)! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← hfac, pow_add]
  field_simp

/-- **Factorial moments of the Poisson law.** Let $\lambda \ge 0$, let $Z$ be a random variable
with the Poisson law of mean $\lambda$, $\mathbb{P}(Z = n) = e^{-\lambda} \lambda^n / n!$ for
$n \in \mathbb{N}$, and let $k \in \mathbb{N}$. The $k$-th falling factorial
$(Z)_k = Z(Z-1)\cdots(Z-k+1)$, with $(Z)_0 = 1$, is integrable and

$$
\mathbb{E}\big[(Z)_k\big] = \lambda^k,
$$

with the convention $0^0 = 1$, so that for $\lambda = 0$ the value is $1$ at $k = 0$ and $0$ for
$k \ge 1$.

The page adds the case $k = 0$ and the convention at $\lambda = 0$.

Source: as stated on the repository page
`graph/roadmap/Probability/distributions/discrete/poisson-laws-and-binomial-thinning/`
`moments-kernels-and-identifiability-of-the-poiss/factorial-moments-of-the-poisson-law.md`,
which credits [M. J. Zhang, V. Ntranos and D. Tse, *Determining sequencing depth in a
single-cell RNA-seq experiment* (Supplementary Information, Supplementary Note 5, Section 5.1,
Fact 1, p. 34)][zhang2020sequencing] for a Poisson variable of rate $\lambda$ (not read;
unverified). -/
theorem poisson_factorial_moments {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} {lam : ℝ≥0}
    (hZ : HasLaw Z (PoissonWeakConvergence.poissonProbMeasure lam : Measure ℝ) P) (k : ℕ) :
    Integrable (fun ω ↦ ∏ i ∈ range k, (Z ω - i)) P ∧
      ∫ ω, ∏ i ∈ range k, (Z ω - i) ∂P = (lam : ℝ) ^ k := by
  set f : ℝ → ℝ := fun x ↦ ∏ i ∈ range k, (x - i) with hf_def
  have hf : Continuous f := by fun_prop
  have hcast : ∀ n : ℕ, f n = (n.descFactorial k : ℝ) := fun n ↦ by
    simp only [hf_def]
    rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]
  have hlaw : (PoissonWeakConvergence.poissonProbMeasure lam : Measure ℝ) =
      (poissonMeasure lam).map (Nat.cast : ℕ → ℝ) := rfl
  have hint : Integrable (f ∘ (Nat.cast : ℕ → ℝ)) (poissonMeasure lam) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Function.comp_def, hcast] using (hasSum_poisson_mul_descFactorial lam k).summable
  have hint_law : Integrable f (PoissonWeakConvergence.poissonProbMeasure lam : Measure ℝ) := by
    rw [hlaw, integrable_map_measure hf.aestronglyMeasurable measurable_from_nat.aemeasurable]
    exact hint
  refine ⟨hZ.integrable_comp hint_law, ?_⟩
  have h := hZ.integral_comp hf.aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [hf_def] at h
  rw [h, hlaw, integral_map measurable_from_nat.aemeasurable hf.aestronglyMeasurable,
    integral_poissonMeasure' (f := fun n : ℕ ↦ f n) hint]
  simpa [Function.comp_def, hcast, smul_eq_mul] using
    (hasSum_poisson_mul_descFactorial lam k).tsum_eq

end MathlibExt.Probability
