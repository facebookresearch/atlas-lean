/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The per-token estimate of the KL penalty

Let $\pi$ and $\pi_{\mathrm{ref}}$ be probability mass functions on a finite set $Y$. For a
response $y$ with $\pi(y) > 0$, let $u(y) = \pi_{\mathrm{ref}}(y) / \pi(y)$. The estimate
$k_3(y) = u(y) - \log u(y) - 1$ of the Kullback–Leibler divergence
$\mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}})$ from a single sample $y$ of $\pi$ is the per-token
estimate of the KL penalty credited in the references below. Compared with the plain estimate
$-\log u(y)$, whose mean under $\pi$ is the divergence when $\pi$ charges only responses that
$\pi_{\mathrm{ref}}$ charges, it adds $u(y) - 1$:

* $k_3(y) \ge 0$ whenever $\pi(y) > 0$ and $\pi_{\mathrm{ref}}(y) > 0$, with equality exactly when
  $\pi(y) = \pi_{\mathrm{ref}}(y)$, since $\log u \le u - 1$;
* when $\pi$ charges only responses that $\pi_{\mathrm{ref}}$ charges, the mean of $k_3$ under
  $\pi$ is $\mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}}) - \pi_{\mathrm{ref}}(\{y : \pi(y) = 0\})$,
  as the mean of $u - 1$ is $-\pi_{\mathrm{ref}}(\{y : \pi(y) = 0\})$;
* so the estimate is unbiased exactly when, moreover, $\pi_{\mathrm{ref}}$ charges only responses
  that $\pi$ charges, and otherwise its mean is smaller than the divergence.

## Implementation notes

The estimate is defined at every response, with $x / 0 = 0$ and $\log 0 = 0$, so that it is $-1$
at a response $y$ with $\pi(y) = 0$ or $\pi_{\mathrm{ref}}(y) = 0$. The responses with
$\pi(y) = 0$ have weight $0$ in every mean under $\pi$, and the results on means assume that
$\pi(y) = 0$ whenever $\pi_{\mathrm{ref}}(y) = 0$, so that the divergence is finite.

## References

* [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and
  D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*
  (preprint, arXiv:2402.03300v3, §4.1.1, equation (4))
  (not read; unverified)][shao2024deepseekmath], for the estimate.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards

open MeasureTheory InformationTheory
open scoped ENNReal

variable {Y : Type*}

/-- **The per-token KL estimate.** Let $Y$ be a set and $\pi$ and $\pi_{\mathrm{ref}}$ probability
mass functions on $Y$. For a response $y$, let $u(y) = \pi_{\mathrm{ref}}(y) / \pi(y)$. The estimate
at $y$ of the Kullback–Leibler divergence of $\pi$ from $\pi_{\mathrm{ref}}$ is

$$k_3(y) = u(y) - \log u(y) - 1,$$

with the natural logarithm and the conventions $x / 0 = 0$ and $\log 0 = 0$, so that $k_3(y) = -1$
when $\pi(y) = 0$ or $\pi_{\mathrm{ref}}(y) = 0$.

Source: the estimate is that of [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models* (preprint, arXiv:2402.03300v3, §4.1.1, equation (4))
(not read; unverified)][shao2024deepseekmath], for responses that both distributions charge. -/
noncomputable def klEstimate (π πref : PMF Y) (y : Y) : ℝ :=
  (πref y).toReal / (π y).toReal - Real.log ((πref y).toReal / (π y).toReal) - 1

/-- **The per-token KL estimate is nonnegative.** Let $Y$ be a set, $\pi$ and $\pi_{\mathrm{ref}}$
probability mass functions on $Y$, and $y$ a response with $\pi(y) > 0$ and $\pi_{\mathrm{ref}}(y) >
0$. Then the estimate $k_3(y) = u - \log u - 1$, where $u = \pi_{\mathrm{ref}}(y) / \pi(y)$ and
$\log$ is the natural logarithm, satisfies $k_3(y) \ge 0$.

Source: the estimate is that of [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models* (preprint, arXiv:2402.03300v3, §4.1.1, equation (4))
(not read; unverified)][shao2024deepseekmath]; its nonnegativity is derived here. -/
theorem klEstimate_nonneg {π πref : PMF Y} {y : Y} (hπ : π y ≠ 0) (hπref : πref y ≠ 0) :
    0 ≤ klEstimate π πref y := by
  have hu : 0 < (πref y).toReal / (π y).toReal :=
    div_pos (ENNReal.toReal_pos hπref (πref.apply_ne_top y))
      (ENNReal.toReal_pos hπ (π.apply_ne_top y))
  have := Real.log_le_sub_one_of_pos hu
  unfold klEstimate
  linarith

/-- **The per-token KL estimate vanishes exactly where the two distributions agree.** Let $Y$ be a
set, $\pi$ and $\pi_{\mathrm{ref}}$ probability mass functions on $Y$, and $y$ a response with
$\pi(y) > 0$ and $\pi_{\mathrm{ref}}(y) > 0$. Then the estimate $k_3(y) = u - \log u - 1$, where
$u = \pi_{\mathrm{ref}}(y) / \pi(y)$ and $\log$ is the natural logarithm, is $0$ if and only if
$\pi(y) = \pi_{\mathrm{ref}}(y)$.

Source: the estimate is that of [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models* (preprint, arXiv:2402.03300v3, §4.1.1, equation (4))
(not read; unverified)][shao2024deepseekmath]; the equality case is derived here. -/
theorem klEstimate_eq_zero_iff {π πref : PMF Y} {y : Y} (hπ : π y ≠ 0) (hπref : πref y ≠ 0) :
    klEstimate π πref y = 0 ↔ π y = πref y := by
  have ha : 0 < (π y).toReal := ENNReal.toReal_pos hπ (π.apply_ne_top y)
  have hb : 0 < (πref y).toReal := ENNReal.toReal_pos hπref (πref.apply_ne_top y)
  have hu : 0 < (πref y).toReal / (π y).toReal := div_pos hb ha
  unfold klEstimate
  constructor
  · intro h
    by_contra hne
    have hu1 : (πref y).toReal / (π y).toReal ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq ha.ne']
      exact fun h' => hne ((ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top y)
        (πref.apply_ne_top y)).1 h'.symm)
    have := Real.log_lt_sub_one_of_pos hu hu1
    linarith
  · intro h
    rw [h, div_self hb.ne', Real.log_one]
    ring

-- The probability under `π_ref` of the responses that `π` does not charge is `0` exactly when
-- `π_ref` charges only responses that `π` charges.
private theorem toReal_toOuterMeasure_eq_zero_iff {π πref : PMF Y} :
    (πref.toOuterMeasure {y | π y = 0}).toReal = 0 ↔ ∀ y, π y = 0 → πref y = 0 := by
  have hle : πref.toOuterMeasure {y | π y = 0} ≤ 1 := (measure_mono (Set.subset_univ _)).trans
    ((πref.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)).le
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top hle),
    PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  refine forall_congr' fun y => ?_
  rw [PMF.mem_support_iff, Set.mem_ofPred_eq]
  tauto

variable [Fintype Y]

private theorem sum_toReal_eq_one (q : PMF Y) : ∑ y, (q y).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => q.apply_ne_top y, h, ENNReal.toReal_one]

-- The probability of a set, as a real number, is the sum of the probabilities of its elements.
private theorem toReal_toOuterMeasure_eq_sum (q : PMF Y) (s : Set Y) :
    (q.toOuterMeasure s).toReal = ∑ y, s.indicator (fun y => (q y).toReal) y := by
  have hne : ∀ y ∈ Finset.univ, s.indicator q y ≠ ∞ := fun y _ => by
    unfold Set.indicator
    split_ifs
    · exact q.apply_ne_top y
    · exact ENNReal.zero_ne_top
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.toReal_zero]

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- The plain estimate `-log u` has mean `KL(π ‖ π_ref)` under `π` when `π ≪ π_ref`: main's
-- `InformationTheory.toReal_klDiv_toMeasure`, with `log (π / π_ref)` written as
-- `-log (π_ref / π)`. Kept as API, without a page of its own.
theorem sum_mul_neg_log_div_eq_toReal_klDiv {π πref : PMF Y} (h : ∀ y, πref y = 0 → π y = 0) :
    ∑ y, (π y).toReal * -Real.log ((πref y).toReal / (π y).toReal) =
      (klDiv π.toMeasure πref.toMeasure).toReal := by
  rw [toReal_klDiv_toMeasure h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Real.log_inv, inv_div]

/-- **Bias of the per-token KL estimate.** Let $Y$ be a finite set with a σ-algebra in which every
singleton is measurable, and $\pi$ and $\pi_{\mathrm{ref}}$ probability mass functions on $Y$ such
that $\pi(y) = 0$ whenever $\pi_{\mathrm{ref}}(y) = 0$, and let $\mathrm{KL}(\pi \,\|\,
\pi_{\mathrm{ref}})$ be the Kullback–Leibler divergence of their laws, taken as a real number. For a
response $y$, let $k_3(y) = u(y) - \log u(y) - 1$ with $u(y) = \pi_{\mathrm{ref}}(y) / \pi(y)$, the
natural logarithm and the conventions $x / 0 = 0$ and $\log 0 = 0$. Then the mean of $k_3$ under
$\pi$ is

$$\sum_{y \in Y} \pi(y)\, k_3(y) = \mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}}) -
  \pi_{\mathrm{ref}}(\{y : \pi(y) = 0\}),$$

the divergence minus the probability under $\pi_{\mathrm{ref}}$ of the responses that $\pi$ does not
charge.

Source: the estimate is that of [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models* (preprint, arXiv:2402.03300v3, §4.1.1, equation (4))
(not read; unverified)][shao2024deepseekmath]; its mean is derived here. -/
theorem sum_mul_klEstimate {π πref : PMF Y} (h : ∀ y, πref y = 0 → π y = 0) :
    ∑ y, (π y).toReal * klEstimate π πref y =
      (klDiv π.toMeasure πref.toMeasure).toReal -
        (πref.toOuterMeasure {y | π y = 0}).toReal := by
  have hterm : ∀ y, (π y).toReal * klEstimate π πref y =
      ((πref y).toReal - {y | π y = 0}.indicator (fun y => (πref y).toReal) y) +
        (π y).toReal * Real.log ((π y).toReal / (πref y).toReal) - (π y).toReal := by
    intro y
    by_cases h0 : π y = 0
    · rw [Set.indicator_of_mem (show y ∈ {y | π y = 0} from h0), h0]
      simp
    · have hr : πref y ≠ 0 := fun hr => h0 (h y hr)
      have ha : 0 < (π y).toReal := ENNReal.toReal_pos h0 (π.apply_ne_top y)
      have hb : 0 < (πref y).toReal := ENNReal.toReal_pos hr (πref.apply_ne_top y)
      rw [Set.indicator_of_notMem (show y ∉ {y | π y = 0} from h0), klEstimate,
        Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
      field_simp
      ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_toReal_eq_one, sum_toReal_eq_one,
    ← toReal_toOuterMeasure_eq_sum, ← toReal_klDiv_toMeasure h]
  ring

/-- **The per-token KL estimate is biased low.** Let $Y$ be a finite set with a σ-algebra in which
every singleton is measurable, and $\pi$ and $\pi_{\mathrm{ref}}$ probability mass functions on $Y$
such that $\pi(y) = 0$ whenever $\pi_{\mathrm{ref}}(y) = 0$, and let $\mathrm{KL}(\pi \,\|\,
\pi_{\mathrm{ref}})$ be the Kullback–Leibler divergence of their laws, taken as a real number. For a
response $y$, let $k_3(y) = u(y) - \log u(y) - 1$ with $u(y) = \pi_{\mathrm{ref}}(y) / \pi(y)$, the
natural logarithm and the conventions $x / 0 = 0$ and $\log 0 = 0$. Then

$$\sum_{y \in Y} \pi(y)\, k_3(y) \le \mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}}),$$

with equality if and only if $\pi_{\mathrm{ref}}(y) = 0$ whenever $\pi(y) = 0$.

Source: the estimate is that of [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models* (preprint, arXiv:2402.03300v3, §4.1.1, equation (4))
(not read; unverified)][shao2024deepseekmath]; the inequality and its equality case are derived
here. -/
theorem sum_mul_klEstimate_le {π πref : PMF Y} (h : ∀ y, πref y = 0 → π y = 0) :
    ∑ y, (π y).toReal * klEstimate π πref y ≤ (klDiv π.toMeasure πref.toMeasure).toReal ∧
      (∑ y, (π y).toReal * klEstimate π πref y = (klDiv π.toMeasure πref.toMeasure).toReal ↔
        ∀ y, π y = 0 → πref y = 0) := by
  rw [sum_mul_klEstimate h]
  exact ⟨sub_le_self _ ENNReal.toReal_nonneg,
    by rw [sub_eq_self, toReal_toOuterMeasure_eq_zero_iff]⟩

/-- **The per-token KL estimate is unbiased when the supports agree.** Let $Y$ be a finite set with
a σ-algebra in which every singleton is measurable, and $\pi$ and $\pi_{\mathrm{ref}}$ probability
mass functions on $Y$ that charge the same responses: $\pi(y) = 0$ if and only if
$\pi_{\mathrm{ref}}(y) = 0$. For a response $y$, let $k_3(y) = u(y) - \log u(y) - 1$ with $u(y) =
\pi_{\mathrm{ref}}(y) / \pi(y)$, the natural logarithm and the conventions $x / 0 = 0$ and $\log 0 =
0$. Then the Kullback–Leibler divergence $\mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}})$ of their laws
is finite and equal to the mean of $k_3$ under $\pi$:

$$\mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}}) = \sum_{y \in Y} \pi(y)\, k_3(y).$$

Source: the estimate is that of [Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M.
Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in
Open Language Models* (preprint, arXiv:2402.03300v3, §4.1.1, equation (4))
(not read; unverified)][shao2024deepseekmath]; its unbiasedness under equal supports is derived
here. -/
theorem klDiv_eq_ofReal_sum_mul_klEstimate {π πref : PMF Y} (h : ∀ y, πref y = 0 → π y = 0)
    (h' : ∀ y, π y = 0 → πref y = 0) :
    klDiv π.toMeasure πref.toMeasure =
      ENNReal.ofReal (∑ y, (π y).toReal * klEstimate π πref y) := by
  rw [((sum_mul_klEstimate_le h).2).2 h', ENNReal.ofReal_toReal
    (klDiv_ne_top (toMeasure_absolutelyContinuous h) Integrable.of_finite)]

end Cslib.MachineLearning.VerifiableRewards
