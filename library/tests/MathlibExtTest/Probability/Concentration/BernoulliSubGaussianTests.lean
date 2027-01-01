/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.BernoulliSubGaussian
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Tests for the Bernoulli sub-Gaussian proxy

* For $p = 1/3$ the proxy is $1/(6 \log 2)$, with equality at $t = 2 \log 2$, and it lies
  above the variance $2/9$.
* For $p = 1/2$ the proxy is $1/4$.
* Edge cases: for $p = 0$ and $p = 1$ the proxy is $0$, and the exponential moment is $1$.
* A tail for two independent trials of probability $1/3$ on the space of sequences of trials.

Every hypothesis is proved.
-/

@[expose] public section

namespace MathlibExt.Probability.BernoulliSubGaussianTests

open Real MeasureTheory ProbabilityTheory MathlibExt.Probability.BernoulliSubGaussian
open scoped NNReal

-- The proxy for `p = 1/3`.
private lemma proxy_third : bernoulliProxy (1 / 3) = 1 / (6 * Real.log 2) := by
  rw [bernoulliProxy]
  split_ifs with h
  · norm_num at h
  · norm_num
    ring

-- For `p = 1/3`, the bound holds for every `t` and is attained at `t = 2 log 2`.
example : (∀ t : ℝ, 1 / 3 * exp (t * (2 / 3)) + 2 / 3 * exp (-(t * (1 / 3))) ≤
      exp (1 / (6 * Real.log 2) * t ^ 2 / 2)) ∧
    1 / 3 * exp (2 * Real.log 2 * (2 / 3)) + 2 / 3 * exp (-(2 * Real.log 2 * (1 / 3))) =
      exp (1 / (6 * Real.log 2) * (2 * Real.log 2) ^ 2 / 2) := by
  have h1 := (mgf_le (p := 1 / 3) (by norm_num) (by norm_num)).2
  have h2 := (bernoulliProxy_le_of_mgf_le (p := 1 / 3) (by norm_num) (by norm_num)).1
    (by norm_num)
  rw [proxy_third] at h1 h2
  have e : (1 - (1 : ℝ) / 3) / (1 / 3) = 2 := by norm_num
  rw [e] at h2
  refine ⟨fun t => ?_, ?_⟩
  · have := h1 t
    norm_num at this ⊢
    exact this
  · norm_num at h2 ⊢
    exact h2

-- For `p = 1/3`, the variance `2/9` is at most the proxy, which is at most `1/4`.
example : (2 : ℝ) / 9 ≤ 1 / (6 * Real.log 2) ∧ 1 / (6 * Real.log 2) ≤ 1 / 4 := by
  have h := bernoulliProxy_bounds.1 (1 / 3) (by norm_num) (by norm_num)
  rw [proxy_third] at h
  exact ⟨by linarith [h.1], h.2⟩

-- For `p = 1/2` the proxy is `1/4`.
example : bernoulliProxy (1 / 2) = 1 / 4 := by simp [bernoulliProxy]

-- For `p = 0` and `p = 1` the proxy is `0` and the exponential moment is `1`.
example (t : ℝ) : bernoulliProxy 0 = 0 ∧ bernoulliProxy 1 = 0 ∧
    0 * exp (t * (1 - 0)) + (1 - 0) * exp (-(t * 0)) = exp (bernoulliProxy 0 * t ^ 2 / 2) := by
  refine ⟨by simp [bernoulliProxy], by simp [bernoulliProxy], by simp [bernoulliProxy]⟩

/-! ### A tail on the space of sequences of trials -/

-- A trial of probability `1/3`.
private noncomputable def trial : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure trial := by
  unfold trial; infer_instance

-- The value of a trial.
private def val (b : Bool) : ℝ := if b then 1 else 0

-- Independent trials.
private noncomputable def P : Measure (ℕ → Bool) := Measure.infinitePi fun _ => trial

private instance : IsProbabilityMeasure P := by
  unfold P; infer_instance

private lemma measurable_val : Measurable val := measurable_of_countable val

private lemma prob_one (i : ℕ) : P.real {ω | val (ω i) = 1} = 1 / 3 := by
  have hset : {ω : ℕ → Bool | val (ω i) = 1} = (fun ω => ω i) ⁻¹' {true} := by
    ext ω; cases h : ω i <;> simp [val, h]
  rw [hset, measureReal_def, P, ← Measure.map_apply (measurable_pi_apply i)
    (measurableSet_singleton _), Measure.infinitePi_map_eval, ← measureReal_def, trial,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]

-- Two trials: the number of successes exceeds `2 (1/3 + 1/3)` with probability at most
-- `exp (-(2/3) log 2)`.
example : P.real {ω | (2 : ℕ) * (1 / 3 + 1 / 3 : ℝ) ≤ ∑ i ∈ Finset.range 2, val (ω i)} ≤
    exp (-(2 / 3 * Real.log 2)) := by
  have hind : iIndepFun (fun i (ω : ℕ → Bool) => val (ω i)) P :=
    iIndepFun_infinitePi (X := fun _ => val) fun _ => measurable_val
  have h := (measure_sum_ge_le hind (fun i => measurable_val.comp (measurable_pi_apply i))
    (fun i => Filter.Eventually.of_forall fun ω => by cases ω i <;> simp [val]) prob_one 2
    (by norm_num : (0 : ℝ) ≤ 1 / 3)).1
  refine h.trans (le_of_eq ?_)
  rw [proxy_third]
  congr 1
  push_cast
  field_simp
  ring

end MathlibExt.Probability.BernoulliSubGaussianTests
