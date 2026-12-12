/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BinomialPoissonLimit

/-!
# Tests for the Poisson limit of binomial point probabilities

The binomial laws with `n` trials and success probability `1 / (n + 1)` have point
probabilities converging to those of the Poisson law of rate `1`, and those with `2n` trials and
the same success probability to those of the Poisson law of rate `2`, a number of trials other
than the index.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal unitInterval

namespace MathlibExtTest.Probability.BinomialPoissonLimit

/-- The success probability `1 / (n + 1)` in `[0, 1]`. -/
noncomputable def pInv (n : ℕ) : I :=
  ⟨1 / (n + 1), by positivity, by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

/-- `Bin(n, 1 / (n + 1)){k} → e^{-1} / k!`. -/
theorem tendsto_binomial_pInv (k : ℕ) :
    Tendsto (fun n => (binomial n (pInv n)).real {k}) atTop
      (𝓝 ((poissonMeasure 1).real {k})) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_binomial_real_singleton_poisson (N := fun n => n) h0 ?_ k
  · have h : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    change (1 : ℝ) - 1 / ((n : ℝ) + 1) = (n : ℝ) * (1 / ((n : ℝ) + 1))
    field_simp
    ring

/-- `Bin(2n, 1 / (n + 1)){k} → e^{-2} 2ᵏ / k!`: the number of trials `2n` differs from the index. -/
theorem tendsto_binomial_two_mul_pInv (k : ℕ) :
    Tendsto (fun n => (binomial (2 * n) (pInv n)).real {k}) atTop
      (𝓝 ((poissonMeasure 2).real {k})) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_binomial_real_singleton_poisson (N := fun n => 2 * n) h0 ?_ k
  have h : Tendsto (fun n : ℕ => (2 : ℝ) - 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 - 2 * 0)) :=
    tendsto_const_nhds.sub (h0.const_mul 2)
  rw [mul_zero, sub_zero] at h
  rw [NNReal.coe_ofNat]
  refine h.congr fun n => ?_
  change (2 : ℝ) - 2 * (1 / ((n : ℝ) + 1)) = ((2 * n : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))
  push_cast
  field_simp
  ring

end MathlibExtTest.Probability.BinomialPoissonLimit
