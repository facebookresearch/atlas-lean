/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Tactic

/-!
# Tests for the multiplicative Chernoff bounds

* If the sum of independent variables in $[0, 1]$ has mean at most $10$, it reaches $20$ with
  probability at most $(e/4)^{10}$, and at most $e^{-10/3}$.
* If the mean is at least $10$, the sum falls to $5$ with probability at most $e^{-5/4}$.
* A law on $[0, 1]$ with mean $1/2$ has $\int e^{x} \, d\nu \le (1 + e)/2$.

The examples on sums assume $m$ independent measurable variables with values in $[0, 1]$ almost
surely on a probability space and a bound on the mean of their sum; the last example assumes a
probability measure on $[0, 1]$ with mean $1/2$.
-/

namespace MathlibExtTest.Probability.Concentration.MultiplicativeChernoff

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Concentration.MultiplicativeChernoff
open scoped unitInterval

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ} {Y : Fin m → Ω → ℝ}

/-- If the sum has mean at most $10$, it reaches $20$ with probability at most $(e/4)^{10}$ and at
most $e^{-10/3}$. -/
example (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) (hμ : ∫ ω, ∑ i, Y i ω ∂P ≤ 10) :
    P.real {ω | 20 ≤ ∑ i, Y i ω} ≤ (Real.exp 1 / 4) ^ 10 ∧
      P.real {ω | 20 ≤ ∑ i, Y i ω} ≤ Real.exp (-(10 / 3)) := by
  have h1 := measureReal_sum_ge_le_rpow hY hind h01 hμ (δ := 1) zero_le_one
  have h2 := measureReal_sum_ge_le_exp_div_three hY hind h01 hμ (δ := 1) zero_le_one le_rfl
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- If the mean is at least $10$, the sum falls to $5$ with probability at most $e^{-5/4}$. -/
example (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) (hμ : 10 ≤ ∫ ω, ∑ i, Y i ω ∂P) :
    P.real {ω | ∑ i, Y i ω ≤ 5} ≤ Real.exp (-(5 / 4)) := by
  have h := measureReal_sum_le_le hY hind h01 hμ (δ := 1 / 2) (by norm_num)
  norm_num at h
  exact h

/-- A law on $[0, 1]$ with mean $1/2$ has $\int e^{x} \, d\nu \le (1 + e)/2$. -/
example (ν : Measure I) [IsProbabilityMeasure ν] (h : ∫ x, (x : ℝ) ∂ν = 1 / 2) :
    ∫ x, Real.exp x ∂ν ≤ (1 + Real.exp 1) / 2 := by
  have := integral_exp_le ν 1
  rw [h] at this
  simp only [one_mul] at this
  linarith

end MathlibExtTest.Probability.Concentration.MultiplicativeChernoff
