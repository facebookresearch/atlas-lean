/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KolmogorovConverseMaximal
import Mathlib.Tactic.Linarith

/-!
# Tests for Kolmogorov's converse maximal inequality

* If `c ≥ 0` and the variance of `S n` is at least `4 (t + c) ^ 2`, some partial sum reaches `t`
  with probability at least `3 / 4`.
* The probability that all partial sums stay below `t` is at most `(t + c) ^ 2 / Var (S n)`.
-/

namespace MathlibExtTest.Probability.KolmogorovConverseMaximal

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {X : ℕ → Ω → ℝ} {c t : ℝ}

-- A large variance forces some partial sum to reach `t` with probability at least `3 / 4`.
example (hmeas : ∀ i < n, Measurable (X i)) (hindep : iIndepFun (fun i : Fin n => X i) P)
    (hmean : ∀ i < n, ∫ ω, X i ω ∂P = 0) (hbdd : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ c) (ht : 0 < t)
    (hc : 0 ≤ c) (hV : 4 * (t + c) ^ 2 ≤ variance (fun ω => ∑ i ∈ range n, X i ω) P) :
    3 / 4 ≤ P.real {ω | ∃ k ≤ n, t ≤ |∑ i ∈ range k, X i ω|} := by
  have htc : 0 < (t + c) ^ 2 := by positivity
  have hpos : 0 < variance (fun ω => ∑ i ∈ range n, X i ω) P := by linarith
  have h := (kolmogorov_converse_maximal_inequality hmeas hindep hmean hbdd t).2 hpos
  have hq : (t + c) ^ 2 / variance (fun ω => ∑ i ∈ range n, X i ω) P ≤ 1 / 4 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

-- The probability that all partial sums stay below `t`, bounded by `(t + c) ^ 2 / Var (S n)`.
example (hmeas : ∀ i < n, Measurable (X i)) (hindep : iIndepFun (fun i : Fin n => X i) P)
    (hmean : ∀ i < n, ∫ ω, X i ω ∂P = 0) (hbdd : ∀ i < n, ∀ᵐ ω ∂P, |X i ω| ≤ c)
    (hpos : 0 < variance (fun ω => ∑ i ∈ range n, X i ω) P) :
    P.real {ω | ∀ k ≤ n, |∑ i ∈ range k, X i ω| < t} ≤
      (t + c) ^ 2 / variance (fun ω => ∑ i ∈ range n, X i ω) P := by
  rw [le_div_iff₀ hpos, mul_comm]
  exact (kolmogorov_converse_maximal_inequality hmeas hindep hmean hbdd t).1

end MathlibExtTest.Probability.KolmogorovConverseMaximal
