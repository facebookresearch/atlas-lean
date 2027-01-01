/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.BernsteinMaximal

/-!
# Tests for the maximal Bernstein inequalities

* Bernstein's inequality at one time follows from the maximal form, at the last time.
* The lower tail of a sum of nonnegative variables at one time follows the same way.

The examples assume independent measurable variables under a probability measure: centered with
$|Y_i| \le M$, $M > 0$, for the first, nonnegative with finite second moments for the second, a
total second moment at most $V$, $V > 0$, and $x \ge 0$.
-/

namespace MathlibExtTest.Probability.Concentration.BernsteinMaximal

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bernstein's inequality at the time $n$. -/
example {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P) (hYm : ∀ i, Measurable (Y i)) {M V x : ℝ}
    (hM : 0 < M) (hV : 0 < V) (hx : 0 ≤ x) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ M) (n : ℕ) (hvar : ∑ i ∈ range n, ∫ ω, Y i ω ^ 2 ∂P ≤ V) :
    P.real {ω | sqrt (2 * V * x) + M * x / 3 ≤ ∑ i ∈ range n, Y i ω} ≤ exp (-x) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (measureReal_exists_sqrt_add_le_sum_le hind hYm hM hV hx hmean hbdd n hvar)
  exact fun ω hω => ⟨n, le_rfl, hω⟩

/-- The lower tail at the time $n$. -/
example {Z : ℕ → Ω → ℝ} (hind : iIndepFun Z P) (hZm : ∀ i, Measurable (Z i))
    (hZ0 : ∀ i, 0 ≤ᵐ[P] Z i) (hZ2 : ∀ i, MemLp (Z i) 2 P) {V x : ℝ} (hV : 0 < V) (hx : 0 ≤ x)
    (n : ℕ) (hvar : ∑ i ∈ range n, ∫ ω, Z i ω ^ 2 ∂P ≤ V) :
    P.real {ω | ∑ i ∈ range n, Z i ω ≤ ∑ i ∈ range n, ∫ ω', Z i ω' ∂P - sqrt (2 * V * x)} ≤
      exp (-x) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (measureReal_exists_sum_le_sub_le_of_nonneg hind hZm hZ0 hZ2 hV hx n hvar)
  exact fun ω hω => ⟨n, le_rfl, hω⟩

end MathlibExtTest.Probability.Concentration.BernsteinMaximal
