/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.NonlinearTemporalDifference

/-!
# Temporal differences with a nonlinear parametrization: tests

* `γ = 9/10`, `ε = 1/20`, `λ = √3/2`: `λγ√3 = 27/20 > 31/200 = ε(4 - γ)`, so the iteration with
  the chain that moves to the previous state tends to `+∞`, and the mean squared value too.
* The same parameters with the chain that moves to the next state: the iteration tends to `-∞`
  and the values tend to `0`.
* `λ = 0`: the values do not turn, and the iteration tends to `-∞` for the first chain.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.MDP.NonlinearTemporalDifferenceTests

open Real Filter Finset Topology Cslib.Algorithms.Lean.MarkovDecision

-- The parameters of the divergent example satisfy the condition of divergence.
theorem divergence_condition :
    (1 / 20 : ℝ) * (4 - 9 / 10) < √3 / 2 * (9 / 10) * √3 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

-- The divergent example: the iteration and the mean squared value tend to `+∞`.
example (α θ : ℕ → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (hα : Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop)
    (hθ : ∀ n, θ (n + 1) = θ n + α n *
      expectedTDDirection (rotationChain (-1)) (9 / 10) (spiralValue (1 / 20) (√3 / 2)) (θ n)) :
    Tendsto θ atTop atTop ∧
      Tendsto (fun n ↦ 1 / 3 * ∑ s, spiralValue (1 / 20) (√3 / 2) (θ n) s ^ 2) atTop atTop :=
  (spiral_expectedTD_diverges (9 / 10) (1 / 20) (√3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by positivity)).2.2.2.1 divergence_condition α θ hα0 hα hθ

-- The other orientation: the iteration tends to `-∞` and the values tend to `0`.
example (α θ : ℕ → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (hα : Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop)
    (hθ : ∀ n, θ (n + 1) = θ n + α n *
      expectedTDDirection (rotationChain 1) (9 / 10) (spiralValue (1 / 20) (√3 / 2)) (θ n)) :
    Tendsto θ atTop atBot ∧
      ∀ s, Tendsto (fun n ↦ spiralValue (1 / 20) (√3 / 2) (θ n) s) atTop (𝓝 0) :=
  (spiral_expectedTD_diverges (9 / 10) (1 / 20) (√3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by positivity)).2.2.2.2.2 α θ hα0 hα hθ

-- Values that do not turn: the iteration tends to `-∞` for the first chain.
example (α θ : ℕ → ℝ) (hα0 : ∀ n, 0 ≤ α n)
    (hα : Tendsto (fun N ↦ ∑ n ∈ range N, α n) atTop atTop)
    (hθ : ∀ n, θ (n + 1) = θ n + α n *
      expectedTDDirection (rotationChain (-1)) (9 / 10) (spiralValue (1 / 20) 0) (θ n)) :
    Tendsto θ atTop atBot ∧ ∀ s, Tendsto (fun n ↦ spiralValue (1 / 20) 0 (θ n) s) atTop (𝓝 0) :=
  (spiral_expectedTD_diverges (9 / 10) (1 / 20) 0 (by norm_num) (by norm_num) (by norm_num)
    le_rfl).2.2.2.2.1 (by norm_num) α θ hα0 hα hθ

-- At `θ = 0` the direction of the divergent example is positive.
example :
    0 < expectedTDDirection (rotationChain (-1)) (9 / 10) (spiralValue (1 / 20) (√3 / 2)) 0 := by
  rw [((spiral_expectedTD_diverges (9 / 10) (1 / 20) (√3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by positivity)).2.2.1.1 0)]
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have : 0 < √3 / 2 * (9 / 10) * √3 / 4 - 1 / 20 * (1 - 9 / 10 / 4) := by nlinarith
  positivity

end CSLibExtTest.Algorithms.Lean.MDP.NonlinearTemporalDifferenceTests
