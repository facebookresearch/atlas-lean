/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OfflineLinearLowerBound
import Mathlib.Tactic.NormNum

/-!
# Tests for the offline evaluation lower bound

* With one level, the action values are the mean rewards.
* With `d̂ = 1` and one level, so features in `ℝ²`, no estimator from one sample succeeds with
  probability at least `9 / 10` on both instances of the lower bound.
* With `d̂ = 2` and three levels, so features in `ℝ⁴`, ten samples at the last level do not suffice:
  the bound asks for `(32 / 25) 2³ > 10`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.OfflineLinearLowerBound

open Cslib.Algorithms.Lean.MarkovDecision

/-- With one level, the action values are the mean rewards. -/
example {X A : Type*} [Fintype X] [Fintype A] {U : Finset ℝ} (M : LayeredMDP X A U 1)
    (π : Simplex.StochasticPolicy (Fin 1 × X) A) (x : X) (a : A) :
    M.actionValue π 0 x a = M.meanReward 0 x a := by
  rw [LayeredMDP.actionValue_eq]
  simp

/-- With `d̂ = 1` and one level, one sample does not suffice. -/
example : ∃ (U : Finset ℝ) (M₀ M₁ : LayeredMDP (Fin (1 + 1)) Bool U 1)
    (μ : Fin 1 → PMF (Fin (1 + 1) × Bool)),
    ∀ (π : Simplex.StochasticPolicy (Fin 1 × Fin (1 + 1)) Bool)
      (est : (LayeredMDP.SampleIndex (fun _ : Fin 1 => 1) →
        Fin (1 + 1) × Bool × U × Fin (1 + 1)) → ℝ),
      (M₀.dataLaw μ _).real {D | |est D - M₀.policyValue π| < 1 / 2} < 9 / 10 ∨
        (M₁.dataLaw μ _).real {D | |est D - M₁.policyValue π| < 1 / 2} < 9 / 10 := by
  obtain ⟨U, M₀, M₁, φ, μ, -, -, -, -, -, -, -, -, -, hlb⟩ :=
    exists_offlineEvaluation_lower_bound 1 1
  refine ⟨U, M₀, M₁, μ, fun π est => ?_⟩
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  have := (hlb π (fun _ => 1) est h.1 h.2).1
  norm_num at this

/-- With `d̂ = 2` and three levels, ten samples at the last level do not suffice. -/
example : ∃ (U : Finset ℝ) (M₀ M₁ : LayeredMDP (Fin (2 + 1)) Bool U 3)
    (μ : Fin 3 → PMF (Fin (2 + 1) × Bool)),
    ∀ (π : Simplex.StochasticPolicy (Fin 3 × Fin (2 + 1)) Bool)
      (est : (LayeredMDP.SampleIndex (fun _ : Fin 3 => 10) →
        Fin (2 + 1) × Bool × U × Fin (2 + 1)) → ℝ),
      (M₀.dataLaw μ _).real {D | |est D - M₀.policyValue π| < 1 / 2} < 9 / 10 ∨
        (M₁.dataLaw μ _).real {D | |est D - M₁.policyValue π| < 1 / 2} < 9 / 10 := by
  obtain ⟨U, M₀, M₁, φ, μ, -, -, -, -, -, -, -, -, -, hlb⟩ :=
    exists_offlineEvaluation_lower_bound 2 3
  refine ⟨U, M₀, M₁, μ, fun π est => ?_⟩
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  have := (hlb π (fun _ => 10) est h.1 h.2).1
  norm_num at this

end CSLibExtTest.Algorithms.Lean.MDP.OfflineLinearLowerBound
