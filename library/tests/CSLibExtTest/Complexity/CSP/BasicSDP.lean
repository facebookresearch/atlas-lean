/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CSP.BasicSDP
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad

open Cslib.Complexity.CSP
open scoped RealInnerProductSpace

namespace CSLibExtTest.BasicSDP

variable {q k : ℕ} {V Λ : Type*} [NeZero q] [Fintype V] [Fintype Λ]
  {payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1}

-- The integral solution of an assignment `x` is feasible: one-dimensional vectors
-- `b v a = [x v = a]`, `b₀ = 1`, and local distributions the point masses at the labels `x`
-- gives the positions of each constraint.
theorem integral_isBasicSDPSolution (I : PayoffInstance V payoff) (x : V → Fin q) :
    I.IsBasicSDPSolution (fun v a ↦ if x v = a then (1 : ℝ) else 0) 1
      (fun c ↦ PMF.pure (x ∘ c.2)) := by
  classical
  refine ⟨fun c _ i j a a' ↦ ?_, fun v a ↦ ?_, by simp⟩
  · rw [Real.inner_apply, Finset.sum_filter, Finset.sum_eq_single (x ∘ c.2)]
    · by_cases h₁ : x (c.2 i) = a <;> by_cases h₂ : x (c.2 j) = a' <;> simp [h₁, h₂]
    · intro y _ hy
      simp [PMF.pure_apply, hy]
    · simp
  · rw [Real.inner_apply]
    by_cases h : x v = a <;> simp [h]

-- Its objective is the value of `x`, so the basic SDP objective reaches every assignment value.
theorem integral_sdpObjective (I : PayoffInstance V payoff) (x : V → Fin q) :
    I.sdpObjective (fun c ↦ PMF.pure (x ∘ c.2)) = I.value x := by
  classical
  rw [PayoffInstance.sdpObjective, PayoffInstance.value_eq_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single (x ∘ c.2)]
  · simp
  · intro y _ hy
    simp [PMF.pure_apply, hy]
  · simp

/-! The payoff of `P`-CSP for the unary predicate "the label is `1`". -/

private def isOne : Set (Fin 1 → Fin 2) := {y | y 0 = 1}

example : (predicatePayoff isOne () (fun _ ↦ 1)).val = 1 := by
  simp [predicatePayoff, isOne]

example : (predicatePayoff isOne () (fun _ ↦ 0)).val = 0 := by
  simp [predicatePayoff, isOne]

end CSLibExtTest.BasicSDP
