/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRObserverStability
import Mathlib.Tactic.NormNum

/-! # Tests for the quadratic stability of the delay-free SIR observer

The gains $\alpha_1 = \alpha_2 = 1$ meet both hypotheses ($1 > 1/(4\sqrt2)$ and
$1 > 2/(4\sqrt2 - 1)$, as $4\sqrt2 > 3$), so their error matrices form a quadratically stable
family.
-/

public section

namespace DomainsTest.Biology.Epidemiology.SIRObserverStability

open Domains.Biology.Epidemiology.SIRObserverStability

/-- Unit gains give a quadratically stable family of error matrices. -/
example : IsQuadraticallyStable {A | ∃ β S I : ℝ, 0 < β ∧ 0 ≤ S ∧ 0 ≤ I ∧ S + I ≤ 1 ∧
    A = β • errorMatrix 1 1 S I} := by
  have hs : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine errorMatrix_isQuadraticallyStable ?_ ?_
  · rw [div_lt_one (by positivity)]; linarith
  · have h3 : 3 < 4 * Real.sqrt 2 := by
      have h2 : (3 / 4 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rw [div_lt_one (by linarith)]; linarith

end DomainsTest.Biology.Epidemiology.SIRObserverStability
