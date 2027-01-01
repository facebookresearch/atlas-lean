/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.EarlyStoppingRidge
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for early stopping against ridge regression

* One example, one feature, the design $X = 1$ (so $g = 1$), the true coefficient $1$ and no noise
  ($\sigma = 0$, the noise $0$ under the point mass of a one-point space), the flow
  $b(s) = 1 - e^{-s}$, whose derivative is $1 - b(s)$: at every time $t > 0$ the squared error of
  early stopping is $e^{-2t}$, that of ridge regression with $\lambda = 1/t$ is $1/(1 + t)^2$, and
  the first is at most $1.69$ times the second.
* At $t = 5$ the second exceeds $600$ times the first: $600\,e^{-10} < 1/36$.

The first example assumes a time $t > 0$; the second assumes no hypothesis. Every hypothesis of the
theorems is proved for these examples.
-/

namespace Cslib.MachineLearning.EarlyStoppingRidge

open Finset Real Matrix MeasureTheory Cslib.MachineLearning.LeastSquares

-- The design `1` with one example and one feature.
private def X1 : Matrix (Fin 1) (Fin 1) ℝ := 1

-- The flow `1 - e^(-s)` in the coordinate.
private noncomputable def flow1 (s : ℝ) (_ : Unit) : Fin 1 → ℝ := fun _ => 1 - exp (-s)

example (t : ℝ) (ht : 0 < t) :
    ∫ ω, (flow1 t ω - fun _ => 1) ⬝ᵥ (flow1 t ω - fun _ => 1) ∂(Measure.dirac ()) =
        exp (-(2 * t)) ∧
    ∫ ω, (ridgeEstimate X1 (X1 *ᵥ (fun _ => 1) + (fun (_ : Unit) => (0 : Fin 1 → ℝ)) ω) (1 / t) -
        fun _ => 1) ⬝ᵥ (ridgeEstimate X1 (X1 *ᵥ (fun _ => 1) +
          (fun (_ : Unit) => (0 : Fin 1 → ℝ)) ω) (1 / t) - fun _ => 1) ∂(Measure.dirac ()) =
      1 / (1 + t) ^ 2 ∧
    ∫ ω, (flow1 t ω - fun _ => 1) ⬝ᵥ (flow1 t ω - fun _ => 1) ∂(Measure.dirac ()) ≤
      169 / 100 * ∫ ω, (ridgeEstimate X1 (X1 *ᵥ (fun _ => 1) +
        (fun (_ : Unit) => (0 : Fin 1 → ℝ)) ω) (1 / t) - fun _ => 1) ⬝ᵥ
          (ridgeEstimate X1 (X1 *ᵥ (fun _ => 1) + (fun (_ : Unit) => (0 : Fin 1 → ℝ)) ω) (1 / t) -
            fun _ => 1) ∂(Measure.dirac ()) := by
  have hXX : X1ᵀ * X1 = diagonal (fun _ => 1) := by simp [X1]
  obtain ⟨h1, h2, h3, -⟩ := early_stopping_le_ridge (Measure.dirac ()) X1 (fun _ => 1)
    (fun _ => one_pos) hXX (fun _ => 1) 0 (fun _ => 0) (fun _ => integrable_const _)
    (fun _ _ => by simp) (fun _ => by simp)
    (fun k l => by simp) flow1 (fun _ => by funext; simp [flow1])
    (fun ω s _ => by
      refine hasDerivAt_pi.2 fun i => ?_
      have h := (hasDerivAt_neg s).exp.const_sub 1
      refine h.congr_deriv ?_
      rw [Subsingleton.elim i 0]
      simp [X1, flow1, mulVec, dotProduct])
    ht
  refine ⟨?_, ?_, h3⟩
  · rw [h1]
    simp
  · rw [h2]
    simp

example : 600 * exp (-(2 * 5 : ℝ)) < 1 / (1 + 5) ^ 2 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (10 : ℝ)) (by norm_num) 18
  have h : (21700 : ℝ) ≤ exp 10 := by
    refine le_trans ?_ hs
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [show -(2 * 5 : ℝ) = -10 by norm_num, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_div_iff₀ (exp_pos _) (by norm_num)]
  linarith

end Cslib.MachineLearning.EarlyStoppingRidge
