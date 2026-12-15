/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.GeneralizedEstimatingEquations
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for generalized estimating equations

A Pearson residual with response `3`, mean `1` and variance factor `4` is `1`. With the identity
link, unit variance function and scale estimate, identity working correlation and singleton
clusters, the estimating function is the least-squares normal-equation function
`∑ᵢ xᵢ (yᵢ - xᵢ ⬝ β)`.
-/

namespace DomainsTest.Biology.StatisticalGenetics.GeneralizedEstimatingEquations

open Matrix MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.Longitudinal
open WantedExt.Biology.GeneralizedEstimatingEquationsWanted

example : pearsonResiduals (K := 1) (p := 1) (fun _ => 1) (fun _ _ _ => 1) (fun _ => 4)
    (fun _ _ => 3) 0 0 0 = 1 := by
  norm_num [pearsonResiduals, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

example {K p q : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : (i : Fin K) → Ω → Fin 1 → ℝ) (hIndependent : iIndepFun Y P)
    (hMoments : ∀ i t, MemLp (fun ω => Y i ω t) 2 P)
    (x : (i : Fin K) → Fin 1 → Fin p → ℝ) (βstar : Fin p → ℝ)
    (hMean : ∀ i t, ∫ ω, Y i ω t ∂P = id (dotProduct (x i t) βstar))
    (hVariance : ∀ i t, variance (fun ω => Y i ω t) P = 1 * (fun _ => (1 : ℝ))
      (id (dotProduct (x i t) βstar)))
    (αEstimate : ((i : Fin K) → Fin 1 → ℝ) → Fin q → ℝ) (ω : Ω) (β : Fin p → ℝ) (k : Fin p) :
    (generalizedEstimatingEquations K p q (fun _ => 1) P Y hIndependent hMoments x id
      (fun _ => 1) βstar 1 one_pos hMean hVariance (fun _ _ => 1) (fun _ _ _ => one_apply_eq _)
      αEstimate (fun _ => 1) ω).1.1 β k =
      ∑ i, x i 0 k * (Y i ω 0 - dotProduct (x i 0) β) := by
  have hJ : ∀ i, GEE.meanJacobian (fun b (t : Fin 1) => dotProduct (x i t) b) β =
      Matrix.of (x i) := fun i =>
    GEE.meanJacobian_mulVec (Matrix.of (x i)) β
  have hadm : ∀ i, DifferentiableAt ℝ (fun b (t : Fin 1) => id (dotProduct (x i t) b)) β :=
    fun i => differentiableAt_pi.2 fun t => by
      simp only [id, dotProduct]
      fun_prop
  rw [(generalizedEstimatingEquations K p q (fun _ => 1) P Y hIndependent hMoments x id
      (fun _ => 1) βstar 1 one_pos hMean hVariance (fun _ _ => 1) (fun _ _ _ => one_apply_eq _)
      αEstimate (fun _ => 1) ω).2.2.2.2 β ⟨hadm, fun _ _ => one_pos, one_pos,
        fun _ => PosDef.one⟩ (fun _ => rfl) (fun _ => 0) k]
  simp [hJ]

end DomainsTest.Biology.StatisticalGenetics.GeneralizedEstimatingEquations
