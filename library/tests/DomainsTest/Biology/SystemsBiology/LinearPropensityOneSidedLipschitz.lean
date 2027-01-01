/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.LinearPropensityOneSidedLipschitz
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Tests for the one-sided Lipschitz constant of linear propensities

* Decay `X → ∅` at rate `k`: the drift is `-k x`.
* The logarithmic norm of a `1 × 1` matrix is its entry, so it is not vacuous.
* For decay at rate `k` the theorem gives the condition with `M = -k` and `μ = 0`.
* Two species, the first turning into the second and the second decaying: the theorem applies
  to a two-reaction network.
-/

namespace DomainsTest.Biology.SystemsBiology.LinearPropensityOneSidedLipschitz

open Domains.Biology.SystemsBiology.JumpKinetics Matrix

/-- Decay `X → ∅` at rate `k`: one species, one reaction removing one copy, propensity `k x`. -/
example (k x : ℝ) : drift !![(1 : ℤ)] (linearPropensity !![k]) ![x] = ![-(k * x)] := by
  ext i
  fin_cases i
  simp [drift, linearPropensity, mulVec, dotProduct, mul_comm]

/-- The logarithmic norm of a `1 × 1` matrix is its entry. -/
private theorem logNorm_fin_one (G : Matrix (Fin 1) (Fin 1) ℝ) : logNorm G = G 0 0 := by
  have hS : {m : ℝ | ∀ v : Fin 1 → ℝ, v ⬝ᵥ (G *ᵥ v) ≤ m * (v ⬝ᵥ v)} = Set.Ici (G 0 0) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, dotProduct, mulVec, Fin.sum_univ_one]
    constructor
    · intro h
      simpa using h fun _ => 1
    · intro h v
      nlinarith [mul_self_nonneg (v 0)]
  rw [logNorm, hS, csInf_Ici]

/-- For decay at rate `k` the condition holds with `M = -k` and `μ = 0`. -/
example (k : ℝ) : OneSidedLipschitz (drift !![(1 : ℤ)] (linearPropensity !![k])) (-k) 0 := by
  have h := oneSidedLipschitz_drift_linearPropensity !![(1 : ℤ)] !![k]
  rw [logNorm_fin_one] at h
  convert h using 1
  simp [Matrix.mul_apply]

/-- Two species: reaction `0` turns species `0` into species `1` at rate `a x₀`, reaction `1`
removes species `1` at rate `b x₁`. The condition holds with the logarithmic norm of `-N Qᵀ`
and `μ = 0`. -/
example (a b : ℝ) :
    OneSidedLipschitz (drift !![1, 0; -1, 1] (linearPropensity !![a, 0; 0, b]))
      (logNorm (-((!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *
        (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ))) 0 :=
  oneSidedLipschitz_drift_linearPropensity _ _

end DomainsTest.Biology.SystemsBiology.LinearPropensityOneSidedLipschitz
