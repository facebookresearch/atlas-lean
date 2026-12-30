/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.LinearRAD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Tests of the scalar RAD observation and the two-phase cell model
-/

namespace DomainsTest.Biology.Biophysics.LinearRAD

open Domains.Biology.Biophysics
open Domains.Biology.Biophysics.LinearRAD
open scoped Matrix

-- One species: check the velocity sign and the shifts of both spatial derivatives.
example (D v k : ℝ) (z : ℕ × Fin 1 → ℝ) (i : ℕ) :
    let M : LinearRAD 1 := ⟨!![k], ![D], ![v], ![1]⟩
    M.outputJet z i 1 = D * z (i + 2, 0) - v * z (i + 1, 0) + k * z (i, 0) := by
  simp [outputJet, timeDerivative, Matrix.mulVec, dotProduct]

-- The measured field sums both phases, but only division adds to the reaction total.
example (k₁ k₂ D₁ D₂ : ℝ) (z : ℕ × Fin 2 → ℝ) (i : ℕ) :
    let n := (cellCycle k₁ k₂ D₁ D₂).outputJet z
    n i 0 = z (i, 0) + z (i, 1) ∧
      n i 1 = D₁ * z (i + 2, 0) + D₂ * z (i + 2, 1) + k₂ * z (i, 1) := by
  simp [cellCycle, outputJet, timeDerivative, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- In the homogeneous model the initial densities are parameters, not fixed observations.
example (k₁ k₂ r g : ℝ) :
    let θ := ![k₁, k₂, r, g]
    cellCycleODE.A θ = !![-k₁, 2 * k₂; k₁, -k₂] ∧
      (cellCycleODE.C θ *ᵥ cellCycleODE.x0 θ) 0 = r + g := by
  simp [cellCycleODE, cellCycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end DomainsTest.Biology.Biophysics.LinearRAD
