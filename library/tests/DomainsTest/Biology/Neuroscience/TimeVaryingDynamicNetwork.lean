/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork
import Mathlib.Tactic.NormNum

/-! # Tests for the time-varying dynamic network model -/

open Domains.Biology.Neuroscience.TimeVaryingDynamicNetwork
open scoped Matrix

-- With `U = U⁻¹ = 1` the segment matrix is the diagonal of the eigenvalues.
example {d : ℕ} (v : Fin d → ℂ) : segMatrix 1 1 v = Matrix.diagonal v := by
  simp [segMatrix]

-- With `U⁻¹ = 1` the mode coordinates are the first `r` entries of the state.
example (X : ℝ → Fin 3 → ℂ) (t : ℝ) (j : Fin 2) :
    modeCoords (by norm_num) 1 X t j = X t (Fin.castLE (by norm_num) j) := by
  simp [modeCoords]

-- The eigenvalue `-1 + 2π i` decays at rate `1` and oscillates once per unit of time.
example : growthRate (fun (_ : Fin 1) (_ : Fin 1) => (-1 + 2 * Real.pi * Complex.I : ℂ)) 0 0
    = -1 := by
  simp [growthRate]

example : oscFreq (fun (_ : Fin 1) (_ : Fin 1) => (-1 + 2 * Real.pi * Complex.I : ℂ)) 0 0
    = 1 := by
  simp [oscFreq]

-- An eigenvalue is recovered from its growth rate and frequency.
example (Λ : Fin 2 → Fin 3 → ℂ) :
    (growthRate Λ 1 2 : ℂ) + 2 * (Real.pi : ℂ) * (oscFreq Λ 1 2 : ℂ) * Complex.I = Λ 1 2 :=
  growthRate_add_oscFreq Λ 1 2
