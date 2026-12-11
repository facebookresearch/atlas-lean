/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseStabilityFactorialMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f g : BoolCube n → ℝ) (r : ℕ) (hr : r ≤ n) (neq :
    (∑ S : Finset (Fin n) with S.card=r,boolFourierCoeff n f S^2) ≠
      ∑ S : Finset (Fin n) with S.card=r,boolFourierCoeff n g S^2) :
    ¬ ∀ k≤n,
      iteratedDeriv k (fun t => boolNoiseStab t f) 1=iteratedDeriv k (fun t => boolNoiseStab t g) 1 := by
  intro h; exact neq ((noise_stability_factorial_moments f g).2.2.mp h r hr)
