/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DictatorStabilityMaximum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

-- The equality case gives a signed dictator, not just an approximation to one.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (bal : (𝔼 x, f x) = 0) (eq : boolNoiseStab (1 / 2) f = 1 / 2) :
    ∃ i : Fin n, f = (fun x => cubeVal (x i)) ∨ f = fun x => -cubeVal (x i) :=
  (unbiased_stability_equality (by norm_num) (by norm_num) f hf bal).2.mp eq
