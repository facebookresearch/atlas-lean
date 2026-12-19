/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneBitCorrelationSurvey
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open BooleanCube

example {n : ℕ} [NeZero n] (f : BoolCube n → ℝ) (sf : ∀ x, f x=1 ∨ f x= -1) (i : Fin n) :
    (𝔼 x, f x*cubeVal (x i)) = boolFourierCoeff n f {i} := by
  have measure := (one_bit_correlation_survey (fun _ : Unit => (fun _ : Fin n => true)) f sf).1 i
  simpa [cubeMul] using measure
