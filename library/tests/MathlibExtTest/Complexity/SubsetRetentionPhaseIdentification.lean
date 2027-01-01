/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SubsetRetentionPhaseIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f g : BoolCube n → ℝ) (R : Finset (Fin n))
    (ne : |boolFourierCoeff n f R| ≠ |boolFourierCoeff n g R|) :
    let Z := fun (h : BoolCube n → ℝ) (S : Finset (Fin n)) =>
      𝔼 x,h x*(𝔼 y : BoolCube n,h (fun i => if i∈S then x i else y i))
    ∃ S, Z f S≠Z g S := by
  intro Z; by_contra! eq; exact ne ((subset_retention_phase_identification f g).2.2.mp eq R)
