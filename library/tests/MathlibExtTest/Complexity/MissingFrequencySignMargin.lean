/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingFrequencySignMargin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) (hf : ∀ x,f x=1 ∨ f x= -1)
    (uncor : boolFourierCoeff n f S=0) :
    ∃ h : BoolCube n → ℝ,boolFourierCoeff n h S=0 ∧ ∀ x,1 ≤ f x*h x := by
  have e := missing_frequency_sign_margin f S hf
  obtain ⟨g,fit,margin⟩ := e.2.2.1
  refine ⟨g,fit.1,?_⟩; simpa [uncor] using margin
