/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RestrictionSpectralOverlap
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (g h : BoolCube n → ℝ) (S : Finset (Fin n)) (a : boolFourierCoeff n g S ≠ 0)
    (b : boolFourierCoeff n h S ≠ 0) :
    let N := fun f : BoolCube n → ℝ => ∑ T, |boolFourierCoeff n f T|
    ¬ (N (fun x => g x + h x) = N g + N h ∧ N (fun x => g x - h x) = N g + N h) := by
  intro N eq
  exact ((restriction_spectral_overlap g h).2.2.2.mp eq S).elim a b
