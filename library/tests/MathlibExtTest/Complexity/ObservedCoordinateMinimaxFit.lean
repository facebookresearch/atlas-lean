/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ObservedCoordinateMinimaxFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {m n : ℕ} (f : BoolCube m → BoolCube n → ℝ) :
    ∃ t : ℝ, IsLeast {s : ℝ | ∃ g : BoolCube m → ℝ,∀ x y,|f x y-g x|≤s} t := by
  obtain ⟨l,u,_,a,_,_,h,_⟩ := observed_coordinate_minimax_fit f
  exact ⟨(u a-l a)/2,h⟩
