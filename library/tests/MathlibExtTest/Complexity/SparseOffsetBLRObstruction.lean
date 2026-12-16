/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseOffsetBLRObstruction
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (A : Finset (BoolCube n)) :
    ∃ f : BoolCube n → ℝ, boolDist f (fun _ => -1) = A.card/(2:ℝ)^n ∧
      ∀ S : Finset (Fin n), 1/2-A.card/(2:ℝ)^n ≤ boolDist f (cubeChi n S) := by
  obtain ⟨f,_,near,far,_⟩ := sparse_offset_blr_obstruction A
  exact ⟨f,near,far⟩
