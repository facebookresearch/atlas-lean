/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MultilinearFaceMaximum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (M : ℝ) (hf : ∀ x, f x ≤ M) :
    (∑ S, boolFourierCoeff n f S * ∏ _i ∈ S, (0 : ℝ)) = M ↔ ∀ x, f x = M := by
  have h := (multilinear_face_maximum f (fun _ => 0) (fun _ => by constructor <;> norm_num) M hf).2.2
  simpa using h
