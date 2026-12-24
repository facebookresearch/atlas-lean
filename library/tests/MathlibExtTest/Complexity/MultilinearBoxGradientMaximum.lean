/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MultilinearBoxGradientMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) (u : Fin n → ℝ)
    (flat : ∀ x, f (flipCoord x i) = f x) :
    let F := fun (v : Fin n → ℝ) => ∑ S, boolFourierCoeff n f S * (∏ j ∈ S, v j)
    F (Function.update u i 1) = F (Function.update u i (-1)) := by
  intro F
  have h := (multilinear_box_gradient_maximum f (fun _ => 1) (fun _ => zero_le_one)).1 u i
  simp only [flat,sub_self,mul_zero,zero_div,sum_const_zero] at h
  change (F (Function.update u i 1)-F (Function.update u i (-1)))/2=0 at h
  linarith
