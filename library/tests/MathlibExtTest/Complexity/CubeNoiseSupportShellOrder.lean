/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseSupportShellOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (nn : ∀ x, 0 ≤ f x) (z : BoolCube n) (pos : 0 < f z) :
    let H := fun k : ℕ => ∑ y : BoolCube n with hammingDist z y=k, f y
    ∃ d : ℕ, IsLeast {k | ∃ y,0<f y ∧ hammingDist z y=k} d ∧ d=0 ∧ 0<H d := by
  intro H
  obtain ⟨d,least,hd,_,_⟩ := (cube_noise_support_shell_order f nn ⟨z,pos⟩ z).2
  exact ⟨d,least,Nat.le_zero.mp (least.2 ⟨z,pos,hammingDist_self z⟩),hd⟩
