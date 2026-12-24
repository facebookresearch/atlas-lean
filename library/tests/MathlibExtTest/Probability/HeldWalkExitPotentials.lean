/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HeldWalkExitPotentials
import Mathlib.Tactic

/-! # Holding times before a walk exits

Source: C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd ed., AMS, 2003, CHANCE
Project version of 4 July 2006, Chapter 11, §11.2, Definition 11.3 and Theorems 11.4–11.6,
pp. 418–420.
How state-dependent holding changes the fundamental matrix is derived here. -/

open MathlibExt.Probability.HeldWalkExitPotentials
namespace HeldWalkExitPotentialsTest
-- An immediately exiting transient state with progress one quarter holds with probability 3/4.
example : held (0 : Matrix Unit Unit ℝ) (fun _ ↦ 1/4) () ()=3/4 := by
  norm_num [held,Matrix.one_apply,Matrix.diagonal_apply]
end HeldWalkExitPotentialsTest
