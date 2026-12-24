/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddTableHomogenization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) :
    ∃! u : Bool → BoolCube n → ℝ,u true=f ∧ ∀ b x,u (!b) (fun i => !(x i))= -u b x :=
  (odd_table_homogenization f).1

example {n : ℕ} (f : BoolCube n → ℝ) :
    (𝔼 b : Bool,𝔼 x : BoolCube n,if b then f x else -f (fun i => !(x i)))=0 := by
  simpa [cubeChi] using ((odd_table_homogenization f).2.2 ∅).1
