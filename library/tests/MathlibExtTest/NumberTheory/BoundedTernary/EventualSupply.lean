/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.NumberTheory.BoundedTernary.EventualSupply
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

example : ∀ᶠ n : ℕ in Filter.atTop, ManyRoots n ((n : ℝ) ^ (1 / 100 : ℝ)) :=
  eventually_manyRoots (by norm_num) (by norm_num)
