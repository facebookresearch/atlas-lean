/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.EndpointFeeParseArchiveFibers
public meta import CSLibExt.Computability.Languages.EndpointFeeParseArchiveFibers

import Mathlib.Tactic
open ParseArchive
private def l := Shape.leaf
example : spans (.fork l (.fork l l)) 0 = spans (.fork (.fork l l) l) 0 := by decide
example : spans (.fork l (.fork l (.fork l l))) 0 ≠ spans (.fork (.fork l l) (.fork l l)) 0 := by
  decide
private def tree := Shape.fork (Shape.fork l l) l
private def quote (a b : ℕ) : ℚ := (b-a:ℕ)^2
example : archive quote tree 0 0 3=9 ∧ archive quote tree 0 1 3=2 := by
  norm_num [archive, quote, tree, l, size, RegisterIslands.size]
example : triples tree = 1 := by decide
