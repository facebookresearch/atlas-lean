/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Edges

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Plan

example (i j : ℕ) : owner (south i j).b = (i + 1, j) :=
  address _ _ (p := (64, 0)) (by decide)

example (i j : ℕ) : owner (east i j).a = (i, j) :=
  address _ _ (p := (127, 544)) (by decide)
