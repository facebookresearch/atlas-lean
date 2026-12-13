/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryPrefixCloneErasurePlateau
public meta import MathlibExt.Combinatorics.Words.BinaryPrefixCloneErasurePlateau

import Mathlib.Tactic
open PrefixClone
example : report (fun i : Bool => fun k : Nat => i && decide (k=1)) 4 true false=1 := by
  rw [report,Nat.find_eq_iff]; simp
