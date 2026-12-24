/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BiasedRelabelChallengeFibers
public meta import MathlibExt.Complexity.BiasedRelabelChallengeFibers

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
open RelabelChallenge
private abbrev G := Equiv.Perm Bool
example : mass (fun g : G => if g=1 then 3 else 1) (1 : G) 1=3 := by simp [mass]
example : mass (fun _ : G => 1) (1 : G) (1 : G)=1 := by simp [mass]
