/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MemoryOneEnforcement
import Mathlib.Tactic

open MathlibExt.GameTheory.MemoryOneEnforcement

example : updateProb id (fun b => if b then -2 else 3) (1 / 4) true = 1 / 2 := by
  norm_num [updateProb]
