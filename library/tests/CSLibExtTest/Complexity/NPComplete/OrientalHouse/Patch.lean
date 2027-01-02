/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Patch

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Signed.Patches

-- A single-column row enforces both accumulator boundaries at its only crossing.
example (x y : Bool) : ¬ Transfer none True True false x true y := by
  simp [Transfer, Logic.run_eq]

example : Transfer (some false) True True false false true false := by
  simp [Transfer, Logic.run_eq]
