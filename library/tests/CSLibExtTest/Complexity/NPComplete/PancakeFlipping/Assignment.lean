/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Assignment

/-!
# Delivery at two labels

A first call delivers just the selected polarity. The opposite call completes
both labels while a missing label stays dark.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private def columns : List Column := [⟨3, 0⟩, ⟨9, 57⟩]

private def phaseOne := Columns.deliver columns (· == 3) (fun _ => false)

example : phaseOne (3, true) && phaseOne (9, false) := by decide

example : phaseOne (9, true) = false := by decide

example : Columns.deliver columns (· != 3) phaseOne (9, true) := by decide

example : Columns.deliver columns (· != 3) phaseOne (8, true) = false := by decide
