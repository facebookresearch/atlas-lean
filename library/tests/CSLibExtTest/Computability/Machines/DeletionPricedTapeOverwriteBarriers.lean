/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.DeletionPricedTapeOverwriteBarriers
public meta import CSLibExt.Computability.Machines.DeletionPricedTapeOverwriteBarriers

import Mathlib.Tactic
open WriteBarrier Finset
private def price : Fin 3 → ℕ := ![2,3,5]
private def hit : Fin 3 → Bool → Bool := fun i c => decide (i=0) || c
example : coverBill price hit {0,2} true=7 ∧ coverBill price hit {0,2} false=2 := by decide
