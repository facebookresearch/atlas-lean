/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.UnregisteredMarkCountCircularScanFibers
public meta import CSLibExt.Computability.Machines.UnregisteredMarkCountCircularScanFibers

import Mathlib.Tactic
open ScanFiber Finset

example : ledger 2 1 (fun i => ((i/2 : ℕ) : ℤ)) := by
  refine ⟨by decide,?_,?_⟩
  · intro i; dsimp; omega
  · intro i; dsimp; omega
example : (∑ i ∈ range 5, if i%2 = 0 then 1 else 0) = 3 := by decide
