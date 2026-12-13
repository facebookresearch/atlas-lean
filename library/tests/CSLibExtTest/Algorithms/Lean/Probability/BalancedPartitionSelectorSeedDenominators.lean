/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.BalancedPartitionSelectorSeedDenominators
public meta import CSLibExt.Algorithms.Lean.Probability.BalancedPartitionSelectorSeedDenominators

import Mathlib.Tactic
open PartitionSeeds Finset

example (a : Fin 6) : selector 2 (fun S => decide (a ∈ S)) :=
  (star 2 3 (by decide) (by decide) (by decide) _).mpr ⟨a,fun _ _ => rfl⟩
