/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Rat

@[expose] public section
namespace KilledWalkPowerWanted

/-- `#{x : P x} / #X` for a finite type `X` (`0` when `X` is empty). -/
noncomputable def uniformProb {X : Type*} [Fintype X] (P : X → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter P).card : ℚ) / Fintype.card X

end KilledWalkPowerWanted
