/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Cslib.Algorithms.Lean.MarkovDecision

/-- A row-stochastic matrix: nonnegative entries, each row summing to `1`. A stationary stochastic
policy is a row-stochastic `π : S → A → ℝ`. -/
def IsRowStochastic {X Y : Type*} [Fintype Y] (P : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

end Cslib.Algorithms.Lean.MarkovDecision
