/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DynamicPivot

/-! # Tests for the dynamic pivot mechanism

Changing one's report preserves the opponents' profile, and choosing the same action as the
opponents' optimum incurs no charge, even when the transition kernels depend on the action.
-/

open MeasureTheory ProbabilityTheory MathlibExt.GameTheory.DynamicPivotWanted

example {ι : Type*} {Θ : ι → Type*} [DecidableEq ι] (s : State Θ) (i : ι) (x : Θ i) :
    restrictState i (Function.update s i x) = restrictState i s := by
  funext j
  exact Function.update_of_ne j.property x s

example {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] (v : ∀ i, Θ i → A → ℝ)
    (N : ∀ i, Kernel (OthersState Θ i × A) (OthersState Θ i)) (δ : ℝ)
    (α : State Θ → A) (β : ∀ i, OthersState Θ i → A) (W : ∀ i, OthersState Θ i → ℝ)
    (s : State Θ) (i : ι) (h : α s = β i (restrictState i s)) :
    pivotPayment v N δ α β W s i = 0 := by
  simp [pivotPayment, h]
