/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.LpOrderIntervalSplitting

open MeasureTheory
open scoped ENNReal

/-- The splitting restates with its public signature. -/
example {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ.Regular) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {f h g : Lp ℝ p μ}
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hg₀ : 0 ≤ g) (hg : g ≤ f + h) :
    g = g ⊓ f + (g - g ⊓ f) ∧ 0 ≤ g ⊓ f ∧ g ⊓ f ≤ f ∧ 0 ≤ g - g ⊓ f ∧ g - g ⊓ f ≤ h :=
  Lp.inf_sub_split_of_le_add hμ hp hp' hf hh hg₀ hg

-- With `h = 0` the bound forces `g ≤ f`, and the remainder is `0`.
example {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ.Regular) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {f g : Lp ℝ p μ}
    (hf : 0 ≤ f) (hg₀ : 0 ≤ g) (hg : g ≤ f) : g - g ⊓ f = 0 := by
  have := (Lp.inf_sub_split_of_le_add hμ hp hp' hf le_rfl hg₀ (by rwa [add_zero])).2.2.2
  exact le_antisymm this.2 this.1

-- With `f = 0` the minimum is `0` and the remainder is all of `g`.
example {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ.Regular) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {h g : Lp ℝ p μ}
    (hh : 0 ≤ h) (hg₀ : 0 ≤ g) (hg : g ≤ h) : g ⊓ 0 = 0 ∧ g - g ⊓ 0 = g := by
  have := Lp.inf_sub_split_of_le_add hμ hp hp' le_rfl hh hg₀ (by rwa [zero_add])
  have h0 : g ⊓ 0 = 0 := le_antisymm this.2.2.1 this.2.1
  exact ⟨h0, by rw [h0, sub_zero]⟩
