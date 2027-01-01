/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.GeometricErgodicity
import Mathlib.Tactic.NormNum

/-!
# Tests for geometric ergodicity in total variation

* The kernel that draws each new state from a fixed probability measure $\pi$, whatever the
  current state, is geometrically ergodic with respect to $\pi$, and its $n$-step laws equal
  $\pi$ in total variation for every $n \ge 1$.
* The identity kernel on the two booleans is geometrically ergodic with respect to the point mass
  at true, and not with respect to the uniform law.

The first two examples assume a probability measure $\pi$, the second also a time $n \ge 1$ and a
state $x$; every hypothesis of the others is proved.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α]

example (π : Measure α) [IsProbabilityMeasure π] :
    IsGeometricallyErgodic (Kernel.const α π) π := by
  have hd : IsSmallSetWith (Kernel.const α π) Set.univ 1 1 π := by
    intro x _ A _
    simp
  have hπ : (Kernel.const α π).Invariant π := by
    simp [Kernel.Invariant]
  exact (isGeometricallyErgodic_of_doeblin le_rfl one_pos hd hπ).2.2

example (π : Measure α) [IsProbabilityMeasure π] (n : ℕ) (hn : 1 ≤ n) (x : α) :
    totalVariationDist ((Kernel.const α π ^ n) x) π = 0 := by
  have hd : IsSmallSetWith (Kernel.const α π) Set.univ 1 1 π := by
    intro x _ A _
    simp
  have hπ : (Kernel.const α π).Invariant π := by
    simp [Kernel.Invariant]
  have h := (isGeometricallyErgodic_of_doeblin le_rfl one_pos hd hπ).1 n x
  simp only [NNReal.coe_one, sub_self, Nat.div_one] at h
  rw [zero_pow (by omega)] at h
  exact le_antisymm h totalVariationDist_nonneg

example : IsGeometricallyErgodic (Kernel.id : Kernel Bool Bool) (Measure.dirac true) :=
  (isGeometricallyErgodic_id_iff _).mpr ⟨true, rfl⟩

-- The uniform law on the two booleans.
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

example : ¬ IsGeometricallyErgodic (Kernel.id : Kernel Bool Bool) coin := by
  rw [isGeometricallyErgodic_id_iff]
  rintro ⟨a, ha⟩
  have h := congrArg (fun μ : Measure Bool => μ {!a}) ha
  cases a <;> simp [coin] at h
