/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.MultStructureRecurrence

/-! # A common point of the two Pythagorean images -/

namespace MathlibExtTest.Dynamics.MultStructureRecurrence

open MeasureTheory MathlibExt.Dynamics.MultStructureRecurrenceWanted

example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : ℕ+ → (X ≃ᵐ X)) (h1 : T 1 = MeasurableEquiv.refl X)
    (hm : ∀ a b : ℕ+, (T (a * b)).toEquiv = (T a).toEquiv * (T b).toEquiv)
    (hp : ∀ a, MeasurePreserving (T a : X → X) μ μ)
    (A : Set X) (hA : MeasurableSet A) (hpos : 0 < μ A) :
    ∃ m n : ℕ+, n < m ∧ ∃ x ∈ A, ∃ y ∈ A, T (2 * m * n) x = T ((m - n) * (m + n)) y := by
  obtain ⟨m, n, hn, h⟩ := conjecture_holds X μ T h1 hm hp A hA hpos
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, he⟩ := MeasureTheory.nonempty_of_measure_ne_zero h.ne'
  exact ⟨m, n, hn, x, hx, y, hy, he.symm⟩

end MathlibExtTest.Dynamics.MultStructureRecurrence
