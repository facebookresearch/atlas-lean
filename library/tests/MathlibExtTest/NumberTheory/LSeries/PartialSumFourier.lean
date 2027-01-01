/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.PartialSumFourier

open MeasureTheory Complex
open scoped FourierTransform

-- The constant coefficients saturate the partial-sum bound at c = 2.
example : ∃ f : ℝ → ℂ, Integrable f ∧ MemLp f 2 ∧
    (∀ t : ℝ, 𝓕 f t = LSeries (fun _ => 1) (2 + (2 * Real.pi * t : ℝ) * I) /
      (2 + (2 * Real.pi * t : ℝ) * I)) := by
  obtain ⟨f, hi, hm, _, he⟩ := LSeries.exists_fourier_partial_sum (a := fun _ => 1)
    (c := 2) (by norm_num) (fun n => by simp [Nat.card_Icc, show (2 : ℝ) - 1 = 1 by norm_num])
  exact ⟨f, hi, hm, by simpa using he⟩
