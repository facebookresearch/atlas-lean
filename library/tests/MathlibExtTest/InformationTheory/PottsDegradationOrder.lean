/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PottsDegradationOrder
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- A ternary exclusion channel can simulate contrast 1/4, but not 1/2. The first
-- simulation lies exactly at the negative end of the postprocessor's allowed range.
example : let W := fun (t : ℝ) (i j : Fin 3) => (if i = j then t else 0) + (1 - t) / 3
    let sim := fun b : ℝ => ∃ K : Fin 3 → Fin 3 → ℝ,
      (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j = 1) ∧
      ∀ i j, ∑ x, W (-1/2) i x * K x j = W b i j
    sim (1/4) ∧ ¬ sim (1/2) := by
  intro W sim
  constructor
  · exact (potts_degradation_order 1 (-1/2) (1/4)).1.mpr (by norm_num)
  · intro h
    have := (potts_degradation_order 1 (-1/2) (1/2)).1.mp h
    norm_num at this
