/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DelsarteLinearProgrammingBound
import MathlibExt.InformationTheory.BinaryKrawtchoukOrthogonality

/-! # Tests for the Delsarte linear programming bound -/

open Finset MathlibExt.InformationTheory MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate

-- The only coordinate at length zero is fixed at one, even with no distance restriction.
example : ∃ best : ℝ, best = 1 ∧ (codeNumber 0 0 : ℝ) ≤ best := by
  obtain ⟨best, ⟨⟨a, ha, _, _, _, rfl⟩, _⟩, h⟩ := (delsarteLinearProgrammingBound 0 0).1
  exact ⟨_, by simpa using ha, h⟩

-- At length two, 2 K₀ + K₁ vanishes at distance two and bounds the code size by two.
example : codeNumber 2 2 ≤ 2 := by
  let b : Fin 3 → ℝ := ![2, 1, 0]
  let f (i : Fin 3) := ∑ k, b k * Rat.castHom ℝ ((binaryKrawtchouk 2 k).eval (i : ℚ))
  have hf (i : Fin 3) : f i = 4 - 2 * (i.val : ℝ) := by
    unfold f
    rw [Fin.sum_univ_three]
    norm_num [b, binaryKrawtchouk_zero, binaryKrawtchouk_one]
    ring
  have h := (delsarteLinearProgrammingBound 2 2).2 b (by norm_num [b]) (by
    intro k _
    fin_cases k <;> norm_num [b])
  change (∀ i : Fin 3, 2 ≤ i.val → f i ≤ 0) → (codeNumber 2 2 : ℝ) ≤ f 0 / b 0 at h
  have bound := h fun i hi ↦ by
    have hi' : i.val = 2 := by omega
    norm_num [hf, hi']
  norm_num [hf, b] at bound
  exact bound
