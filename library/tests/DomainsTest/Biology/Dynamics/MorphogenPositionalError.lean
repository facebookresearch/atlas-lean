/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MorphogenPositionalError
import Mathlib.Tactic.NormNum

/-!
# Tests for optimal morphogen decay length

With readout position `3`, noise prefactor `2`, diffusion coefficient `5` and source flux `7`,
these tests exercise the decay length, profile and both error formulas, strict comparisons
on both sides of the readout position, and strict minimality and uniqueness.

## References

F. Tostevin, P. R. ten Wolde and M. Howard, "Fundamental Limits to Position
Determination by Concentration Gradients", PLoS Computational Biology 3(4) (2007), e78,
Results and Methods, https://doi.org/10.1371/journal.pcbi.0030078;
T. Gregor, D. W. Tank, E. F. Wieschaus and W. Bialek, "Probing the Limits to Positional
Information", Cell 130(1) (2007), 153–164, https://doi.org/10.1016/j.cell.2007.05.025.
-/

namespace DomainsTest.Biology.MorphogenPositionalError

open MathlibExt.Biology.Dynamics.MorphogenGradient
open WantedExt.Biology.MorphogenPositionalErrorWanted

example : decayLength 5 (5 / (2 : ℝ) ^ 2) = 2 := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (h.1 2 (by norm_num)).1

example : profile 5 (5 / (2 : ℝ) ^ 2) 7 4 =
    (7 * 2 / 5 : ℝ) * Real.exp (-4 / 2) := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (h.1 2 (by norm_num)).2.1 4

example : fixedFluxError 5 7 2 3 2 =
    2 * Real.sqrt (2 * profile 5 (5 / (2 : ℝ) ^ 2) 7 3) /
      profile 5 (5 / (2 : ℝ) ^ 2) 7 3 := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (h.1 2 (by norm_num)).2.2.1

example : fixedFluxError 5 7 2 3 2 =
    Real.sqrt (2 * 5 / 7 : ℝ) * Real.sqrt 2 * Real.exp (3 / (2 * 2)) := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (h.1 2 (by norm_num)).2.2.2

example : fixedFluxError 5 7 2 3 2 < fixedFluxError 5 7 2 3 1 := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.1 (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)

example : fixedFluxError 5 7 2 3 4 < fixedFluxError 5 7 2 3 5 := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact h.2.2.1 (by norm_num) (by norm_num) (by norm_num)

example : fixedFluxError 5 7 2 3 3 < fixedFluxError 5 7 2 3 2 ∧
    fixedFluxError 5 7 2 3 3 < fixedFluxError 5 7 2 3 4 := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hleft := h.2.2.2 2 (by norm_num)
  have hright := h.2.2.2 4 (by norm_num)
  refine ⟨lt_of_le_of_ne hleft.1 ?_, lt_of_le_of_ne hright.1 ?_⟩
  · intro he
    have := hleft.2.mp he.symm
    norm_num at this
  · intro he
    have := hright.2.mp he.symm
    norm_num at this

example : fixedFluxError 5 7 2 3 3 =
    Real.sqrt (2 * 5 / 7 : ℝ) * Real.sqrt 3 * Real.exp (3 / (2 * 3)) := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (h.1 3 (by norm_num)).2.2.2

example (ℓ : ℝ) (hℓ : 0 < ℓ) :
    fixedFluxError 5 7 2 3 ℓ = fixedFluxError 5 7 2 3 3 ↔ ℓ = 3 := by
  have h := optimal_decayLength 3 2 5 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (h.2.2.2 ℓ hℓ).2

end DomainsTest.Biology.MorphogenPositionalError
