/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock

/-!
# Tests for the Berger–Coburn block

* The Moyal identity for a single coherent state: `∫ e^{|ξ|²/2} |⟨e_ξ k_0, k_0⟩|² dξ = 2π`.
* The block `g_4` has heat transform `1` at the origin, is nonnegative everywhere, and its
  Toeplitz form is bounded by `√2 / 4` on `k_0`.
* The ratio `H g_R(0) / ‖T_{g_R}‖` is unbounded in `R`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.BergerCoburnBlockTests

open MeasureTheory Complex
open MathlibExt.Analysis.BergerCoburnHeatFlowWanted
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock
open scoped ComplexOrder

/-- A single coherent state as a combination. -/
noncomputable abbrev one (a : ℂ) : Fin 1 → ℂ := fun _ => a

example : ∫ ξ, moyalDensity (combo (one 0) (one 1)) (combo (one 0) (one 1)) ξ = 2 * Real.pi := by
  rw [integral_moyalDensity]
  have h : ∫ z, ‖combo (one 0) (one 1) z‖ ^ 2 ∂fockMeasure = 1 := by
    simp only [combo, Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact integral_norm_coherent_sq 0
  rw [h]; ring

example : heatTransform (blockSymbol 4) 0 = 1 := heatTransform_blockSymbol_zero (by norm_num)

example (z : ℂ) : 0 ≤ heatTransform (blockSymbol 4) z := heatTransform_blockSymbol_nonneg 4 z

example : ToeplitzBounded (blockSymbol 4) := toeplitzBounded_blockSymbol (by norm_num)

example :
    ‖∫ z, blockSymbol 4 z * coherent 0 z * (starRingEnd ℂ) (coherent 0 z) ∂fockMeasure‖ ≤
      Real.sqrt 2 / 4 := by
  have h := norm_integral_blockSymbol_combo_le (R := 4) (by norm_num) (one 0) (one 1) (one 0)
    (one 1)
  have hc : combo (one 0) (one 1) = coherent 0 := by funext z; simp [combo]
  rw [hc, l2Norm_coherent] at h
  simpa using h

example (a : ℂ) : Integrable (fun z => ‖blockSymbol 4 z * coherent a z‖ ^ 2) fockMeasure :=
  integrable_blockSymbol_mul_coherent_sq (by norm_num) a

example : ¬ ∃ C : ℝ, ∀ R > 0, ‖heatTransform (blockSymbol R) 0‖ ≤ C * (Real.sqrt 2 / R) := by
  rintro ⟨C, hC⟩
  obtain ⟨R, hR, h⟩ := exists_block_heat_gt C
  exact absurd (hC R hR) (not_le.2 h)

#print axioms integral_gaussC
#print axioms matrixCoeff_eq
#print axioms integral_moyal_term
#print axioms integral_moyal_combo
#print axioms integral_moyalDensity
#print axioms heatTransform_blockSymbol
#print axioms heatTransform_blockSymbol_nonneg
#print axioms heatTransform_blockSymbol_zero
#print axioms integral_blockSymbol_combo
#print axioms norm_integral_blockSymbol_combo_le
#print axioms toeplitzBounded_blockSymbol
#print axioms norm_blockSymbol_le
#print axioms integrable_blockSymbol_mul_coherent_sq
#print axioms bergerCoburn_block
#print axioms exists_block_heat_gt

end MathlibExtTest.Analysis.InnerProductSpace.BergerCoburnBlockTests
