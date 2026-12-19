/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.BergerCoburnSum

/-!
# Tests for the summed Berger–Coburn blocks

* The block `g_4` vanishes at infinity.
* The radii `R_k` make the weighted Toeplitz constants `2^{-k}`; at `k = 0` it is `1`.
* The counterexample is admissible, Toeplitz bounded, and has unbounded heat transform, so it
  violates the forward implication of the conjecture.
* `conjecture_refuted`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.BergerCoburnSumTests

open MeasureTheory Complex Filter Topology
open MathlibExt.Analysis.BergerCoburnHeatFlowWanted
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnSum

example : Tendsto (blockSymbol 4) (cocompact ℂ) (𝓝 0) := tendsto_blockSymbol_cocompact 4

example : ((0 : ℕ) + 1 : ℝ) * (Real.sqrt 2 / blockRadius 0) = 1 := by
  simpa using weight_mul_toeplitzConst 0

example : ¬ ∀ g : ℂ → ℂ, Measurable g →
    (∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) →
      ToeplitzBounded g → ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M := by
  intro h
  obtain ⟨g, hm, hadm, ht, hh⟩ := exists_counterexample
  exact hh (h g hm hadm ht)

example : ¬ conjecture := conjecture_refuted

#print axioms freqFunctional
#print axioms tendsto_freqFunctional
#print axioms tendsto_blockSymbol_cocompact
#print axioms slot_disjoint
#print axioms sumSymbol_of_mem
#print axioms measurable_sumSymbol
#print axioms norm_sumSymbol_le
#print axioms integrable_sumSymbol_mul_coherent_sq
#print axioms integrable_sumSymbol_heat
#print axioms norm_integral_sumSymbol_combo_le
#print axioms re_heatTransform_sumSymbol_ge
#print axioms exists_counterexample_of_blocks
#print axioms weight_mul_toeplitzConst
#print axioms exists_counterexample
#print axioms conjecture_refuted

end MathlibExtTest.Analysis.InnerProductSpace.BergerCoburnSumTests
