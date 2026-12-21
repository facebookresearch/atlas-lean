/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LevyConcentrationFunction
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for Lévy's concentration function

* The two fair atoms `μ = (δ₀ + δ₁) / 2` with `r = 1`: `Q(μ; 1) = 1`, since `[0, 1]` has mass `1`.
  Item 3, with item 1 for the probability measure `μ ∗ μ⁻`, then forces
  `(μ ∗ μ⁻) [-1, 1] = 1` and `Q(μ ∗ μ⁻; 2) = 1`, without computing the convolution.
* Item 2 for a Dirac mass, and the form with the minimum.
-/

set_option autoImplicit false

namespace MathlibExt.Probability.LevyConcentrationFunctionTests

open MeasureTheory MathlibExt.Probability.LevyConcentrationFunction
open scoped ENNReal

/-- The two fair atoms at `0` and `1`. -/
private noncomputable def twoAtoms : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

private theorem twoAtoms_apply_of_mem {s : Set ℝ} (h0 : (0 : ℝ) ∈ s) (h1 : (1 : ℝ) ∈ s) :
    twoAtoms s = 1 := by
  rw [twoAtoms, smul_apply, add_apply, Measure.dirac_apply_of_mem h0,
    Measure.dirac_apply_of_mem h1, one_add_one_eq_two, smul_eq_mul,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private instance : IsProbabilityMeasure twoAtoms :=
  ⟨twoAtoms_apply_of_mem (Set.mem_univ _) (Set.mem_univ _)⟩

-- `Q(μ; 1) = 1` for the two fair atoms.
example : concentration twoAtoms 1 = 1 := by
  obtain ⟨⟨-, hle, hint, -⟩, -⟩ := concentration_properties twoAtoms 1
  refine le_antisymm (by simpa using hle) ?_
  have h := hint 0
  rwa [zero_add, measureReal_def, twoAtoms_apply_of_mem (by simp) (by simp),
    ENNReal.toReal_one] at h

-- Item 3 forces the mass of `[-1, 1]` under the law of `X - X'`, and `Q(μ ∗ μ⁻; 2)`.
example : (twoAtoms ∗ twoAtoms.map Neg.neg).real (Set.Icc (-1) 1) = 1 ∧
    concentration (twoAtoms ∗ twoAtoms.map Neg.neg) 2 = 1 := by
  obtain ⟨⟨-, -, hint, -⟩, -, hsq, hdouble⟩ := concentration_properties twoAtoms 1
  obtain ⟨⟨-, htot, -, -⟩, -⟩ := concentration_properties (twoAtoms ∗ twoAtoms.map Neg.neg) 2
  have hQ : 1 ≤ concentration twoAtoms 1 := by
    have h := hint 0
    rwa [zero_add, measureReal_def, twoAtoms_apply_of_mem (by simp) (by simp),
      ENNReal.toReal_one] at h
  rw [mul_one] at hdouble
  rw [probReal_univ] at htot
  have h1 : 1 ≤ (twoAtoms ∗ twoAtoms.map Neg.neg).real (Set.Icc (-1) 1) := by
    nlinarith
  exact ⟨le_antisymm (hdouble.trans htot) h1, le_antisymm htot (h1.trans hdouble)⟩

-- Item 2 for a Dirac mass: `Q(δ₀ ∗ ν; r) ≤ Q(δ₀; r)`.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ) :
    concentration (Measure.dirac 0 ∗ ν) r ≤ concentration (Measure.dirac 0) r :=
  ((concentration_properties (Measure.dirac 0) r).2.1 ν).1

-- The form with the minimum for two probability measures.
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℝ) :
    concentration (μ ∗ ν) r ≤ min (concentration μ r) (concentration ν r) :=
  ((concentration_properties μ r).2.1 ν).2 inferInstance

end MathlibExt.Probability.LevyConcentrationFunctionTests
