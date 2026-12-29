/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Discounted mean kernel for an ageing branching random walk

The kernel integrates an age-dependent birth rate against the unit exponential survival
weight. Its entries are nonnegative, preserve order and commute with finite nonnegative
scaling. For rates independent of age the kernel is the rate matrix itself.

The model is the one in the ATLAS page *Survival thresholds of an ageing branching random walk*,
Model. The page credits D. Bertacchi, E. Montanaro and F. Zucca, *Branching random walks with
ageing*, Mathematics 14 (2026), 1088, §2 (not read; unverified).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AgeingBranchingRandomWalk

variable {X : Type*}

/-- For sites `x, y`, the discounted mean kernel integrates the nonnegative birth rate
`r x y t` from `x` to `y` at age `t` against `exp (-t)` over positive ages. We use the
lower Lebesgue integral, allowing infinite entries. Values at nonpositive ages are ignored.
No additional intensity factor multiplies the given rate. -/
def discountedMeanKernel (r : X → X → ℝ → ℝ≥0) (x y : X) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), (r x y t : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t))

/-- When the discounted rate from `x` to `y` is integrable on positive ages, its ordinary
real integral is nonnegative and agrees with the corresponding extended kernel entry. -/
theorem discountedMeanKernel_integral (r : X → X → ℝ → ℝ≥0) (x y : X)
    (h : IntegrableOn (fun t => (r x y t : ℝ) * Real.exp (-t)) (Ioi 0)) :
    let k := ∫ t in Ioi (0 : ℝ), (r x y t : ℝ) * Real.exp (-t)
    0 ≤ k ∧ discountedMeanKernel r x y = ENNReal.ofReal k := by
  have hnn (t : ℝ) : 0 ≤ (r x y t : ℝ) * Real.exp (-t) :=
    mul_nonneg (r x y t).coe_nonneg (Real.exp_pos _).le
  refine ⟨integral_nonneg hnn, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hnn)]
  simp only [discountedMeanKernel, ENNReal.ofReal_mul (r x y _).coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

/-- If the rate from `x` to `y` increases almost everywhere on positive ages, its
discounted kernel entry cannot decrease. -/
theorem discountedMeanKernel_mono {r s : X → X → ℝ → ℝ≥0} {x y : X}
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), r x y t ≤ s x y t) :
    discountedMeanKernel r x y ≤ discountedMeanKernel s x y := by
  apply lintegral_mono_ae
  filter_upwards [h] with t ht using mul_le_mul_left (ENNReal.coe_le_coe.mpr ht) _

/-- Scaling every birth rate by a finite nonnegative multiplier `c` multiplies each
discounted entry by `c`, with `0 * ∞ = 0`. -/
theorem discountedMeanKernel_scale (c : ℝ≥0) (r : X → X → ℝ → ℝ≥0) (x y : X) :
    discountedMeanKernel (fun i j t => c * r i j t) x y = c * discountedMeanKernel r x y := by
  simp only [discountedMeanKernel, ENNReal.coe_mul, mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- For an age-independent matrix of nonnegative birth rates, each entry of the
discounted kernel equals the corresponding rate. -/
theorem discountedMeanKernel_const (a : X → X → ℝ≥0) (x y : X) :
    discountedMeanKernel (fun i j _ => a i j) x y = a x y := by
  have h := discountedMeanKernel_integral (fun i j _ => a i j) x y
    ((integrableOn_exp_neg_Ioi 0).const_mul (a x y : ℝ))
  simpa only [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one,
    ENNReal.ofReal_coe_nnreal] using h.2

end AgeingBranchingRandomWalk
