/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Quadratic lower bounds and norm comparisons for spatial averages -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- On a probability space, let `u`, `u²` and `r` be integrable real functions. If `A ≥ 0`
and `A u² - B u ≤ r` almost everywhere, then `A (∫ u)² - B ∫ u ≤ ∫ r`. In particular this
uses the spatial average, not an unnormalized integral on a domain of arbitrary volume.

Sources: Jensen's inequality; derived here for the quadratic estimate in Parshad et al.,
*Large and small data blow-up solutions in the Trojan Y chromosome model*, §3,
https://arxiv.org/abs/1907.06079. -/
theorem quadratic_mean_le_integral_of_ae_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {u r : X → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hu : Integrable u ν)
    (hu₂ : Integrable (fun x => u x ^ 2) ν) (hr : Integrable r ν)
    (h : ∀ᵐ x ∂ν, A * u x ^ 2 - B * u x ≤ r x) :
    A * (∫ x, u x ∂ν) ^ 2 - B * (∫ x, u x ∂ν) ≤ ∫ x, r x ∂ν := by
  have hj := (Even.convexOn_pow (𝕜 := ℝ) (show Even 2 from ⟨1, rfl⟩)).map_integral_le
    (μ := ν) (continuous_id.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hu hu₂
  have hm := integral_mono_ae ((hu₂.const_mul A).sub (hu.const_mul B)) hr h
  change (∫ x, A * u x ^ 2 - B * u x ∂ν) ≤ _ at hm
  rw [integral_sub (hu₂.const_mul A) (hu.const_mul B), integral_const_mul, integral_const_mul] at hm
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hj hA) _).trans hm

/-- For a family of real functions on a probability space, a filter of times `l`, and an
extended-real exponent `p ≥ 1` (including infinity), if the `L¹` seminorm has infinite
limit superior along `l`, then so does the `Lᵖ` seminorm. This covers normalized volume
on a domain of positive finite volume. The implication itself does not assume measurability.
To interpret the infinite limit superior as analytic blow-up, the spatial profiles must be
a.e. strongly measurable: otherwise Mathlib sets `eLpNorm` to infinity by definition.

Sources: the probability-measure form of Hölder's inequality; Parshad et al.,
*Large and small data blow-up solutions in the Trojan Y chromosome model*, §3,
https://arxiv.org/abs/1907.06079. -/
theorem limsup_eLpNorm_eq_top_of_one {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {u : ι → X → ℝ} {l : Filter ι} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : limsup (fun t => eLpNorm (u t) 1 ν) l = ⊤) :
    limsup (fun t => eLpNorm (u t) p ν) l = ⊤ := by
  apply top_unique
  rw [← h]
  exact limsup_le_limsup (.of_forall fun _ => eLpNorm_le_eLpNorm_of_exponent_le hp)

end MeasureTheory
