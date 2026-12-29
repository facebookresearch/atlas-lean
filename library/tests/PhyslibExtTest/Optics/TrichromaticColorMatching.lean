/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Optics.TrichromaticColorMatching
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the trichromatic linear model of color matching

The indicators of the bands `(0, 1]`, `(1, 2]` and `(2, 3]` of `[0, 3]` are three nonnegative,
linearly independent sensitivities, so `TrichromaticModel 0 3` is inhabited. The tests compute
the responses and chromaticities of lights spread evenly over one band, of a mixture of two such
lights, and of the zero light.
-/

open MeasureTheory PhyslibExt.Physics.Colorimetry
open scoped BigOperators ENNReal NNReal

namespace PhyslibExtTest.Optics.TrichromaticColorMatching

noncomputable section

/-- Lebesgue measure on `[0, 3]`. -/
private abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 3)

/-- The three bands `(0, 1]`, `(1, 2]` and `(2, 3]`. -/
private def band : Fin 3 → Set ℝ := ![Set.Ioc 0 1, Set.Ioc 1 2, Set.Ioc 2 3]

private lemma band_measurableSet (i : Fin 3) : MeasurableSet (band i) := by
  fin_cases i <;> exact measurableSet_Ioc

private lemma band_subset (i : Fin 3) : band i ⊆ Set.Icc 0 3 := by
  fin_cases i <;> intro x hx <;> simp only [band, Set.mem_Icc] at hx ⊢ <;>
    constructor <;> linarith [hx.1, hx.2]

private lemma band_inter_band {i j : Fin 3} (h : i ≠ j) : band i ∩ band j = ∅ := by
  ext x
  fin_cases i <;> fin_cases j <;> simp_all [band] <;> intros <;> linarith

private lemma measureReal_band (i : Fin 3) : μ.real (band i) = 1 := by
  rw [measureReal_restrict_apply (band_measurableSet i), Set.inter_eq_left.2 (band_subset i)]
  fin_cases i <;> norm_num [band, Real.volume_real_Ioc]

/-- The indicator of band `i`, as an essentially bounded sensitivity. -/
private def sens (i : Fin 3) : Lp ℝ ∞ μ :=
  indicatorConstLp ∞ (band_measurableSet i) (measure_ne_top μ _) 1

/-- The indicator of band `i`, as an integrable spectrum. -/
private def spectrum (i : Fin 3) : Lp ℝ 1 μ :=
  indicatorConstLp 1 (band_measurableSet i) (measure_ne_top μ _) 1

private lemma sens_ae (i : Fin 3) :
    (sens i : ℝ → ℝ) =ᵐ[μ] (band i).indicator fun _ => (1 : ℝ) := by
  unfold sens
  exact indicatorConstLp_coeFn

private lemma spectrum_ae (i : Fin 3) :
    (spectrum i : ℝ → ℝ) =ᵐ[μ] (band i).indicator fun _ => (1 : ℝ) := by
  unfold spectrum
  exact indicatorConstLp_coeFn

private lemma integral_spectrum_mul_sens (j i : Fin 3) :
    ∫ x, spectrum j x * sens i x ∂μ = if i = j then 1 else 0 := by
  have h : (fun x => spectrum j x * sens i x) =ᵐ[μ]
      (band j ∩ band i).indicator fun _ => (1 : ℝ) := by
    filter_upwards [spectrum_ae j, sens_ae i] with x hj hi
    rw [hj, hi]
    by_cases hxj : x ∈ band j <;> by_cases hxi : x ∈ band i <;>
      simp [Set.indicator, hxj, hxi]
  rw [integral_congr_ae h,
    integral_indicator_const _ ((band_measurableSet j).inter (band_measurableSet i)), smul_eq_mul,
    mul_one]
  by_cases hij : i = j
  · subst hij
    rw [Set.inter_self, measureReal_band, ite_eq_left rfl]
  · rw [band_inter_band (Ne.symm hij), measureReal_empty, ite_eq_right hij]

/-- Pairing with the spectrum of band `j`. -/
private def pairing (j : Fin 3) : Lp ℝ ∞ μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ∞ (spectrum j)

private lemma pairing_sens (j i : Fin 3) : pairing j (sens i) = if i = j then 1 else 0 := by
  rw [pairing, ContinuousLinearMap.lpPairing_eq_integral]
  simpa using integral_spectrum_mul_sens j i

private lemma sens_independent : LinearIndependent ℝ sens := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (pairing j) hg
  simpa [map_sum, pairing_sens] using h

private lemma indicator_band_nonneg (i : Fin 3) (x : ℝ) :
    0 ≤ (band i).indicator (fun _ => (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

/-- The model whose sensitivities are the indicators of the three bands. -/
private def bandModel : TrichromaticModel 0 3 where
  sensitivity := sens
  sensitivity_nonneg i := by
    filter_upwards [sens_ae i] with x hx
    rw [hx]
    exact indicator_band_nonneg i x
  sensitivity_independent := sens_independent

/-- The light spread evenly over band `j`. -/
private def bandLight (j : Fin 3) : Light 0 3 :=
  ⟨spectrum j, by
    filter_upwards [spectrum_ae j] with x hx
    rw [hx]
    exact indicator_band_nonneg j x⟩

/-- The light spread over band `j` excites only the `j`th sensitivity, with unit response. -/
private lemma response_bandLight (j : Fin 3) :
    bandModel.response (bandLight j).val = fun i => if i = j then 1 else 0 := by
  funext i
  rw [TrichromaticModel.response_apply]
  exact integral_spectrum_mul_sens j i

-- The first band's light has response `(1, 0, 0)` and chromaticity `(1, 0, 0)`.
example : bandModel.response (bandLight 0).val = ![1, 0, 0] := by
  rw [response_bandLight]
  funext i
  fin_cases i <;> simp

example : bandModel.chromaticity (bandLight 0) = some ![1, 0, 0] := by
  have hne : bandModel.response (bandLight 0).val ≠ 0 := fun h => by
    simpa [response_bandLight] using congrFun h 0
  rw [TrichromaticModel.chromaticity, ite_eq_right hne, response_bandLight]
  congr 1
  funext i
  fin_cases i <;> simp

-- Mixing the first band's light with twice the second band's light gives the response
-- `(1, 2, 0)`, whose component sum is `3`. Its chromaticity `(1/3, 2/3, 0)` combines the
-- chromaticities `(1, 0, 0)` and `(0, 1, 0)` with weights `1/3` and `2/3`, proportional to the
-- component sums `1` and `2`.
example :
    bandModel.response ((bandLight 0).add ((bandLight 1).scale 2)).val = ![1, 2, 0] := by
  simp only [Light.add, Light.scale, map_add, map_smul, response_bandLight]
  funext i
  fin_cases i <;> norm_num

example :
    bandModel.chromaticity ((bandLight 0).add ((bandLight 1).scale 2)) =
      some ((1 / 3 : ℝ) • ![1, 0, 0] + (2 / 3 : ℝ) • ![0, 1, 0]) := by
  have hr : bandModel.response ((bandLight 0).add ((bandLight 1).scale 2)).val = ![1, 2, 0] := by
    simp only [Light.add, Light.scale, map_add, map_smul, response_bandLight]
    funext i
    fin_cases i <;> norm_num
  have hne : (![1, 2, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  rw [TrichromaticModel.chromaticity, hr, ite_eq_right hne]
  congr 1
  funext i
  fin_cases i <;> norm_num [Fin.sum_univ_three]

-- The zero light has zero response and no chromaticity, in every model.
example {lo hi : ℝ} (M : TrichromaticModel lo hi) :
    let I : Light lo hi := ⟨0, (Lp.coeFn_zero ..).mono fun x hx => by rw [hx]; rfl⟩
    M.response I.val = 0 ∧ M.chromaticity I = none := by
  classical
  simp [TrichromaticModel.chromaticity]

end

end PhyslibExtTest.Optics.TrichromaticColorMatching
