/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Radiative flux response to an ocean warming pattern

Cell sensitivities determine the global flux response to a prescribed sea temperature change.

## i. Overview

Fix one atmospheric model, its control state, the sea ice cover and the external forcing.
At monthly or longer time scales assume an instantaneous linear response `L` of the
global mean net downward radiative flux at the top of the atmosphere. Its inputs
are sea surface temperature changes on the ice-free ocean cells.

The denominator averages over those cells alone. The identity uses the exact linear
map, with no assumption about the accuracy of sensitivity estimates from finite patches.

## ii. Key results

- `flux_numerator` reconstructs the area-scaled response even at zero mean change.
- `flux_per_mean_warming` gives the ratio for any pattern with nonzero mean change.
- `flux_per_mean_warming_mem_Icc` bounds that ratio when no cell cools.

## iii. Table of contents

- A. Cell sensitivities and the flux numerator
- B. Response per unit change of mean ocean temperature

## iv. References

- [J. Bloch-Johnson et al., *The Green's Function Model Intercomparison Project (GFMIP)
  Protocol* (§1, p. 2, §2, pp. 3–6, (2) and the following display,
  §2.1, p. 8)][blochjohnson2024gfmip].
- Mathlib, `LinearAlgebra.Pi`, `LinearMap.sum_single_apply`.
-/

namespace PhyslibExt.EarthScience.OceanWarmingPattern

variable {ι : Type*} [Fintype ι]

/-! ## A. Cell sensitivities and the flux numerator -/

/-- For a finite nonempty grid of ice-free ocean cells with positive areas `a`,
the mean temperature change weights each change `x i` by its fraction of ocean area. -/
@[expose] public noncomputable def oceanMean (a x : ι → ℝ) : ℝ :=
  (∑ i, a i)⁻¹ * ∑ i, a i * x i

open Classical in
/-- For positive cell areas `a` and a linear flux response `L`, the sensitivity of cell `i`
is the response to warming that cell alone by one unit, divided by its area fraction.

Source: [J. Bloch-Johnson et al., *The Green's Function Model Intercomparison Project (GFMIP)
Protocol* (§2, p. 5, (2))][blochjohnson2024gfmip]. -/
@[expose] public noncomputable def localSensitivity (a : ι → ℝ)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (i : ι) : ℝ :=
  (∑ j, a j) / a i * L (Pi.single i 1)

variable {a : ι → ℝ}

/-- For nonzero cell areas and any linear response `L`, summing cell sensitivities
times area and temperature change gives total area times the flux response.
The identity holds even if the area-weighted temperature changes cancel. -/
public lemma flux_numerator (ha : ∀ i, a i ≠ 0) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    ∑ i, localSensitivity a L i * a i * x i = (∑ i, a i) * L x := by
  classical
  have hexp : ∑ i, L (Pi.single i (x i)) = L x := by
    rw [← map_sum, LinearMap.sum_single_apply (fun _ : ι => ℝ)]
  rw [← hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (Pi.single i (x i) : ι → ℝ) = x i • Pi.single i (1 : ℝ) := by
    simpa only [smul_eq_mul, mul_one] using Pi.single_smul' i (x i) (1 : ℝ)
  rw [he, map_smul, smul_eq_mul, localSensitivity, mul_right_comm _ (L _) (a i),
    div_mul_cancel₀ _ (ha i)]
  ac_rfl

/-! ## B. Response per unit change of mean ocean temperature -/

variable [Nonempty ι]

/-- On a finite nonempty grid of ice-free ocean cells of positive areas `a`, let `L`
give the linear response of global mean net downward top-of-atmosphere radiative flux.
For any temperature pattern `x` with nonzero area-weighted sum, the flux response per
unit change in mean ocean temperature is the average of the cell sensitivities with
signed weights proportional to `a i * x i`.

Source: [J. Bloch-Johnson et al., *The Green's Function Model Intercomparison Project (GFMIP)
Protocol* (§2, p. 5, (2) and the unnumbered identity on p. 6,
§2.1, p. 8)][blochjohnson2024gfmip]. -/
public theorem flux_per_mean_warming (ha : ∀ i, 0 < a i) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (x : ι → ℝ) (hx : ∑ i, a i * x i ≠ 0) :
    L x / oceanMean a x = (∑ i, localSensitivity a L i * a i * x i) / ∑ i, a i * x i := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hm : oceanMean a x ≠ 0 := mul_ne_zero (inv_ne_zero hA.ne') hx
  apply (div_eq_div_iff hm hx).mpr
  rw [flux_numerator (fun i => (ha i).ne'), oceanMean, mul_mul_mul_comm (∑ i, a i) (L x),
    mul_inv_cancel₀ hA.ne', one_mul]

/-- On a finite grid of positive-area cells, suppose no cell cools and at least one
warms. If every cell sensitivity of the linear response `L` lies between `lo` and `hi`,
the response per unit of mean warming lies between the same two bounds. -/
public lemma flux_per_mean_warming_mem_Icc (ha : ∀ i, 0 < a i) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∃ i, 0 < x i) {lo hi : ℝ}
    (hb : ∀ i, localSensitivity a L i ∈ Set.Icc lo hi) :
    L x / oceanMean a x ∈ Set.Icc lo hi := by
  have hnn (i : ι) : 0 ≤ a i * x i := mul_nonneg (ha i).le (hx i)
  obtain ⟨j, hj⟩ := hw
  have hpos : 0 < ∑ i, a i * x i :=
    lt_of_lt_of_le (mul_pos (ha j) hj)
      (Finset.single_le_sum (f := fun i => a i * x i) (fun i _ => hnn i) (Finset.mem_univ j))
  rw [flux_per_mean_warming ha L x hpos.ne', Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos,
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i).1 (hnn i)
  · exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i).2 (hnn i)

end PhyslibExt.EarthScience.OceanWarmingPattern
