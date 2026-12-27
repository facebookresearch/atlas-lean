/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TravelNetworkInfectiveMovement
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the stochastic movement of infectives on a travel network

* One infective and two destinations, each with probability `1 / 2`: its raw counts all vanish
  with probability `1 / 4`.
* Mean raw count `E[M̃_01] = 2 · (1 / 2) = 1` for two infectives.
* Raw counts that sum to the patch total are kept, whatever the rounding map; when they all
  vanish, the supplied counts are used.
* Three cities with one infective each, every trial succeeding: each raw count is `1`, the
  rescaled counts are `1 / 3`, nearest rounding gives `0`, and no infective is left, so the
  rounded rule does not conserve infectives.
* The law of the new infective counts is a probability measure.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Movement", https://doi.org/10.1038/s41586-020-2293-x.
-/

namespace DomainsTest.Biology.Epidemiology.TravelNetworkInfectiveMovement

open MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.TravelNetworkInfectiveMovement

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def nearest : ℝ → ℕ := fun x => (round x).toNat

-- One infective, two destinations with probability `1 / 2` each: no raw count with
-- probability `1 / 4`.
example : (trialLaw (fun _ _ : Fin 2 => half) (fun _ => 1)).real
    {B | ∑ j, rawCount B 0 j = 0} = 1 / 4 := by
  rw [trialLaw_real_sum_rawCount_eq_zero]
  simp [half]
  norm_num

-- Two infectives, destination probability `1 / 2`: mean raw count `1`.
example : ∫ B, (rawCount B 0 1 : ℝ) ∂trialLaw (fun _ _ : Fin 2 => half) (fun _ => 2) = 1 := by
  rw [integral_rawCount]
  simp [half]

-- Everyone stays: the raw counts sum to the patch total and are kept, whatever the rounding.
example (rounding : ℝ → ℕ) (fallback : Fin 2 → Fin 2 → ℕ) (j : Fin 2) :
    newInfectives rounding fallback
      (fun x : Trial (fun _ : Fin 2 => 1) => decide (x.1 = x.2.2)) j = 1 := by
  fin_cases j <;> simp [newInfectives, movedCount, rawCount, Fin.sum_univ_two]

-- No trial succeeds: the supplied counts are used.
example (rounding : ℝ → ℕ) (fallback : Fin 2 → Fin 2 → ℕ) (i j : Fin 2) :
    movedCount rounding fallback (fun _ : Trial (fun _ : Fin 2 => 1) => false) i j =
      fallback i j := by
  simp [movedCount, rawCount]

-- Every trial succeeds in three cities with one infective each: nearest rounding of the
-- rescaled counts `1 / 3` leaves no infective out of three.
example (fallback : Fin 3 → Fin 3 → ℕ) :
    ∑ j, newInfectives nearest fallback (fun _ : Trial (fun _ : Fin 3 => 1) => true) j = 0 ∧
      ∑ i : Fin 3, (fun _ : Fin 3 => 1) i = 3 := by
  have hraw : ∀ i l : Fin 3, rawCount (fun _ : Trial (fun _ : Fin 3 => 1) => true) i l = 1 := by
    intro i l
    simp [rawCount]
  have hround : nearest (1 / 3) = 0 := by
    have h : round ((1 : ℝ) / 3) = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]
      constructor <;> norm_num
    rw [nearest, h]
    rfl
  refine ⟨?_, by simp⟩
  have hmove : ∀ i j : Fin 3,
      movedCount nearest fallback (fun _ : Trial (fun _ : Fin 3 => 1) => true) i j = 0 := by
    intro i j
    simp only [movedCount, rescaledCount, hraw, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    norm_num [hround]
  simp [newInfectives, hmove]

example : IsProbabilityMeasure
    (movementLaw (fun _ _ : Fin 2 => half) nearest (fun _ _ => 0) (fun _ => 1)) :=
  inferInstance

end DomainsTest.Biology.Epidemiology.TravelNetworkInfectiveMovement
