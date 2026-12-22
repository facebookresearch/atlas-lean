/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.EventMeanConcentration
import Mathlib.Tactic.NormNum

/-!
# Checks for event-mean sediment concentration
-/

open EarthScience MeasureTheory Set
open scoped Function

variable (a b : ℝ) (hab : a < b) (Q C : ℝ → ℝ)
  (hQ : AEMeasurable Q (volume.restrict (Icc a b)))
  (hC : AEMeasurable C (volume.restrict (Icc a b)))
  (hQ₀ : ∀ t ∈ Icc a b, 0 ≤ Q t) (hC₀ : ∀ t ∈ Icc a b, 0 ≤ C t)
  (hQi : IntegrableOn Q (Icc a b)) (hCQi : IntegrableOn (fun t => C t * Q t) (Icc a b))
  (hV : 0 < ∫ t in Icc a b, Q t)

-- The positive branch uses both integrals over the entire event.
include hV in
example :
    eventMeanConcentration a b hab Q C hQ hC hQ₀ hC₀ hQi hCQi =
      some ((∫ t in Icc a b, C t * Q t) / ∫ t in Icc a b, Q t) := by
  simp [eventMeanConcentration, hV, WantedExt.EarthScience.event_sediment_load]

-- Two intervals carry 200 g in 1 m³ and 150 g in 3 m³. The mean is 0.0875 kg/m³ (87.5 mg/L).
include hV in
example (I : Bool → Set ℝ) (hI : ∀ i, OrdConnected (I i))
    (hd : Pairwise (Disjoint on I)) (hu : ⋃ i, I i = Icc a b)
    (hv₁ : (∫ t in I true, Q t) = 1) (hv₂ : (∫ t in I false, Q t) = 3)
    (hm₁ : (∫ t in I true, C t * Q t) = 0.2) (hm₂ : (∫ t in I false, C t * Q t) = 0.15) :
    eventMeanConcentration a b hab Q C hQ hC hQ₀ hC₀ hQi hCQi = some 0.0875 := by
  obtain ⟨hvol, hmean⟩ := eventMeanConcentration_eq_weighted_sum a b hab Q C hQ hC hQ₀ hC₀
    hQi hCQi hV I hI hd hu
  rw [hmean, hvol]
  norm_num [Finset.sum_filter, Fintype.sum_bool, hv₁, hv₂, hm₁, hm₂]

-- A dry outlet gives no observation, not an observation of zero.
example :
    eventMeanConcentration 0 1 (by norm_num) (fun _ => 0) (fun _ => 2)
      aemeasurable_const aemeasurable_const (fun _ _ => le_rfl) (fun _ _ => by norm_num)
      (integrable_const _) (integrable_const _) = none := by
  simp [eventMeanConcentration]

-- Sediment-free runoff, by contrast, has a measured concentration of zero.
example :
    eventMeanConcentration 0 1 (by norm_num) (fun _ => 3) (fun _ => 0)
      aemeasurable_const aemeasurable_const (fun _ _ => by norm_num) (fun _ _ => le_rfl)
      (integrable_const _) (integrable_const _) = some 0 := by
  norm_num [eventMeanConcentration, WantedExt.EarthScience.event_sediment_load, setIntegral_const,
    Real.volume_real_Icc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
