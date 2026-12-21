/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CrownSurvivalConditioning

/-!
# Tests for crown-survival conditioning

* A history with one shift at age `a` on its first crown lineage is valid when
  `0 ≤ a ≤ t`.
* On such a history with positive reference survival, the conditioned likelihood is the
  unconditioned likelihood divided by its survival divisor, and with no background shifts the
  forced crown survival lies strictly below that divisor.
-/

open MeasureTheory
open WantedExt.Biology.RateShiftBirthDeathWanted
open WantedExt.Biology.CrownSurvivalConditioningWanted
open scoped NNReal

example {Regime : Type*} (i j : Regime) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    (singleShiftHistory i j t a).Valid :=
  ⟨ha.trans hat, ⟨ha, hat, ha⟩, ha.trans hat⟩

example {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime) [IsProbabilityMeasure ν]
    (birth death : Regime → ℝ≥0) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death 0 1 u d 0 i t = some g)
    (B : Regime → ℝ → ℝ → ℝ)
    (hB : ∀ i a t, 0 ≤ a → a ≤ t →
      HasDerivWithinAt (B i a)
        (-((birth i : ℝ) + death i + (0 : ℝ≥0)) * B i a t +
          2 * birth i * B i a t * E ν birth death 0 1 i t) (Set.Ici a) t)
    (hterminal : ∀ i a, 0 ≤ a → B i a a = 1)
    (hnonneg : ∀ i a t, 0 ≤ a → a ≤ t → 0 ≤ B i a t)
    (i j : Regime) {a t : ℝ} (ha : 0 < a) (hat : a < t) (hb : birth i = birth j)
    (hd : death i < death j) (hpos : 0 < 1 - E ν birth death 0 1 i t) :
    (crown_survival_conditioning ν birth death 0 hbirth hdeath hfinite B hB hterminal
        hnonneg).1 (singleShiftHistory i j t a) =
      (singleShiftHistory i j t a).likelihood birth B /
        survivalDivisor ν birth death 0 (singleShiftHistory i j t a) ∧
    forcedShiftCrownSurvival ν birth death 0 i j t a <
      survivalDivisor ν birth death 0 (singleShiftHistory i j t a) := by
  set C := crown_survival_conditioning ν birth death 0 hbirth hdeath hfinite B hB hterminal
    hnonneg
  have hvalid : (singleShiftHistory i j t a).Valid :=
    ⟨ha.le.trans hat.le, ⟨ha.le, hat.le, ha.le⟩, ha.le.trans hat.le⟩
  exact ⟨(C.2.1 _ hvalid hpos).2, (C.2.2.2 rfl i j a t ha hat hb hd hpos).2.2.2⟩
