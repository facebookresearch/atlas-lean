/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.TargetDecoyLowerTail

/-!
# Test of lower-tail calibration with a within-spectrum tie
-/

open MeasureTheory ProbabilityTheory Finset Domains.Biology.Omics.TargetDecoyPValue

-- Singleton databases score equally within each spectrum, and the generator is in neither.
-- The count includes the tie at g and every strictly smaller score, not the larger scores.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℕ} (X : Fin q → Ω → ℝ) (g : Fin q) (hm : ∀ h, Measurable (X h))
    (hind : iIndepFun X μ) (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hc : Continuous (cdf (μ.map (X g)))) :
    (⨆ u : Set.Icc (0 : ℝ) 1, |μ.real {ω |
      (1 + ((univ.filter fun h => X h ω ≤ X g ω).card : ℝ)) / (q + 1) ≤ u.val} - u.val|) ≤
        2 / q := by
  have h := abs_cond_measureReal_bestScore_neg_le_sub_le (μ := μ) ({0} : Finset (Fin 3)) {1}
    (by simp) (by simp) (fun i _ => X i) (fun _ _ => 2) g
  simp [bestScore, inDatabase] at h
  have hm' : Measurable (fun x : ℝ => (x, x, false)) :=
    measurable_id.prodMk (measurable_id.prodMk measurable_const)
  exact h (fun i => hm'.comp (hm i)) (hind.comp _ fun _ => hm')
    (fun i j => (hid i j).comp hm') hc
