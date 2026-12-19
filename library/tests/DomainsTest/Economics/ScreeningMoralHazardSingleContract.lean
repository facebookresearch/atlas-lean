/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ScreeningMoralHazardSingleContract
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for `Domains.Economics.ScreeningMoralHazardSingleContract`

With two outputs, failure and success, the direction `h = (-1, 1)` and output probabilities
bounded below by a positive constant, the statistic `h_i / p̄_i` is negative at failure and
positive at success. So an optimal single contract pays only at success (a pure bonus) or only
at failure; here for a single type, with the probability measure the point mass.
-/

open MeasureTheory
open Domains.Economics.ScreeningMoralHazard Domains.Economics.ScreeningMoralHazardSingleContract

example {E : Type*} [TopologicalSpace E] (M : Model Unit E 2) {plow : ℝ} (hplow : 0 < plow)
    (hp : ∀ θ e i, plow ≤ M.prob θ e i) {I : E → Unit → ℝ}
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * ![-1, 1] i)
    (m : Mechanism M) {w : Fin 2 → ℝ} (hw : m.OffersSingleContract w)
    (hopt : ∀ m' : Mechanism M,
      Integrable (fun θ => M.principalPayoff θ (m'.effort θ) (m'.contract θ))
          (Measure.dirac ()) →
        ∫ θ, M.principalPayoff θ (m'.effort θ) (m'.contract θ) ∂(Measure.dirac ()) ≤
          ∫ θ, M.principalPayoff θ (m.effort θ) (m.contract θ) ∂(Measure.dirac ())) :
    w 0 = 0 ∨ w 1 = 0 := by
  have h := optimal_single_contract_pays_at_extreme_likelihood_ratio M (Measure.dirac ())
    hplow hp hMS m hw (fun _ => Subsingleton.measurable) hopt
  simp only [integral_dirac] at h
  have h0 : 0 < M.prob () (m.effort ()) 0 := lt_of_lt_of_le hplow (hp () _ 0)
  have h1 : 0 < M.prob () (m.effort ()) 1 := lt_of_lt_of_le hplow (hp () _ 1)
  have hlt : -1 / M.prob () (m.effort ()) 0 < 1 / M.prob () (m.effort ()) 1 := by
    have : -1 / M.prob () (m.effort ()) 0 < 0 := div_neg_of_neg_of_pos (by norm_num) h0
    have : 0 < 1 / M.prob () (m.effort ()) 1 := by positivity
    linarith
  rcases h with h | h
  · exact Or.inl (h 0 ⟨1, hlt⟩)
  · exact Or.inr (h 1 ⟨0, hlt⟩)
