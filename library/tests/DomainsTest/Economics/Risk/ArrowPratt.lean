/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Risk.ArrowPratt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

/-! # Tests for `Domains.Economics.Risk.ArrowPratt`

CRRA with `γ = 2` has relative risk aversion `2` and absolute risk aversion `γ / x = 1/2` at `x =
4`; CARA with `a = 3` has absolute risk aversion `3`; the log case has relative risk aversion `1`.
Jensen's inequality, weak and strict, for the square-root utility on `[0, ∞)`.
-/

open MathlibExt.Economics.Risk
open Real

namespace MathlibExtTest.Economics.Risk.ArrowPratt

example : relativeRiskAversion (crraUtility 2) 3 = 2 :=
  relativeRiskAversion_crraUtility 2 (show (0:ℝ) < 3 by norm_num)

example : absoluteRiskAversion (crraUtility 2) 4 = 1 / 2 := by
  have h := relativeRiskAversion_crraUtility 2 (show (0:ℝ) < 4 by norm_num)
  simp only [relativeRiskAversion] at h
  linarith

example : absoluteRiskAversion (caraUtility 3) 5 = 3 :=
  absoluteRiskAversion_caraUtility (by norm_num) 5

example : relativeRiskAversion (crraUtility 1) 7 = 1 :=
  relativeRiskAversion_crraUtility 1 (show (0:ℝ) < 7 by norm_num)

open MeasureTheory in
/-- Jensen for the square-root utility on `[0, ∞)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (h0 : ∀ ω, X ω ∈ Set.Ici (0 : ℝ))
    (hs : Integrable (fun ω => Real.sqrt (X ω)) P) :
    ∫ ω, Real.sqrt (X ω) ∂P ≤ Real.sqrt (∫ ω, X ω ∂P) :=
  (integral_mem_and_integral_comp_le P Set.ordConnected_Ici Real.strictConcaveOn_sqrt.concaveOn
    hX h0 hs).2

open MeasureTheory in
/-- The square-root utility on `[0, ∞)` is strictly risk averse for an integrable lottery that
is not almost surely constant. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (h0 : ∀ ω, X ω ∈ Set.Ici (0 : ℝ))
    (hs : Integrable (fun ω => Real.sqrt (X ω)) P) (hnc : ¬ ∃ c : ℝ, X =ᵐ[P] fun _ => c) :
    ∫ ω, Real.sqrt (X ω) ∂P < Real.sqrt (∫ ω, X ω ∂P) :=
  (integral_mem_and_integral_comp_le_and_eq_iff P Set.ordConnected_Ici
    Real.strictConcaveOn_sqrt hX h0 hs).2.2.2 hnc

end MathlibExtTest.Economics.Risk.ArrowPratt
