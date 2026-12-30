/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SplittingTreeScale

/-! Tests for the generating functions of the population size of a splitting tree: at `s = 0` the
scale function is the exponential of the integrated probability that the population is not extinct,
and its value at time `0` is `1`. -/

namespace DomainsTest.Biology.PopulationGenetics.SplittingTreeScale

open MeasureTheory MathlibExt.Probability
open Domains.Biology.PopulationGenetics.SplittingTree
open scoped ENNReal

variable (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)

/-- `W(t) = exp (b ∫_0^t (1 - P(N_u = 0)) du)`. -/
example (hPV0 : PV {0} = 0) {W : ℝ → ℝ} (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {t : ℝ}
    (ht : 0 ≤ t) :
    W t = Real.exp (b * ∫ u in (0 : ℝ)..t,
      (1 - (measure PV hb hν).real {ω | popSize ω u = 0})) := by
  have h := exp_integral_one_sub_pgf_popSize PV hb hν hPV0 hW (s := 0) (by simp) ht
  simp_rw [pgf_zero _ (measure PV hb hν) (measurable_popSize_apply _)] at h
  simpa using h.symm

/-- The scale function takes the value `1` at `0`. -/
example (hPV0 : PV {0} = 0) {W : ℝ → ℝ} (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) :
    W 0 = 1 := by
  have h := exp_integral_one_sub_pgf_popSize PV hb one_pos hPV0 hW (s := 0) (by simp) le_rfl
  simpa using h.symm

end DomainsTest.Biology.PopulationGenetics.SplittingTreeScale
