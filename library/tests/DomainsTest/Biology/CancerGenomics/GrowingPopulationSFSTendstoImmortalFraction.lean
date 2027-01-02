/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GrowingPopulationSFSTendstoImmortalFraction

/-! Tests for the fraction of cells with an infinite line of descent (Eq. (2)): concrete
division and death rates, the pure-birth case, and the eventual bound on the conditional
probability of a deviation. -/

namespace DomainsTest.Biology.CancerGenomics.GrowingPopulationSFSTendstoImmortalFraction

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.GrowingPopulationSFS
open WantedExt.Biology.CancerGenomics.GrowingPopulationSFSWanted

/-- Division rate `2` and death rate `1`: given persistence, about half of the cells alive at a
late time have an infinite line of descent. -/
example : Tendsto (fun t ↦ (noiseLaw 0)[|Persists 1 2 1]
    {ω | (1 / 10 : ℝ) < |(immortalCount 1 2 1 t ω : ℝ) / popSize 1 2 1 t ω - 1 / 2|})
    atTop (𝓝 0) := by
  have h := tendsto_immortalFraction (b := 2) (d := 1) (ε := 1 / 10) (by norm_num)
    (by norm_num) (by norm_num)
  have hp : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  simpa only [hp] using h

/-- Division rate `3` and death rate `1`: the limiting fraction is `2 / 3`. -/
example : Tendsto (fun t ↦ (noiseLaw 0)[|Persists 1 3 1]
    {ω | (1 / 100 : ℝ) < |(immortalCount 1 3 1 t ω : ℝ) / popSize 1 3 1 t ω - 2 / 3|})
    atTop (𝓝 0) := by
  have h := tendsto_immortalFraction (b := 3) (d := 1) (ε := 1 / 100) (by norm_num)
    (by norm_num) (by norm_num)
  have hp : ((3 : ℝ) - 1) / 3 = 2 / 3 := by norm_num
  simpa only [hp] using h

/-- Pure birth (`d = 0`): almost every cell alive at a late time has an infinite line of
descent. -/
example : Tendsto (fun t ↦ (noiseLaw 0)[|Persists 1 1 0]
    {ω | (1 / 10 : ℝ) < |(immortalCount 1 1 0 t ω : ℝ) / popSize 1 1 0 t ω - 1|})
    atTop (𝓝 0) := by
  have h := tendsto_immortalFraction (b := 1) (d := 0) (ε := 1 / 10) le_rfl
    (by norm_num) (by norm_num)
  have hp : ((1 : ℝ) - 0) / 1 = 1 := by norm_num
  simpa only [hp] using h

/-- For every positive tolerance, the conditional probability of a deviation of the fraction
from `(b - d) / b` is eventually below it. -/
example {b d ε : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, (noiseLaw 0)[|Persists 1 b d]
      {ω | ε < |(immortalCount 1 b d t ω : ℝ) / popSize 1 b d t ω - (b - d) / b|} < δ :=
  (tendsto_immortalFraction hd hdb hε).eventually (Iio_mem_nhds hδ)

end DomainsTest.Biology.CancerGenomics.GrowingPopulationSFSTendstoImmortalFraction
