/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.MultiLocusLODScore

/-!
# Tests for the LOD score of a marker effect in a multi-locus model

* A marker whose two maximized natural-log likelihoods differ by $3 \ln 10$, so that the
  likelihood ratio is $1000$, has LOD score exactly $3$.
* The nominal $p$-value at the exact LOD-$3$ cut $6 \ln 10$ of the likelihood-ratio statistic,
  the probability $\Pr(\chi^2_1 > 6 \ln 10)$, lies between $1.99 \cdot 10^{-4}$ and
  $2.03 \cdot 10^{-4}$.
-/

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.MultiLocusLODScore

open ProbabilityTheory MeasureTheory
open Domains.Biology.StatisticalGenetics.AssociationTests.MultiLocusLODScore

/-- A marker whose maximized natural-log likelihoods differ by $3 \ln 10$ has LOD score $3$. -/
theorem lod_eq_three (L₀ : ℝ) :
    Real.logb 10 (Real.exp (L₀ + 3 * Real.log 10) / Real.exp L₀) = 3 := by
  rw [(lodScore_identities (L₀ + 3 * Real.log 10) L₀).1]
  have hl : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- The probability $\Pr(\chi^2_1 > 6 \ln 10)$ at the exact LOD-$3$ cut lies between
$1.99 \cdot 10^{-4}$ and $2.03 \cdot 10^{-4}$. -/
theorem pValue_lodThree :
    1.99e-4 ≤ (chiSquareSurvival 1 (6 * Real.log 10)).toReal ∧
      (chiSquareSurvival 1 (6 * Real.log 10)).toReal ≤ 2.03e-4 := by
  obtain ⟨h1, h2, h⟩ := chiSquareOne_tail_lodThree
  exact h _ h1 h2

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.MultiLocusLODScore
