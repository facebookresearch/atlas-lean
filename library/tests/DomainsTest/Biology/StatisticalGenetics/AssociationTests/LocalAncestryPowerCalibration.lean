/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.StatisticalGenetics.AssociationTests.LocalAncestryPowerCalibration
import Batteries.Tactic.Lint
import Mathlib.Tactic.NormNum

open ProbabilityTheory Set
open Domains.Biology.StatisticalGenetics.LocalAncestryInteraction

-- Compare squared correlations, not correlations, at the common target power.
example {l s g : ℝ} (hl : l ∈ Ioo (37.5 : ℝ) 38.5) (hs : s ∈ Ioo (81.5 : ℝ) 82.5)
    (hg : g ∈ Ioo (68 : ℝ) 69) : 0.45 < l / s ∧ l / s < 0.7 ^ 2 ∧ l / g < 0.8 ^ 2 := by
  have hsp : 0 < s := by linarith [hs.1]
  have hgp : 0 < g := by linarith [hg.1]
  refine ⟨(lt_div_iff₀ hsp).2 ?_, (div_lt_iff₀ hsp).2 ?_, (div_lt_iff₀ hgp).2 ?_⟩ <;>
    nlinarith [hl.1, hl.2, hs.1, hs.2, hg.1]

#lint only unusedArguments in
  Domains.Biology.StatisticalGenetics.AssociationTests.LocalAncestryPowerCalibration

#print axioms eightyPercent_scan_noncentralities
#print axioms eightyPercent_tagging_breakEven
