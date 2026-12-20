/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.UnrootedCherryDistributionPitchforkMeanEq
import Mathlib.Tactic.NormNum

/-! # Tests for the PDA pitchfork mean -/

namespace DomainsTest.Biology.Phylogenetics.UnrootedCherryDistributionPitchforkMeanEq

open WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

example : pitchforkMean 6 = (12 : ℝ) / 7 := by
  rw [pitchforkMean_eq 6 (by decide)]
  norm_num

example : pitchforkMean 7 = (5 : ℝ) / 3 := by
  rw [pitchforkMean_eq 7 (by decide)]
  norm_num

example : pitchforkMean 8 = (56 : ℝ) / 33 := by
  rw [pitchforkMean_eq 8 (by decide)]
  norm_num

end DomainsTest.Biology.Phylogenetics.UnrootedCherryDistributionPitchforkMeanEq
