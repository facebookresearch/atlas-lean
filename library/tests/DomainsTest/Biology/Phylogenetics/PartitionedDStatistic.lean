/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PartitionedDStatistic
import Mathlib.Tactic.NormNum

/-!
# Tests for the five-taxon partitioned D-statistics

The seven sites below include a repeated ABBA site, a partition with no ABBA sites,
shared-derived sites in balance, and an uninformative site. Exchanging the first two
labels reverses the two nonzero statistics and preserves the balanced coordinate.
-/

open WantedExt.Biology.PartitionedDStatisticWanted

private def sites (swap : Bool) : Fin 7 → Fin 5 → Bool :=
  let ab (u v : Bool) := ![swap, !swap, u, v, false]
  let ba (u v : Bool) := ![!swap, swap, u, v, false]
  ![ab true false, ab true false, ba true false, ba false true,
    ab true true, ba true true, ![false, false, false, false, false]]

example : sitePatternCount Finset.univ (sites false) ![false, true, true, false, false] = 2 := by
  decide

example : sitePatternCount ∅ (sites false) ![false, true, true, false, false] = 0 := rfl

private noncomputable def sampleD (swap : Bool) :=
  partitionedD Finset.univ (sites swap) (by cases swap <;> decide) (by cases swap <;> decide)
    (by cases swap <;> decide) (by cases swap <;> decide)

private noncomputable def ratio (a b : ℕ) : ℝ := ((a : ℝ) - b) / ((a : ℝ) + b)

example : (sampleD false).val 0 = 1 / 3 ∧ (sampleD false).val 1 = -1 ∧
    (sampleD false).val 2 = 0 := by
  have h : (sampleD false).val 0 = ratio 2 1 ∧ (sampleD false).val 1 = ratio 0 1 ∧
      (sampleD false).val 2 = ratio 1 1 := (sampleD false).property
  norm_num [ratio] at h
  exact h

example : (sampleD true).val 0 = -(1 / 3) ∧ (sampleD true).val 1 = 1 ∧
    (sampleD true).val 2 = 0 := by
  have h : (sampleD true).val 0 = ratio 1 2 ∧ (sampleD true).val 1 = ratio 1 0 ∧
      (sampleD true).val 2 = ratio 1 1 := (sampleD true).property
  norm_num [ratio] at h
  exact h
