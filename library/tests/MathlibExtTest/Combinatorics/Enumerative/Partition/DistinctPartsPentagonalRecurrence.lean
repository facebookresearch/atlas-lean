/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.DistinctPartsPentagonalRecurrence

/-! # Boundary and signed-index checks for the distinct partition recurrence -/

open MetaMathlibExt
open scoped BigOperators

private abbrev pd (n : ℕ) : ℤ := (Nat.Partition.distincts n).card

example : pd 0 = 1 := by
  have h := distincts_pentagonal_recurrence 0
  simpa [pd, Finset.filter_singleton] using h

example : pd 4 - pd 2 - pd 0 = 0 := by
  have h := distincts_pentagonal_recurrence 4
  have hs : (Finset.Icc (-4 : ℤ) 4).filter (fun k => k * (3 * k + 1) ≤ 4) =
      {(-1 : ℤ), 0, 1} := by decide
  have ht : 4 ∉ (Finset.range (4 + 1)).image (fun m => m * (m + 1) / 2) := by decide
  norm_num only [Nat.cast_ofNat] at h
  rw [hs, ite_eq_right ht] at h
  norm_num [Finset.sum_insert] at h
  change -pd 2 + (pd 4 + -pd 0) = 0 at h
  omega

example : pd 6 - pd 4 - pd 2 = 1 := by
  have h := distincts_pentagonal_recurrence 6
  have hs : (Finset.Icc (-6 : ℤ) 6).filter (fun k => k * (3 * k + 1) ≤ 6) =
      {(-1 : ℤ), 0, 1} := by decide
  have ht : 6 ∈ (Finset.range (6 + 1)).image (fun m => m * (m + 1) / 2) := by decide
  norm_num only [Nat.cast_ofNat] at h
  rw [hs, ite_eq_left ht] at h
  norm_num [Finset.sum_insert] at h
  change -pd 4 + (pd 6 + -pd 2) = 1 at h
  omega
