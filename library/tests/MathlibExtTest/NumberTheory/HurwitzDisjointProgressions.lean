/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzDisjointProgressions
import Mathlib.Tactic.NormNum

/-!
# Two adjacent blocks with the same odd-norm base

At the cutoff `32`, the second triple based at `1` is admitted exactly at its endpoint.
-/

private def r : Quaternion ℚ := ⟨1, 1, 0, 0⟩

example : Disjoint ({1, r, r ^ 2} : Set (Quaternion ℚ)) {r ^ 3, r ^ 4, r ^ 5} := by
  have hr : Quaternion.normSq r = 2 := by norm_num [Quaternion.normSq_def', r]
  have h := MetaMathlibExt.disjoint_progressions_hurwitz_card r
    (.inl ⟨1, 1, 0, 0, by norm_num [r]⟩) hr
  refine (h.1 32 (1, r, r ^ 2) ?_).2 (r ^ 3, r ^ 4, r ^ 5) ?_ ?_
  · refine ⟨0, 1, .inl ⟨1, 0, 0, 0, by norm_num⟩, 1, odd_one, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 1, .inl ⟨1, 0, 0, 0, by norm_num⟩, 1, odd_one, ?_, ?_, ?_⟩ <;> norm_num
  · intro he
    have he' := congrArg Quaternion.normSq (congrArg Prod.fst he)
    change Quaternion.normSq (1 : Quaternion ℚ) = Quaternion.normSq (r ^ 3) at he'
    norm_num [map_pow, hr] at he'
