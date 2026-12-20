/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.DelimitedCopy

/-!
# Tests for the delimited binary copy language
-/

open Cslib.Language

-- The empty binary word gives a single separator, not the empty input.
example : [none] ∈ delimitedCopy := ⟨[], rfl⟩

-- Copies preserve order, rather than reversing the second half.
example : [some true, some false, none, some true, some false] ∈ delimitedCopy :=
  ⟨[true, false], rfl⟩

example : [some true, some false, none, some false, some true] ∉ delimitedCopy := by
  intro h
  have he := (mem_delimitedCopy_iff (u := [true, false]) (v := [false, true])).mp h
  exact (by decide : [true, false] ≠ [false, true]) he

-- This invariant checks all inputs, including malformed ones, not only separated binary pairs.
private theorem separator_count {w : List (Option Bool)} (hw : w ∈ delimitedCopy) :
    w.count none = 1 := by
  obtain ⟨u, rfl⟩ := hw
  have hz : (u.map some).count none = 0 := List.count_eq_zero.mpr (by simp)
  simp [List.count_append, hz]

example : [] ∉ delimitedCopy := by
  intro h
  simpa using separator_count h

example : [some false, some false] ∉ delimitedCopy := by
  intro h
  simpa using separator_count h

example : [none, none] ∉ delimitedCopy := by
  intro h
  simpa using separator_count h

example : ¬ Language.IsContextFree delimitedCopy := delimitedCopy_not_isContextFree
