/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.ConflictTable

open MetaMathlibExt.Complexity.NPComplete.CubicTile

example : part 208 = 104 ∧ part 209 = 104 ∧ part 210 = 105 ∧ part 212 = 105 ∧
    part 213 = 106 ∧ part 214 = 106 ∧ part 215 = 107 ∧ part 216 = 107 ∧
    part 217 = 108 := by decide

example : part 307 = 146 ∧ part 308 = 147 ∧ part 309 = 148 ∧ part 310 = 149 := by decide

example : (210, 212) ∈ Book.conflicts :=
  same_part_mem (by decide) (by decide) (by decide)

-- Simultaneous selection of both members of the north pair is forbidden.
example {s : Finset ℕ} (h : Book.Original (fun _ => True) s)
    (hx : 40 ∈ s) : 41 ∉ s := by
  intro hy
  have he : (40 : ℕ) = 41 := h.injOn_part (fun _ _ _ _ _ => trivial) hx hy (by decide)
  contradiction

example : wire 9 = 0 ∧ wire 20 = 1 ∧ wire 88 = 13 ∧ wire 101 = 16 := by decide

-- The east port is internal to its wire cycle.
example : wire 100 = wire 101 ∧ wire 101 = wire 104 := by decide

-- Only the west pin is enabled. The placeholder edges never exclude a tap.
example : live true false (false, false) (1, 308) ∧
    ¬live true false (false, false) (0, 308) ∧
    ¬live true false (false, false) (200, 309) ∧
    ¬live true false (false, false) (201, 309) := by decide

-- A negative flag complements the first input of the penultimate gate.
example : literal false false (false, false) 294 false ∧
    ¬literal false false (false, true) 294 false ∧
    literal false false (false, true) 310 true := by decide

-- A one-cell grid with a positive occurrence uses both boundary pins.
example : ∃ s, SitePacking (active (m := 1) (n := 1) [true, false]) s ∧
    1 * 1 * 230 ≤ ∑ x, (s x).card := by
  apply (sitePacking_iff (by decide) (localPacking 1 1 _)).mpr
  rw [gridSat_iff]
  refine ⟨fun _ => true, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact ⟨0, by decide, rfl⟩

example : ¬∃ s, SitePacking (active (m := 1) (n := 1) [false, false]) s ∧
    1 * 1 * 230 ≤ ∑ x, (s x).card := by
  rw [sitePacking_iff (by decide) (localPacking 1 1 _), gridSat_iff]
  rintro ⟨a, ha⟩
  obtain ⟨j, hj, he⟩ := ha 0 (by decide)
  have : j = 0 := by omega
  subst j
  cases h : a 0 <;> rw [h] at he <;> contradiction
