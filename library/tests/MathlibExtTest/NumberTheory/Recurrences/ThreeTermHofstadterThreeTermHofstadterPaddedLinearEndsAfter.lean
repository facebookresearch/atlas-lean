/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterThreeTermHofstadterPaddedLinearEndsAfter

open MetaMathlibExt

-- Each residue of `N` modulo 7 at its threshold `t`: the sequence has exactly `2N + e` terms.
example : ThreeTermHofstadterEndsAfter true ((List.range 196).map fun i : ℕ => (i : ℤ) + 1)
    419 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 196) (by decide)

example : ThreeTermHofstadterEndsAfter true ((List.range 2087).map fun i : ℕ => (i : ℤ) + 1)
    4428 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 2087) (by decide)

example : ThreeTermHofstadterEndsAfter true ((List.range 3201).map fun i : ℕ => (i : ℤ) + 1)
    6926 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 3201) (by decide)

example : ThreeTermHofstadterEndsAfter true ((List.range 4315).map fun i : ℕ => (i : ℤ) + 1)
    9190 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 4315) (by decide)

example : ThreeTermHofstadterEndsAfter true ((List.range 200).map fun i : ℕ => (i : ℤ) + 1)
    420 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 200) (by decide)

example : ThreeTermHofstadterEndsAfter true ((List.range 32478).map fun i : ℕ => (i : ℤ) + 1)
    69503 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 32478) (by decide)

example : ThreeTermHofstadterEndsAfter true ((List.range 118).map fun i : ℕ => (i : ℤ) + 1)
    245 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 118) (by decide)

-- A value of `N` well above its threshold, in the residue class `0`.
example : ThreeTermHofstadterEndsAfter true ((List.range 1001).map fun i : ℕ => (i : ℤ) + 1)
    2029 :=
  threeTermHofstadter_padded_linear_endsAfter (N := 1001) (by decide)

-- A whole residue class at once: for `N = 7m + 5` with `m ≥ 4639` the length is `14m + 4557`.
example (m : ℕ) (hm : 4639 ≤ m) :
    ThreeTermHofstadterEndsAfter true
      ((List.range (7 * m + 5)).map fun i : ℕ => (i : ℤ) + 1) (14 * m + 4557) := by
  have h := threeTermHofstadter_padded_linear_endsAfter (N := 7 * m + 5)
    (by rw [show (7 * m + 5) % 7 = 5 by omega]; change 32478 ≤ 7 * m + 5; omega)
  rw [show (7 * m + 5) % 7 = 5 by omega] at h
  change ThreeTermHofstadterEndsAfter true _ (2 * (7 * m + 5) + 4547) at h
  rwa [show 2 * (7 * m + 5) + 4547 = 14 * m + 4557 by omega] at h

-- Every padded sequence from `1, …, N` with `N ≥ 32478` ends.
example (N : ℕ) (hN : 32478 ≤ N) :
    ∃ T, ThreeTermHofstadterEndsAfter true ((List.range N).map fun i : ℕ => (i : ℤ) + 1) T := by
  refine ⟨_, threeTermHofstadter_padded_linear_endsAfter ?_⟩
  have := Nat.mod_lt N (by decide : 7 > 0)
  interval_cases N % 7 <;> exact le_trans (by decide) hN
