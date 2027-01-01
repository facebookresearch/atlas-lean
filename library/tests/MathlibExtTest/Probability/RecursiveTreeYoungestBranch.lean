/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RecursiveTreeYoungestBranch
import Mathlib.Tactic.NormNum

/-! # Eight-label recursive trees: youngest parents and branching parents -/

open MathlibExt.Probability.RecursiveTreeYoungestBranch

namespace MathlibExtTest.Probability.RecursiveTreeYoungestBranch

-- Extend each actual table by every legal parent of the next arrival. Base 8192 is
-- larger than 7!, so summing the packed observations cannot carry between cells.
private def census : (n : ℕ) → (History 1 n → ℕ) → ℕ
  | 0, f => f ()
  | n + 1, f => census n fun h ↦ ((List.finRange (1 + n)).map (fun q ↦ f (h, q))).sum

private def sample (h : History 1 7) : ℕ :=
  let b := branches 3 h
  let j := edges 3 h
  let repeats := j - ((parents h).filter (3 ≤ ·)).eraseDups.length
  let young := edges 5 h == 0
  8192 ^ b + 8192 ^ (3 + repeats) + (if b = 0 then 8192 ^ (7 + j) else 0) +
    (if b = 0 ∧ young then 8192 ^ 13 else 0) + (if young then 8192 ^ 14 else 0)

private def pack (counts : List ℕ) := counts.foldr (fun v acc ↦ v + 8192 * acc) 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
example : census 7 sample = pack [3732, 1284, 24, 3732, 1146, 156, 6,
    486, 1620, 1350, 270, 6, 0, 2106, 3000] := by decide +kernel

-- Use the exact theorem independently of the census, for two different chain counts.
example : average (fun h : History 1 7 ↦
    if branches 3 h = 0 ∧ edges 3 h = 2 then (1 : ℝ) else 0) = 1350 / 5040 := by
  rw [marked_probability (n := 7) (m := 5) (j := 2) (by decide) (by decide)]
  norm_num [Nat.stirlingSecond, Nat.ascFactorial]

example : average (fun h : History 1 7 ↦
    if branches 3 h = 0 ∧ edges 3 h = 4 then (1 : ℝ) else 0) = 6 / 5040 := by
  rw [marked_probability (n := 7) (m := 5) (j := 4) (by decide) (by decide)]
  norm_num [Nat.stirlingSecond, Nat.ascFactorial]

-- With no arrivals, j = 1 is outside the support: the event is impossible. Dropping j ≤ m
-- from the formula would give 1 because natural subtraction truncates 0 - 1 to 0.
example : average (fun h : History 1 0 ↦
    if branches 1 h = 0 ∧ edges 1 h = 1 then (1 : ℝ) else 0) = 0 ∧
    (Nat.stirlingSecond 0 (0 - 1) * 1 ^ (0 - 1) : ℕ) = 1 := by
  constructor
  · have z : ∀ h : History 1 0, edges 1 h = 0 := fun _ => rfl
    simp [average, MathlibExt.Combinatorics.SignedMatchingMoment.mean, z]
  · decide

end MathlibExtTest.Probability.RecursiveTreeYoungestBranch
