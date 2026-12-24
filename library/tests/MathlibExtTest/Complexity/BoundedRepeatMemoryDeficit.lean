/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BoundedRepeatMemoryDeficit
import Mathlib.Tactic

-- Enumerate the possible ticket words and actually stop on the first change.
private def pick (label : ℕ → ℕ) (N old word : ℕ) : ℕ → ℕ
  | 0 => old
  | k+1 => let a := label (word%N); if a=old then pick label N old (word/N) k else a
private def count (label : ℕ → ℕ) (N m old target : ℕ) :=
  ((List.range (N^m)).filter fun w => pick label N old w m=target).length
private def three (t : ℕ) := if t<3 then 0 else if t<5 then 1 else 2

example : count three 6 2 0 0=9 ∧ count three 6 2 1 0=24 ∧
    count id 2 3 0 0=1 ∧ count id 2 3 1 0=7 := by decide
