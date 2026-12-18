/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OverpartitionSpt2

open MetaMathlibExt

example : overpartitionSpt2 0 = 0 := overpartitionSpt2_zero

private def parts : Nat.Partition 7 :=
  ⟨{2, 2, 3}, by intro a ha; simp at ha; omega, by decide⟩

-- Marking a larger size leaves both copies of the smallest part in the count.
example : overpartitionSpt2Contribution (n := 7) ⟨parts, {3}, by decide⟩ = 2 := by decide

example : overpartitionSpt2Contribution (n := 7) ⟨parts, {2}, by decide⟩ = 0 := by decide

example : overpartitionSpt2 760 % 4 = 0 := by
  have h := overpartitionSpt2_prime_congruence 5 0 1 (by decide) (by decide) (by decide) (by decide)
  simpa only [show 32 * 5 ^ (2 * 0 + 1) * 1 + 24 * 5 ^ (2 * 0 + 2) = 760 by decide] using h

example : overpartitionSpt2 1624 % 4 = 0 := by
  have h := overpartitionSpt2_prime_congruence 7 0 2 (by decide) (by decide) (by decide) (by decide)
  simpa only [show 32 * 7 ^ (2 * 0 + 1) * 2 + 24 * 7 ^ (2 * 0 + 2) = 1624 by decide] using h
