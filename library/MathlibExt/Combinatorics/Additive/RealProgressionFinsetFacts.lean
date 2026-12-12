/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions

/-!
# Membership and singleton computation for finite real progressions
-/

namespace MetaMathlibExt

/-- **Membership in an initial integer interval.** A real number belongs to `realIntervalSet n`
if and only if it is the cast of a natural number strictly less than `n`. -/
public theorem mem_realIntervalSet {n : ℕ} {y : ℝ} :
    y ∈ realIntervalSet n ↔ ∃ i : ℕ, i < n ∧ (i : ℝ) = y := by
  simp only [realIntervalSet, Finset.mem_image, Finset.mem_range]

/-- **Membership in a finite arithmetic progression.** A real number belongs to $J(x, m, d)$
exactly when it equals $x + id$ for some natural number $i \le m$. -/
public theorem mem_realAPSet_iff {x y d : ℝ} {m : ℕ} :
    y ∈ realAPSet x m d ↔ ∃ i : ℕ, i ≤ m ∧ x + i * d = y := by
  simp only [realAPSet, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- **A progression with last index zero is a singleton.** For any real start `x` and step `d`,
`realAPSet x 0 d` consists only of `x`. -/
public theorem realAPSet_zero (x d : ℝ) : realAPSet x 0 d = {x} := by
  simp [realAPSet, Finset.range_one]

end MetaMathlibExt
