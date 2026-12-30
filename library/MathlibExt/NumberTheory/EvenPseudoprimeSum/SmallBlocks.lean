/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.SmallAudit

/-!
# Weights for subsets of the small-prime list

Keep every subset with more than three entries. For shorter subsets
with product `m`, retain the subset only when `m > 1` and every
selected order divides `2m - 1`. Clear denominators by the product of
all prime labels, so each skipped entry contributes its prime and each
selected entry contributes one.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

namespace Small

/-- The product of all first coordinates. -/
def denominator (l : List (ℕ × ℕ)) := (l.map Prod.fst).prod

/-- Total cleared weight with no restriction on the remaining choices. -/
def completions (l : List (ℕ × ℕ)) := (l.map fun q => q.1 + 1).prod

/-- Cleared weight of the retained completions. The product so far is
`m`, the least common multiple of the orders is `d`, and the test
applies when at most `k` more entries are selected. -/
def weight : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | l, m, d, 0 =>
    if 1 < m ∧ d ∣ 2 * m - 1 then completions l else completions l - denominator l
  | [], m, d, _ + 1 => if 1 < m ∧ d ∣ 2 * m - 1 then 1 else 0
  | (p, e) :: l, m, d, k + 1 =>
    p * weight l m d (k + 1) + weight l (m * p) (Nat.lcm d e) k

/-- The retention rule on the small-prime list gives a cleared
weight strictly below `54 / 100000` of the denominator. -/
theorem weight_table : 100000 * weight table 1 1 3 < 54 * denominator table := by
  decide +kernel

end Small

end MathlibExt.NumberTheory.EvenPseudoprimeSum
