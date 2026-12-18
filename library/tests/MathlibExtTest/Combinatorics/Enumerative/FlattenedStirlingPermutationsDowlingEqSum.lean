/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingPermutationsDowlingEqSum
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Enumerative
namespace FlattenedStirlingPermutationsDowlingEqSum

open MetaMathlibExt

-- The right-hand side at `n = 0, …, 5`: the Dowling numbers `1, 2, 6, 24, 116, 648` of the
-- group of order `2`.
example : (List.range 6).map (fun n => ∑ i ∈ Finset.range (n + 1), n.choose i *
    ∑ k ∈ Finset.range (n - i + 1), 2 ^ (n - i - k) * Nat.stirlingSecond (n - i) k) =
      [1, 2, 6, 24, 116, 648] := by
  decide

-- The general form also covers `n = 0`, which the statement for `n ≥ 1` excludes.
example : qrDowlingNumber (QRWhitney.whitneySecond 2 1 1) 0 = 1 := by
  rw [qrDowlingNumber_whitneySecond_two_one_one_eq_sum]
  norm_num [Nat.stirlingSecond_zero]

-- At `n = 4` the formula gives `116`, the value that the Whitney recurrence gives directly.
example : qrDowlingNumber (QRWhitney.whitneySecond 2 1 1) 4 = 116 := by
  rw [dowling_eq_sum 4 (by omega)]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose]

example : qrDowlingNumber (QRWhitney.whitneySecond 2 1 1) 4 = 116 := by
  norm_num [qrDowlingNumber_eq_sum, Finset.sum_range_succ, QRWhitney.whitneySecond,
    QRWhitney.qBrack]

end FlattenedStirlingPermutationsDowlingEqSum
end MathlibExtTest.Combinatorics.Enumerative
