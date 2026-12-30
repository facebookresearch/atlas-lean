/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingPermutationsFlattenedStirlingCountSuccEqDowling
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Enumerative
namespace FlattenedStirlingPermutationsFlattenedStirlingCountSuccEqDowling

open MetaMathlibExt

example : flattenedStirlingCount 1 = 1 := by
  simpa using flattenedStirlingCount_succ_eq_sum 0

example : flattenedStirlingCount 5 = 116 := by
  rw [flattenedStirlingCount_succ_eq_sum 4]
  decide +kernel

example : flattenedStirlingCount 2 = 2 := by
  have h := flattenedStirlingCount_succ_eq_dowling 1 (by omega)
  norm_num [qrDowlingNumber_eq_sum, Finset.sum_range_succ,
    QRWhitney.whitneySecond, QRWhitney.qBrack] at h
  exact_mod_cast h

example : flattenedStirlingCount 3 = 6 := by
  have h := flattenedStirlingCount_succ_eq_dowling 2 (by omega)
  norm_num [qrDowlingNumber_eq_sum, Finset.sum_range_succ,
    QRWhitney.whitneySecond, QRWhitney.qBrack] at h
  exact_mod_cast h

example : flattenedStirlingCount 4 = 24 := by
  have h := flattenedStirlingCount_succ_eq_dowling 3 (by omega)
  norm_num [qrDowlingNumber_eq_sum, Finset.sum_range_succ,
    QRWhitney.whitneySecond, QRWhitney.qBrack] at h
  exact_mod_cast h

end FlattenedStirlingPermutationsFlattenedStirlingCountSuccEqDowling
end MathlibExtTest.Combinatorics.Enumerative
