/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Search.ConvolutionThreeSum
import Mathlib.Data.Fin.VecNotation

/-!
# Convolution-3SUM tests

The expected results are determined from the valid index pairs, independently of the predicate.
The tests use the public exhaustive-search characterization, without unfolding the predicate.
-/

namespace Cslib.Algorithms.Lean.ThreeSum

-- There are no valid pairs in an empty input.
example : ¬ ConvolutionThreeSum (Fin.elim0 : Fin 0 → Int) Fin.elim0 Fin.elim0 := by
  rw [convolutionThreeSum_iff_any]
  decide

-- The only pair is (0, 0), and it is allowed: -4 + 7 = 3.
example : ConvolutionThreeSum ![-4] ![7] ![3] := by
  rw [convolutionThreeSum_iff_any]
  decide

-- The pairs (0, 0), (0, 1), (1, 0) give sums 16, 3, 30; only (0, 1) hits its target, 3.
example : ConvolutionThreeSum ![-4, 10] ![20, 7] ![9, 3] := by
  rw [convolutionThreeSum_iff_any]
  decide

-- The valid pairs give sums 0, 20, 10, which miss 30, 31, 31 respectively.
-- The invalid pair (1, 1) would incorrectly match Z[0] if the index sum wrapped modulo 2.
example : ¬ ConvolutionThreeSum ![0, 10] ![0, 20] ![30, 31] := by
  rw [convolutionThreeSum_iff_any]
  decide

-- A client can certify an instance from a known match at the first entries.
example {n : Nat} (X Y Z : Fin (n + 1) → Int) (h : X 0 + Y 0 = Z 0) :
    ConvolutionThreeSum X Y Z := by
  apply (convolutionThreeSum_iff_any X Y Z).2
  refine List.any_eq_true.2 ⟨0, List.mem_finRange _, ?_⟩
  refine List.any_eq_true.2 ⟨0, List.mem_finRange _, ?_⟩
  have h0 : 0 < n + 1 := Nat.zero_lt_succ n
  simp [h0, h]

end Cslib.Algorithms.Lean.ThreeSum
