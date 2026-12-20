/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SylvesterEgyptianSeries
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory Recurrences.SylvesterSequenceWanted Finset

example : (∑ i ∈ range 3, (1 : ℚ) / sylvesterNumber i) + 1 / 42 = 1 := by
  have h := sum_range_inv_sylvesterNumber 3
  norm_num only [show sylvesterNumber 3 = 43 by decide, Nat.cast_ofNat, reduceCtorEq] at h
  norm_num at h ⊢
  exact h

#print axioms prod_range_sylvesterNumber
#print axioms sum_range_inv_sylvesterNumber
#print axioms hasSum_inv_sylvesterNumber
