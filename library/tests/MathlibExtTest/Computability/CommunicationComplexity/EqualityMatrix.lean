/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.EqualityMatrix

/-!
# Tests for the communication matrix of equality

* Over `ℝ` and `ℚ`, the entries are `1` on the diagonal and `0` off it.
* For `n = 0` the matrix is the `1 × 1` identity, of rank `1`.
* With the log-rank bound, the rank `2 ^ n` gives `n ≤ D(EQ_n)`.
-/

@[expose] public section

namespace MathlibExtTest.Computability.CommunicationComplexity.EqualityMatrix

open MathlibExt.Computability.CommunicationComplexity
open MathlibExt.Computability.CommunicationComplexity.Protocol

/-- Over `ℝ`, the off-diagonal entries vanish. -/
example (n : ℕ) (x y : Fin n → Bool) (h : x ≠ y) :
    commMatrix ℝ (eqFn n) x y = 0 := by
  rw [(commMatrix_eqFn n ℝ).1, Matrix.one_apply_ne h]

/-- Over `ℚ`, the diagonal entries are `1`. -/
example (n : ℕ) (x : Fin n → Bool) : commMatrix ℚ (eqFn n) x x = 1 := by
  rw [(commMatrix_eqFn n ℚ).1, Matrix.one_apply_eq]

/-- For empty strings the rank is `1`. -/
example : (commMatrix ℚ (eqFn 0)).rank = 1 := (commMatrix_eqFn 0 ℚ).2

/-- The rank bound applied to equality gives `n ≤ D(EQ_n)`. -/
example (n : ℕ) : n ≤ commComplexity (eqFn n) := by
  have h := log_rank_le_commComplexity ℚ (eqFn n)
  rwa [(commMatrix_eqFn n ℚ).2, Nat.clog_pow _ _ (by norm_num)] at h

end MathlibExtTest.Computability.CommunicationComplexity.EqualityMatrix
