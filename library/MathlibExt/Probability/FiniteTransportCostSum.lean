/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteTransport
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite transport cost as a sum over pairs

The cost of a finite transport plan is a linear objective when the entries are indexed by
pairs of sites.
-/

open scoped BigOperators

namespace MathlibExt.Probability.FiniteTransport

/-- **Transport cost as a sum over ordered pairs.** For any two real matrices `d` and `π`
on the same finite index type, `transportCost d π` is the sum of `d i j * π i j` over
all ordered pairs `(i, j)`. No marginal or sign conditions are required. -/
public theorem transportCost_eq_sum_prod {ι : Type*} [Fintype ι] (d π : Matrix ι ι ℝ) :
    transportCost d π = ∑ ij : ι × ι, d ij.1 ij.2 * π ij.1 ij.2 := by
  rw [Fintype.sum_prod_type]
  simp only [transportCost, mul_comm]

end MathlibExt.Probability.FiniteTransport
