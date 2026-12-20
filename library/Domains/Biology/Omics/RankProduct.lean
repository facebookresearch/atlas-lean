/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Rank product counts and their integral upper bound

For `n` ranks and `k` replicates, `rankProductCount n k ρ` is `G_k(ρ)`, the number of rank
vectors in `{1, …, n}^k` whose product is at most `ρ`. `rankProductUpperBound n k ρ` is
`Ḡ_k(ρ)`, the integral recursion of Heskes, Eisinga and Breitling: `Θ(ρ - 1)` at `k = 0`,
`0` for `ρ < 1`, and `Ḡ_{k-1}(ρ) + ∫_1^{min(ρ,n)} Ḡ_{k-1}(ρ/r) dr` for `ρ ≥ 1`.

## References

* T. Heskes, R. Eisinga and R. Breitling, "A fast algorithm for determining bounds and
  accurate approximate p-values of the rank product statistic for replicate experiments",
  BMC Bioinformatics 15 (2014) 367, Methods, Eq (1) and Theorem 1, Eq (2),
  https://doi.org/10.1186/s12859-014-0367-1.
-/

@[expose] public section

namespace Domains.Biology.Omics.RankProduct

open Finset MeasureTheory
open scoped BigOperators

noncomputable def rankProductCount (n k : ℕ) (ρ : ℝ) : ℕ :=
  ∑ r ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
    if ((∏ i, r i : ℕ) : ℝ) ≤ ρ then 1 else 0

noncomputable def rankProductUpperBound (n : ℕ) : ℕ → ℝ → ℝ
  | 0, ρ => if 1 ≤ ρ then 1 else 0
  | k + 1, ρ =>
      if 1 ≤ ρ then
        rankProductUpperBound n k ρ +
          ∫ r in (1 : ℝ)..min ρ (n : ℝ), rankProductUpperBound n k (ρ / r)
      else 0

end Domains.Biology.Omics.RankProduct
