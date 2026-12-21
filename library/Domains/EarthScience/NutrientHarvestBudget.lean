/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Domains.Economics.Macro.StockFlow

/-!
# Nutrient budget with harvest export

For a field tracked over `m` seasons, the real-valued stock starts nonnegative and changes each
season by nonnegative inputs minus nonnegative losses and harvest export, all in the same units.
The stock is nonnegative at every boundary `0 ≤ j ≤ m` exactly when the cumulative removals
through the first `j` seasons are covered by the initial stock plus the cumulative inputs.
The empty prefix has no flows. Harvest export is not recycled into the field: with no input,
positive export and nonnegative losses give a strict stock decrease. Soil chemistry is not modeled.

## References

- James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., paperback, 7th printing, Nob Hill Publishing (November 2026), §4.3, Eq. (4.36),
  p. 127, [species balance](https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/).
  The seasonal field model uses the same accumulation accounting; the prefix criterion is a
  consequence for the discrete model, not a theorem about the reactor.
- `MathlibExt.Economics.Macro.StockFlow.stock_eq_initial_add_flows` supplies the finite stock-flow
  identity, with losses and export combined as outflow and no other changes.
-/

public section

namespace EarthScience

/-- **Nutrient budget with harvest export.** Let `N` be the real-valued field nutrient stock,
with `0 ≤ N 0`. For each season `k < m`, let `input k`, `loss k` and `harvest k` be nonnegative
amounts in the same units, with `N (k + 1) = N k + input k - loss k - harvest k`. Then the stock
is nonnegative at every boundary `j ≤ m` if and only if `N 0` plus the inputs from seasons `k < j`
covers the sum of losses and harvest exports over those same seasons, for every `j ≤ m`.
Both sums are zero at `j = 0`, the only prefix when `m = 0`. Stock is not truncated at zero.
The sign assumptions describe the field model; the equivalence uses only the balance equation.

Based on the species balance in Rawlings and Ekerdt, *Chemical Reactor Analysis and Design
Fundamentals*, 2nd ed., 7th printing (2026), §4.3, Eq. (4.36), p. 127, with seasonal amounts
in place of instantaneous rates. -/
theorem nutrient_stock_nonneg_iff_prefix {N input loss harvest : ℕ → ℝ} {m : ℕ}
    (_h₀ : 0 ≤ N 0) (_hflows : ∀ k < m, 0 ≤ input k ∧ 0 ≤ loss k ∧ 0 ≤ harvest k)
    (hstep : ∀ k < m, N (k + 1) = N k + input k - loss k - harvest k) :
    (∀ j ≤ m, 0 ≤ N j) ↔
      ∀ j ≤ m, (∑ k ∈ Finset.range j, (loss k + harvest k)) ≤
        N 0 + ∑ k ∈ Finset.range j, input k := by
  have hprefix (j : ℕ) (hj : j ≤ m) :
      N j = N 0 + (∑ k ∈ Finset.range j, input k) -
        (∑ k ∈ Finset.range j, (loss k + harvest k)) := by
    have hflow (k : ℕ) (hk : k < j) :
        N (k + 1) = N k + input k - (loss k + harvest k) + 0 := by
      rw [hstep k (hk.trans_le hj), add_zero, sub_sub]
    simpa using MathlibExt.Economics.Macro.StockFlow.stock_eq_initial_add_flows
      (K := N) (inflow := input) (outflow := fun k ↦ loss k + harvest k)
      (otherChange := fun _ ↦ 0) j hflow
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [hprefix j hj, sub_nonneg]

end EarthScience
