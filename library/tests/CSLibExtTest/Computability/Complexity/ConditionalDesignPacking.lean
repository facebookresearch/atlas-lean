/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ConditionalDesignPacking
import Mathlib.Tactic

/-!
# Checking conditional design selection on seven points

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.2, pp. 73–74, asks for designs from conditional
expectations. The following small table and branch costs are computed here.
-/

open Finset Cslib.ConditionalDesignPacking

namespace CSLibExtTest.ConditionalDesignPacking

/-- **A branch with a larger numerator but a smaller conditional mean.** On seven points
with weight three, forbid overlaps of size two or more. For the third block, skipping zero
costs $14/20$ and including it costs $12/15$, so the selector skips. The exact initial tail
is 13 out of 35 for each old block; the exact criterion permits three blocks although the
printed ratio alone permits only two.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.2(1),(3), pp. 73–74, asks for existence and a
deterministic construction. The different child denominators and the output list are tested here. -/
public theorem unequal_denominators :
    let L : List (Finset (Fin 7)) := [{0, 1, 6}, {4, 5, 6}]
    let R : Finset (Fin 7) := univ.erase 0
    tail 3 4 3 0 2 = 13 ∧ cost L 2 ∅ R 3 = 14 ∧ cost L 2 {0} R 2 = 12 ∧
    packing 7 3 2 3 = {2, 3, 6} :: L ∧
    Cslib.NisanWigdersonDesign.IsDesign 7 3 1 (packing 7 3 2 3) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (design (d := 7) (ℓ := 3) (a := 2) (m := 3) (by decide +kernel)).2

-- The non-strict ratio admits all six distinct two-subsets on four points.
example : (packing 4 2 2 6).length = 6 ∧ (packing 4 2 2 6).Nodup := by
  have h := ratio_design (d := 4) (ℓ := 2) (a := 2) (m := 6) (by decide) (by decide) (by decide)
    (by decide); exact ⟨h.1, h.2.2⟩

end CSLibExtTest.ConditionalDesignPacking
