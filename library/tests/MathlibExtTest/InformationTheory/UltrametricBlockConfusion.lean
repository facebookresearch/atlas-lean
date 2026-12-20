/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UltrametricBlockConfusion
import Mathlib.Tactic

/-! # Ambiguity in products of ultrametric blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses the ordinary symbol Hamming metric. The partition test for sums of ultrametrics and indivisible block costs is derived here. -/

open MathlibExt.InformationTheory.UltrametricBlockConfusion Finset
namespace UltrametricBlockConfusionTest
-- One binary block costs four if it changes. Each parent gets budget two: the total
-- equals their distance, but no received value fits both budgets.
private def d (_ : Unit) (a b : Bool) := if a=b then 0 else 4
example : ¬∃ z : Unit → Bool, cost d (fun _ ↦ true) z univ ≤ 2 ∧
    cost d (fun _ ↦ false) z univ ≤ 2 := by decide +kernel
end UltrametricBlockConfusionTest
