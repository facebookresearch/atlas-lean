/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BisectionSwapGainSum
import Mathlib.Tactic

/-! # Local exchange certificates for balanced cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan averages over unrestricted random vertex colors. Here the bisection size stays fixed, and the guarantee follows from deterministic local exchanges, not independent coloring. -/

open MathlibExt.Combinatorics.BisectionSwapGainSum Finset
namespace BisectionSwapGainSumTest
-- With a single edge already crossing a two-vertex bisection, the only legal exchange
-- complements the entire cut. It leaves its weight unchanged, so equality is possible.
example : gain (fun _ : Unit ↦ false) (fun _ ↦ true) (fun _ ↦ 7) id false true=0 := by
  norm_num [gain,MathlibExt.Combinatorics.WeightedCutStarElimination.edge]
end BisectionSwapGainSumTest
