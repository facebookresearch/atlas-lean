/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PaletteCutDeviationLedger
import Mathlib.Tactic

/-! # Local recoloring bounds for palette cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan independently colors vertices with two colors and averages crossing edges. This deterministic local criterion permits more colors, heterogeneous proposals and palette constraints. -/

open MathlibExt.Combinatorics.PaletteCutDeviationLedger Finset
namespace PaletteCutDeviationLedgerTest
-- Both endpoints of a weight-three edge start with the same color. Recoloring either
-- endpoint alone makes it cross; the two potential gains refer to different deviations.
example : gain (fun _ : Unit ↦ false) (fun _ ↦ true) (fun _ ↦ 3) (fun _ ↦ false) true true=3 := by
  norm_num [gain,WeightedMultiwayCut.cost,WeightedMultiwayCut.separation,Function.update]
end PaletteCutDeviationLedgerTest
