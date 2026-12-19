/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoSliceExchangeableSplit
import Mathlib.Tactic

/-! # Two low-count slice tests determine independence of an exchangeable split

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64. Vadhan gives the uniform joint law required of two distinct evaluations of a pairwise independent hash family. The two-slice criterion for exchangeable counts is local. -/

namespace TwoSliceExchangeableSplitTest

-- A latent fair choice of biases 1/4 and 3/4. Pick the total masses recursively
-- so that every singleton entry is a quarter of the corresponding zero entry.
private def split (i j : ℕ) : ℚ := ((1/4)^i*(3/4)^j+(3/4)^i*(1/4)^j)/2
private def mass : ℕ → ℚ
  | 0 => 1
  | j+1 => mass j*split 0 j/(4*(j+1)*split 1 j)
private def cell (i j : ℕ) : ℚ := Nat.choose (i+j) i*mass (i+j)*split i j

-- The doubleton/zero ratio agrees even at the first two columns, then breaks.
example : cell 1 2/cell 0 2=1/4 ∧ cell 2 0/cell 0 0=5/96 ∧
    cell 2 1/cell 0 1=5/96 ∧ cell 2 2/cell 0 2=7/160 := by
  norm_num [cell,mass,split,Nat.choose]

end TwoSliceExchangeableSplitTest
