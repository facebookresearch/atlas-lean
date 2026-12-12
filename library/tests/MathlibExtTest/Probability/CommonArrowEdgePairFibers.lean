/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonArrowEdgePairFibers
import Mathlib.Tactic

/-! # Paired edge observations under a shared time direction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, directed and undirected edges, p. 35. Vadhan contrasts directed transitions with symmetric edge multiplicities. The two-draw observation law and its ambiguity are derived here. -/

namespace CommonArrowEdgePairFibersTest
open MathlibExt.Probability.CommonArrowEdgePairFibers
example : twin (!·) (fun i : Bool ↦ if i then 3/4 else 1/4) (1/2) true false=3/16 := by
  norm_num [twin]
end CommonArrowEdgePairFibersTest
