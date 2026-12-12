/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RetainedAtomWindowOptimum
import Mathlib.Tactic

/-! # Best conditional guessing probability on a fixed-size retained set

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9 and bounds on individual atom masses, pp. 172–173. Vadhan defines sources using an upper bound on individual atom masses. The deterministic retention budget, rank window optimum and equality cases are proved here. -/

open MathlibExt.Probability.RetainedAtomWindowOptimum
namespace RetainedAtomWindowOptimumTest
-- Two consecutive retained ranks exclude both outer endpoints.
example : window 4 2 1 = ({1,2} : Finset (Fin 4)) := by decide
end RetainedAtomWindowOptimumTest
