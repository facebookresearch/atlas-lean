/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ParallelPulseDriftConfusion
import Mathlib.Tactic

/-! # Parallel timing drift in pulse positions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, codewords and decoding ambiguity, pp. 132–134. Vadhan treats ordinary substitution errors and disjoint decoding balls. The parallel timing channel and exact reachable sets are proved here. -/

open MathlibExt.InformationTheory.ParallelPulseDriftConfusion
namespace ParallelPulseDriftConfusionTest
-- Adjacent pulses may both advance one slot in the same tick.
example : reach 4 (![0,1] : Fin 2 → ℤ) 1 ![1,2] := by
  refine ⟨⟨?_,?_⟩,![0,1],⟨⟨?_,?_⟩,rfl⟩,?_⟩ <;> decide
end ParallelPulseDriftConfusionTest
