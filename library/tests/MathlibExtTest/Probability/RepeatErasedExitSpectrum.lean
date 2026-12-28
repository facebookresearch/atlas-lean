/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RepeatErasedExitSpectrum
import Mathlib.Tactic

/-! # Marked-class recovery from exits after erasing repeats

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Found. Trends Theor. Comput. Sci.* 7(1–3) (2011), 1–336 (December 2012 version), §4.2,
Theorem 4.17, p. 93. Vadhan studies avoidance of a marked set along walks. The inverse problem for
the repeat-erased walk and its unknown gain is defined here. -/

namespace RepeatErasedExitSpectrumTest
open MathlibExt.Probability.RepeatErasedExitSpectrum Finset

example : readout {-3,-1} (1/3) (1/2) (20/33) := by
  refine ⟨fun i ↦ if i= -3 then 2/11 else 14/33,?_,?_⟩
  · norm_num [Finset.sum_insert]
  · intro i hi; simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> norm_num

end RepeatErasedExitSpectrumTest
