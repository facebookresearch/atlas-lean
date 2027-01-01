/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.SlidingWindowReach

/-!
# Tests for the reach of sliding-window attention

* With a window of $4096$ tokens and $32$ layers, the output at position $200000$ can depend on
  the positions $68928, \dots, 200000$ and on no other.
* With the same window and layers, the first token reaches position $131072$ and not position
  $131073$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.SlidingWindow

open Finset Cslib.MachineLearning.LanguageModels.SlidingWindow

/-- With a window of $4096$ tokens and $32$ layers, the output at position $200000$ can depend on
the positions $68928, \dots, 200000$ and on no other. -/
example : (reach 4096)^[32] {200000} = Icc 68928 200000 := by
  rw [reach_iterate]

/-- With the same window and layers, the first token reaches position $131072$ and not position
$131073$. -/
example : 0 ∈ (reach 4096)^[32] {131072} ∧ 0 ∉ (reach 4096)^[32] {131073} := by
  rw [zero_mem_reach_iterate_iff, zero_mem_reach_iterate_iff]
  omega

end CSLibExtTest.MachineLearning.LanguageModels.SlidingWindow
