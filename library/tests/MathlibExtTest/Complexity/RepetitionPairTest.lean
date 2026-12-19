/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RepetitionPairTest

open MathlibExt.Complexity.LocalTesting Finset
open scoped BigOperators

-- No input farther than ε from both constants can be accepted with probability greater than 1-ε.
example {I : Type*} [Fintype I] [Nonempty I] (w : I → Bool) {ε : ℝ}
    (h : ε < min (𝔼 i, if w i then (1 : ℝ) else 0) (𝔼 i, if w i then (0 : ℝ) else 1)) :
    ε < 𝔼 i, 𝔼 j, if w i ≠ w j then (1 : ℝ) else 0 := h.trans_le (repetition_pair_test w).2
