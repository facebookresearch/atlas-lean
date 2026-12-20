/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesBzChainSumDual

/-!
# Tests for weighted chain sums and Bradley–Zhao duality
-/

open MetaMathlibExt

example : bzChainSum [] 0 0 = 1 ∧ bzChainSum [] 0 1 = 0 := by decide

example : bzChainWord [(2, 1), (1, 2)] = [some 1, none, some 2] := by decide

-- At target two the only contributing chain is 2 > 1, with multiplicities 1 and 0.
example : bzChainSum (bzChainWord [(2, 1)]) 3 2 = 1 := by decide

example : bzChainSum (bzChainWord [(1, 2)]) 3 2 = 1 := by decide

-- Reversing and swapping changes both the number of positions and the leading weight.
example (N : ℕ) (hN : 1 ≤ N) :
    bzChainSum [some 2, none, some 3] (N + 1) N =
      bzChainSum [some 1, none, none, some 2, none] (N + 1) N :=
  bzChainSum_dual [2, 3] [2, 1] rfl (by decide) (by decide) (by decide) N hN
