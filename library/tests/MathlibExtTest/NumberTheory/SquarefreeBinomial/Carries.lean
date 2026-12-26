/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.Carries

open MathlibExt.NumberTheory.SquarefreeBinomial

example {n k : ℕ} (hk : k ≤ n) (hs : Squarefree (n.choose k)) :
    cutSum 2 k + cutSum 2 (n - k) - cutSum 2 n ≤ 1 :=
  three_carries Nat.prime_two hk hs
