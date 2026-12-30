/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.ResidueMoments

open MathlibExt.NumberTheory.SquarefreeBinomial

example (p k : ℕ) (hp : 0 < p) :
    residueDiff k p k = cutSum p k - cutSum p 0 := by
  simpa using residueDiff_eq (le_refl k) hp

example : residueDiff 1 2 0 = cutSum 2 0 - cutSum 2 7 := rfl
