/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.SecondMainTerm

/-!
# Tests for the main term of the prime-weighted sums of Maynard's sieve
-/

namespace MathlibExtTest.NumberTheory.MaynardSieve.SecondMainTerm

open MathlibExt.NumberTheory.MaynardSieve

/-- For `R = 1` the main term is `F(0)²` for every coordinate `m`. -/
example (F : (Fin 2 → ℝ) → ℝ) (m : Fin 2) : mainTermTwo 1 F 1 m = F 0 ^ 2 := by
  have h : CrossCoprime (1 : Fin 2 → ℕ) 1 := by decide
  have hbox : tupleBox 2 1 = {1} := by decide
  simp [mainTermTwo, lamCoeff, yCoeff, IsSieveTuple, hbox, h, Pi.zero_def, sq]

end MathlibExtTest.NumberTheory.MaynardSieve.SecondMainTerm
