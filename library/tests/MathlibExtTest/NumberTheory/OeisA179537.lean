/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA179537
import Mathlib.Tactic.NormNum.LegendreSymbol

open MathlibExt.NumberTheory.OeisA179537Wanted

-- The first nonconstant term comes from the last admissible index at n = 2.
example : [a 0, a 1, a 2, a 3] = [1, 1, -63, -575] := by decide

-- The smallest inert prime. In particular the modulus here is 9, not 3.
example : (∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD 9] := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact inertPrimeCongruence_holds 3 (by norm_num)

-- The next inert prime has an even half-index.
example : (∑ k ∈ Finset.range 5, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD 25] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact inertPrimeCongruence_holds 5 (by norm_num)
