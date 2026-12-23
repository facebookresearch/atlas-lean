/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA179524WeightedPrimeCongruenceHolds

/-!
# Both signs of the weighted prime congruence for A179524
-/

namespace MathlibExtTest.NumberTheory.OeisA179524WeightedPrimeCongruenceHolds

open MathlibExt.NumberTheory.OeisA179524Wanted

example : (∑ k ∈ Finset.range 5, (20 * (k : ℤ) + 17) * a k) ≡ 10 [ZMOD 25] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := weightedPrimeCongruence_holds 5 (by decide)
  rw [legendreSym.at_neg_one (by decide), ZMod.χ₄_nat_one_mod_four (by decide)] at h
  exact h.trans (by decide)

example : (∑ k ∈ Finset.range 7, (20 * (k : ℤ) + 17) * a k) ≡ 28 [ZMOD 49] := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := weightedPrimeCongruence_holds 7 (by decide)
  rw [legendreSym.at_neg_one (by decide), ZMod.χ₄_nat_three_mod_four (by decide)] at h
  exact h.trans (by decide)

end MathlibExtTest.NumberTheory.OeisA179524WeightedPrimeCongruenceHolds
