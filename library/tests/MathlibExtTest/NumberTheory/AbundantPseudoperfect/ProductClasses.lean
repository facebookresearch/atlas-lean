/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.ProductClasses
import Mathlib.Tactic

/-!
# Pair products and complements
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

example : (layer {2, 3, 5, 7} 2).card = 6 := by
  rw [card_layer (by decide)]
  decide

example {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (h : P.card = 3) :
    P.image ((∏ p ∈ P, p) / ·) ⊆ layer P 2 := by
  simpa [h] using quotients_subset_layer hp

end MathlibExt.NumberTheory.AbundantPseudoperfect
