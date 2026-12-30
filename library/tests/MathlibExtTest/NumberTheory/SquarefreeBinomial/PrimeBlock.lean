/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.PrimeBlock

open MathlibExt.NumberTheory.SquarefreeBinomial

open Filter

example : ∀ᶠ R : ℕ in atTop, (primeBlock (R ^ 64)).Nonempty := by
  filter_upwards [primeBlock_card, eventually_ge_atTop 1] with R h hr
  exact Finset.card_pos.mp ((by positivity : 0 < R ^ 56).trans_le h)

example : 5 ∈ primeBlock 3 := by decide
