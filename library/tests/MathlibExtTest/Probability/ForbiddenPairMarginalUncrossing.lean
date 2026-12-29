/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ForbiddenPairMarginalUncrossing
import Mathlib.Tactic

/-! # Uncrossing forbidden cells in a capped joint law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science, Vol. 7, Nos. 1–3 (2011), 1–336, published December 2012 version, §6.1.2, Definition 6.9, p. 173. Vadhan describes a weak source by an atom bound. Here the compatibility of that bound with two changed structural zeros and fixed marginals is proved. -/

namespace ForbiddenPairMarginalUncrossingTest
open MathlibExt.Probability.ForbiddenPairMarginalUncrossing

example (W : (Bool ⊕ Unit) → (Bool ⊕ Unit) → ℝ) (ok : ∀ i j, W i j ∈ Set.Icc 0 1)
    (z : ∀ b, W (.inl b) (.inl b) = 0)
    (r : (∑ j, W (.inl true) j) ≤ ∑ j, W (.inl false) j)
    (c : (∑ i, W i (.inl true)) ≤ ∑ i, W i (.inl false)) :
    ∃ U : (Bool ⊕ Unit) → (Bool ⊕ Unit) → ℝ, (∀ i, (∑ j, U i j) = ∑ j, W i j) ∧
      U (.inl true) (.inl false) = 0 := by
  obtain ⟨U, _, hr, _, _, hz, _⟩ := uncross W 1 ok (z false) (z true) r c
  exact ⟨U, hr, hz⟩

end ForbiddenPairMarginalUncrossingTest
