/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenMarkovUniquenessIffLabelInjective

/-!
# Tests for maximal triple uniqueness and label injectivity

Both implications specialize to the classical Markov number 5, whose label on `[0, 1]`
is `1/2`.
-/

namespace MathlibExtTest

open MetaMathlibExt

example (h : ∀ b, IsGenMarkovNumber 0 b → HasUniqueMaxGenMarkovTriple 0 b)
    (q : ℕ × ℕ) (hle : q.1 ≤ q.2) (hq : IsGenMarkovLabel 0 q 5) :
    q = (1, 2) := by
  have hhalf : IsGenMarkovLabel 0 (1, 2) 5 :=
    ⟨[false], Or.inr (Or.inl ⟨by rw [fareyTree_false], by rw [genMarkovTree_zero_false]⟩)⟩
  exact (genMarkovUniqueness_iff_label_injective 0).mp h q (1, 2) 5 hle (by decide) hq hhalf

example (h : ∀ (q q' : ℕ × ℕ) m, q.1 ≤ q.2 → q'.1 ≤ q'.2 →
    IsGenMarkovLabel 0 q m → IsGenMarkovLabel 0 q' m → q = q') :
    HasUniqueMaxGenMarkovTriple 0 5 :=
  (genMarkovUniqueness_iff_label_injective 0).mpr h 5
    ⟨1, 2, by decide, by decide, by decide, by decide⟩

end MathlibExtTest
