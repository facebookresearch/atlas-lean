/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.SingerScalarNormalizer

namespace FiniteField.SingerNormalizerTests

open Module

variable {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L] [FiniteDimensional K L]

-- In degree two a normalizing map fixing 1 is either the identity or the relative Frobenius.
example (hd : finrank K L = 2) (g : L ≃ₗ[K] L) (h1 : g 1 = 1)
    (hg : g ∈ Subgroup.normalizer ((Units.mulLeftLinearEquiv K L).range : Set (L ≃ₗ[K] L))) :
    (∀ x, g x = x) ∨ ∀ x, g x = x ^ Nat.card K := by
  obtain ⟨⟨a, i⟩, h, _⟩ := (mem_singerNormalizer_iff K L g).mp hg
  have ha : a.val = 1 := by simpa [h1] using (h 1).symm
  have hi : i.val < 2 := i.isLt.trans_eq hd
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
  · left; intro x; simpa [ha, hi] using h x
  · right; intro x; simpa [ha, hi] using h x

-- This is the normalizer, not the Singer subgroup of order seven or all of GL₃(𝔽₂).
example (hq : Nat.card K = 2) (hd : finrank K L = 3) :
    Nat.card (Subgroup.normalizer ((Units.mulLeftLinearEquiv K L).range : Set (L ≃ₗ[K] L))) =
      21 := by
  rw [natCard_singerNormalizer, hd, hq]; decide

end FiniteField.SingerNormalizerTests
