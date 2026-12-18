/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AffineDilatation.Fractions

/-!
# Tests for fractions in an affine dilatation ring
-/

open AffineDilatation

namespace MathlibExtTest.RingTheory.AffineDilatation.Fractions

variable {A : Type*} [CommRing A]

-- For `n = 1` the fraction is the generator `g / a`.
example (I : Ideal A) (a g : A) (hg : g ∈ I ^ 1) :
    divPowElem I a 1 g hg = divElem I a g (by simpa using hg) := by
  apply Subtype.ext
  rw [coe_divPowElem, coe_divElem]
  exact congrArg _ (Subtype.ext (pow_one a))

-- For `n = 0` the fraction is the image of the numerator.
example (I : Ideal A) (a x : A) (hx : x ∈ I ^ 0) :
    divPowElem I a 0 x hx = algebraMap A (Ring I a) x := by
  apply Subtype.ext
  rw [coe_divPowElem, coe_algebraMap,
    show (⟨a ^ 0, 0, rfl⟩ : Submonoid.powers a) = 1 from Subtype.ext (pow_zero a),
    IsLocalization.mk'_one]

-- A product of two generators is a fraction with denominator `a ^ 2`.
example (I : Ideal A) (a g h : A) (hg : g ∈ I) (hh : h ∈ I) :
    divElem I a g hg * divElem I a h hh =
      divPowElem I a 2 (g * h) (by rw [pow_two]; exact Ideal.mul_mem_mul hg hh) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_divElem, coe_divElem, coe_divPowElem, ← IsLocalization.mk'_mul]
  exact congrArg _ (Subtype.ext (pow_two a).symm)

-- With `I = A` every fraction `x / a ^ n` is allowed, so the chart is the whole localization.
example (a : A) : subalgebra (⊤ : Ideal A) a = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
  exact (divPowElem ⊤ a n x (by rw [Ideal.top_pow]; trivial)).2

-- The equality test without regularity: `2` is nilpotent in `ZMod 4`, so `1 / 2⁰` and
-- `0 / 2⁰` are the same element of the chart, as `2 ^ 2 * (1 - 0) = 0`.
example : divPowElem (Ideal.span {(2 : ZMod 4)}) 2 0 1 (by simp) =
    divPowElem (Ideal.span {(2 : ZMod 4)}) 2 0 0 (by simp) :=
  ((exists_eq_divPowElem_and_divPowElem_eq_iff _ 2
    (Ideal.subset_span (Set.mem_singleton _))).2 0 0 1 0 _ _).2 ⟨2, by decide⟩

-- Every element of the chart is a fraction: here the product of two generators.
example (I : Ideal A) (a g : A) (ha : a ∈ I) (hg : g ∈ I) :
    ∃ (n : ℕ) (x : A) (hx : x ∈ I ^ n), divElem I a g hg * divElem I a a ha =
      divPowElem I a n x hx :=
  (exists_eq_divPowElem_and_divPowElem_eq_iff I a ha).1 _

end MathlibExtTest.RingTheory.AffineDilatation.Fractions
