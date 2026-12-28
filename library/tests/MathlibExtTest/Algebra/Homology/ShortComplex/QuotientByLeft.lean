/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

import MathlibExt.Algebra.Homology.ShortComplex.QuotientByLeft
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Prod

/-!
# Exactness of the common-boundary quotient

The outgoing map on a quotient of an integer pair still reads the original
second coordinate. The monic map and the two consecutive exactness laws
compose on the same quotient complex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ShortComplex.QuotientByLeft

section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

example (T : ShortComplex C) [Mono T.f] (hT : T.Exact) {B W : C}
    (b : B ⟶ T.X₁) (a : T.X₃ ⟶ W) (ha : T.g ≫ a = 0)
    (h : (ShortComplex.mk T.g a ha).Exact) :
    Mono (ShortComplex.quotientByLeft T b).f ∧
      (ShortComplex.quotientByLeft T b).Exact ∧
      ∃ z : (ShortComplex.quotientByLeft T b).g ≫ a = 0,
        (ShortComplex.mk (ShortComplex.quotientByLeft T b).g a z).Exact :=
  ⟨by
      rw [ShortComplex.quotientByLeft_f]
      exact (cokernelCompShortComplex_shortExact b T.f).mono_f,
    ShortComplex.exact_quotientByLeft T b hT,
    ShortComplex.exact_after_quotientByLeft T b a ha h⟩

end

private abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev ZPair : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)

private def integerRow : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)) (ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ))
    (ModuleCat.hom_ext (LinearMap.snd_comp_inl ℤ ℤ ℤ))

private def twice : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

example :
    (cokernel.π (twice ≫ integerRow.f) ≫ (ShortComplex.quotientByLeft integerRow twice).g).hom
      ((5, 7) : ℤ × ℤ) = (7 : ℤ) :=
  congrArg (fun f : ZPair ⟶ Z => f.hom ((5, 7) : ℤ × ℤ))
    (ShortComplex.π_quotientByLeft_g integerRow twice)

end MathlibExtTest.ShortComplex.QuotientByLeft
