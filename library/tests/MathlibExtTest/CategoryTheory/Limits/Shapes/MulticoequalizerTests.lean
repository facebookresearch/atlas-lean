/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Limits.Shapes.Multicoequalizer

/-!
# Consumers of multicoequalizer effective families

The multispan shape's two index universes and the category's object/arrow universes are
independent. Only the indicated multicoequalizer and, for its coproduct projection, the
right-hand coproduct are supplied. No overlap pullbacks or monic diagram legs are available.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CategoryTheory.Limits.Shapes.MulticoequalizerTests

universe u v w₁ w₂

variable {C : Type u} [Category.{v} C] {J : MultispanShape.{w₁, w₂}}
  (I : MultispanIndex J C) [HasMulticoequalizer I]

example : EffectiveEpiFamily I.right (Multicoequalizer.π I) :=
  Multicoequalizer.effectiveEpiFamily_π I

example (W : C) (e : ∀ b, I.right b ⟶ W)
    (h : ∀ {Z : C} b c (f : Z ⟶ I.right b) (g : Z ⟶ I.right c),
      f ≫ Multicoequalizer.π I b = g ≫ Multicoequalizer.π I c → f ≫ e b = g ≫ e c) (b : J.R) :
    Multicoequalizer.π I b ≫ EffectiveEpiFamily.desc I.right (Multicoequalizer.π I) e h =
      e b := EffectiveEpiFamily.fac _ _ _ _ _

example (W : C) (f g : multicoequalizer I ⟶ W)
    (h : ∀ b, Multicoequalizer.π I b ≫ f = Multicoequalizer.π I b ≫ g) : f = g :=
  EffectiveEpiFamily.hom_ext _ _ f g h

example [HasCoproduct I.right] : Epi (Sigma.desc (Multicoequalizer.π I)) :=
  Multicoequalizer.epi_sigmaDesc_π I

end MathlibExtTest.CategoryTheory.Limits.Shapes.MulticoequalizerTests
