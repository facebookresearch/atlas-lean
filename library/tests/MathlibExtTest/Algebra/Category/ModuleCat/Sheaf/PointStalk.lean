/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.PointStalk
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Sections of skyscraper sheaves and exactness of stalks

Sections of a skyscraper sheaf of modules are functions on the fibre, so they vanish on objects with
empty fibre. The stalk functor preserves short exact sequences, and epimorphisms onto the stalk of
the structure sheaf split.
-/

open CategoryTheory CategoryTheory.Limits Opposite GrothendieckTopology SheafOfModules

namespace MathlibExtTest.Algebra.Category.ModuleCat.Sheaf.PointStalk

universe u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (Φ : Point.{u} J)
  {R : Sheaf J RingCat.{u}}

private theorem skyscraper_sections (T : ModuleCat.{u} (pointRing Φ R)) (U : C) :
    ((skyscraperModuleFunctor Φ).obj T).val.obj (op U) = (Φ.fiber.obj U → T) :=
  rfl

private theorem subsingleton_skyscraper_sections (T : ModuleCat.{u} (pointRing Φ R)) (U : C)
    [IsEmpty (Φ.fiber.obj U)] :
    Subsingleton (((skyscraperModuleFunctor Φ).obj T).val.obj (op U)) :=
  inferInstanceAs (Subsingleton (Φ.fiber.obj U → T))

variable [LocallySmall.{u} C]

private theorem exists_section_of_epi {T : ModuleCat.{u} (pointRing Φ R)}
    (g : T ⟶ (stalkFunctor Φ).obj (unit R)) [Epi g] : ∃ s, s ≫ g = 𝟙 _ :=
  (projective_stalkFunctor_unit Φ).factors (𝟙 _) g

private theorem stalk_shortExact [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact) : (S.map (stalkFunctor Φ (R := R))).ShortExact :=
  hS.map_of_exact _

end MathlibExtTest.Algebra.Category.ModuleCat.Sheaf.PointStalk
