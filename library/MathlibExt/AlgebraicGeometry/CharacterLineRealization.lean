/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EquivariantCharacterLineModels
public import MathlibExt.AlgebraicGeometry.RepresentedSectionBundle

/-!
# Represented character lines

Apply the section-space construction to the given character module without changing
its identifications with regular functions on the torsors.
-/

noncomputable section
namespace WantedExt.AlgebraicGeometry.EquivariantCharacterSources

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry
open AlgebraicWeightBundleModels AlgebraicEquivariantChowModels EquivariantCharacterLineModels
open LinearizedLineBundles

/-- Realize that same prescribed module as its actual represented section line. -/
public def actual_character_line {X : Over base} [ModObj Gm X]
    (Q : EquivariantSource X) (chi : Character Gm) (M : CharacterModule Q chi) :
    {L : CharacterLine Q chi // L.sections = M} :=
  let E := StackVectorBundles.Sections.representedBundle M.module M.rank
  ⟨⟨M, E.val, E.property.1, E.property.2⟩, rfl⟩

end WantedExt.AlgebraicGeometry.EquivariantCharacterSources
