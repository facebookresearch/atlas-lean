/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.EquivariantCharacterModule
import Batteries.Tactic.Lint

open AlgebraicGeometry CategoryTheory CategoryTheory.MonObj Opposite
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.AlgebraicEquivariantChowModels
open MathlibExt.AlgebraicGeometry.EquivariantCharacterLineModels
open AlgebraicGeometry.StackAffineModules
open WantedExt.AlgebraicGeometry.EquivariantCharacterSources (actual_character_module)

noncomputable example {X : Over base} [ModObj Gm X] (Q : EquivariantSource X) :
    (chi : Character Gm) → CharacterModule Q chi := actual_character_module Q

private theorem restrict_twice {X : Over base} [ModObj Gm X] {Q : EquivariantSource X}
    {chi : Character Gm} (M : CharacterModule Q chi) {a b c : (AffinePoint Q.quotient.stack)ᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (s : M.module.presheaf.obj a) :
    (M.identification c (M.module.presheaf.restrictₛₗ (f ≫ g) s)).val =
      (torsorMap Q g.unop).left.appTop
        ((torsorMap Q f.unop).left.appTop (M.identification a s).val) :=
  (congrArg (fun t : M.module.presheaf.obj c => (M.identification c t).val)
    (M.module.presheaf.map_comp_apply f g s)).trans
    ((M.arrows g (M.module.presheaf.restrictₛₗ f s)).trans
      (congrArg (fun t => (torsorMap Q g.unop).left.appTop t) (M.arrows f s)))

-- Restricting twice applies the two specified maps to the original function, in order.
example {X : Over base} [ModObj Gm X] (Q : EquivariantSource X) (chi : Character Gm)
    {a b c : (AffinePoint Q.quotient.stack)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (s : (actual_character_module Q chi).module.presheaf.obj a) :
    let M := actual_character_module Q chi
    (M.identification c (M.module.presheaf.restrictₛₗ (f ≫ g) s)).val =
      (torsorMap Q g.unop).left.appTop
        ((torsorMap Q f.unop).left.appTop (M.identification a s).val) :=
  restrict_twice (actual_character_module Q chi) f g s

#print axioms WantedExt.AlgebraicGeometry.EquivariantCharacterSources.actual_character_module
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.EquivariantCharacterModule
#lint only unusedArguments
