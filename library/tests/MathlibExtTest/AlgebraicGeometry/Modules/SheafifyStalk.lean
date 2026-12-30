/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.SheafifyStalk

/-!
# The image of the zero morphism on germs

After sheafifying the zero map between two module presheaves,
check vanishing on the germ of an arbitrary section.
-/

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules

example {X : Scheme} (x : X) (P Q : X.PresheafOfModules)
    (U : X.Opens) (h : x ∈ U) (a : P.obj (op U)) :
    (stalk x).map ((sheafify X).map (0 : P ⟶ Q))
      (sheafifyStalkEquiv x P (P.germₛₗ x U h a)) = 0 := by
  rw [sheafifyStalkEquiv_map]
  change sheafifyStalkEquiv x Q (Q.germₛₗ x U h 0) = _
  rw [map_zero, map_zero]
