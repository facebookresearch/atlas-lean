/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.BarResolution

/-!
# The augmentation on a bar resolution

For the bar resolution on a scheme over a field, both ways to augment a twice
resolved sheaf complex remain quasi-isomorphisms under any pullback.
-/

open CategoryTheory BarTotal AlgebraicGeometry Scheme.Modules

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
  (i : X ⟶ Y) (P : CochainComplex Y.Modules ℤ)

example :
    QuasiIso (((pullback i).mapHomologicalComplex _).map
      (barMap (augmentation P (G := freeLayer p) (structureAdjunction p).counit)
        (structureAdjunction p).counit)) := by
  have := quasiIso_bar p P
  exact quasiIso_pullback_bar p i _

example :
    QuasiIso (((pullback i).mapHomologicalComplex _).map
      (augmentation (barComplex p P) (G := freeLayer p) (structureAdjunction p).counit)) :=
  quasiIso_pullback_second p i P

example (y : Y) (n : ℤ) : Projective ((stalk y).obj ((barComplex p P).X n)) :=
  projective_freeLayer_stalk p y (total (freeLayer p) P n)
