/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagramConstruction

/-!
# Coefficients of the weighted negative-cyclic diagram
-/

open CategoryTheory
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedClosedFormSpaces

universe u v w

variable {k : Type u} [CommRing k] {J : Type v} [Category.{w} J]
  (F : J ⥤ GradedMixed k) (p n : ℤ) (j : J)

example : (weighted_negative_cyclic_diagram k J F p).termIso j n = Iso.refl _ := rfl

example : ((weighted_negative_cyclic_diagram k J F p).projection.app j).f n =
    firstProjection (F.obj j) p n := by
  exact Category.id_comp _

example : ((weighted_negative_cyclic_diagram k J F p).complex.obj j).d n (n + 1) =
    differential (F.obj j) p n := CochainComplex.of_d _ _ n

example {i : J} (f : i ⟶ j) (x : Coefficients (F.obj i) p n) (m : ℕ) :
    (((weighted_negative_cyclic_diagram k J F p).complex.map f).f n).hom x m =
      ((F.map f).map (p + m)).f (n - 2 * m) (x m) := rfl
