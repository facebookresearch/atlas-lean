/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient

/-!
# Tests for the affine power quotient

The empty power retains its original total scheme. In the two-coordinate test, the hypothesis
`(r h).symm 0 = 1` makes coordinate zero after the action equal coordinate one before it.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
  MotivicFinitePermutationModels MotivicPowerQuotientModels
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

noncomputable section
variable {k H : Type} [Field k] [Group H] [Fintype H]
  [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
  (U : FreeQuotient (k := k) (H := H)) (X : SmoothScheme k) [IsAffine X.scheme.left]

example : (affinePowerQuotient k H P U 0 1 X).quotient.total =
    P.obj P.unit U.total := rfl

example (r : H →* Equiv.Perm (Fin 2)) :
    (affinePowerQuotient k H P U 2 r X).sourceIso = Iso.refl _ := rfl

example (r : H →* Equiv.Perm (Fin 2)) (h : H) (hswap : (r h).symm 0 = 1)
    (T : Over (Spec (.of k))) (z : T ⟶ (powerTotal P U (n := 2) X).scheme) :
    (affinePowerQuotient k H P U 2 r X).quotient.actPoint T (componentPoint T h) z ≫
      sourceCoordinate P U X 0 = z ≫ sourceCoordinate P U (n := 2) X 1 := by
  let Q := affinePowerQuotient k H P U 2 r X
  have eqn := Q.actionX T h z 0
  rw [hswap] at eqn
  let Z := (powerTotal P U (n := 2) X).scheme
  let act (v : T ⟶ Z) : T ⟶ Z := Q.quotient.actPoint T (componentPoint T h) v
  let coord (j : Fin 2) : Z ⟶ X.scheme := sourceCoordinate P U X j
  change act (z ≫ 𝟙 Z) ≫ 𝟙 Z ≫ coord 0 = z ≫ coord 1 at eqn
  rw [Category.comp_id, Category.id_comp] at eqn
  exact eqn
