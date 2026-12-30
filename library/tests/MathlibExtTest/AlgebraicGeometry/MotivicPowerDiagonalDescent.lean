/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicPowerDiagonalDescent

/-! # Tests for descent of the finite-power diagonal -/

open CategoryTheory MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicFinitePermutationModels
open MotivicFinitePowerCycles MotivicPowerQuotientModels MotivicPowerDescentModels
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

variable {k H : Type} [Field k] [Group H] [Fintype H]
  [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
  (U : FreeQuotient (k := k) (H := H)) (X : SmoothScheme k)

-- Normalization alone forces the map to be over the given quotient base.
example {n : ℕ} (r : H →* Equiv.Perm (Fin n)) (Q : PowerQuotient P U r X)
    (f : P.obj X U.base ⟶ Q.quotient.base)
    (hf : upperDiagonal P U (n := n) ≫ Q.map P U r = upperBaseQuotient P U ≫ f) :
    f ≫ Q.baseMap = (P.geometry X U.base).snd := by
  let d := powerDiagonalDescent k H P U n r X Q
  rw [d.unique f hf, d.baseEquation]

-- For the empty power the first component is the map to the chosen unit.
example (r : H →* Equiv.Perm (Fin 0)) (Q : PowerQuotient P U r X) :
    ∃! f : P.obj X U.base ⟶ Q.quotient.base,
      productMap P (unitMap P X) (𝟙 U.total) ≫ Q.map P U r =
        productMap P (𝟙 X) U.projection ≫ f := by
  let d := powerDiagonalDescent k H P U 0 r X Q
  exact ⟨d.map, d.normalization, d.unique⟩

#print axioms WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted.powerDiagonalDescent
