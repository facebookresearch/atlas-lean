/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnnularRationalRestrictions

/-! # Tests for restrictions on the equal-characteristic annulus -/

open MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels
open WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Fintype k]
  (C : ResidueData p k) (S : Base p k C) (P Q : RationalPresentation p k C S)

-- Presentations of the same open need not be equal.
example (h : P.openSet = Q.openSet) :
    let D := rationalRestrictionDictionary p k C S
    (D.restrict h.le).comp (D.restrict h.ge) = RingHom.id (ChartRing p k C S P) := by
  let D := rationalRestrictionDictionary p k C S
  exact (restrict_comp p k C S h.ge h.le).symm.trans (restrict_id p k C S P)

-- The transition maps also preserve Laurent series, not only power series.
example (h : Q.openSet ≤ P.openSet) :
    ((rationalRestrictionDictionary p k C S).restrict h).comp (fieldCoefficients p k C S P) =
      fieldCoefficients p k C S Q := by
  let D := rationalRestrictionDictionary p k C S
  apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : PowerSeries k))
  apply RingHom.ext
  intro a
  change D.restrict h (fieldCoefficients p k C S P (integralEmbedding k a)) =
    fieldCoefficients p k C S Q (integralEmbedding k a)
  rw [fieldCoefficients_integral, fieldCoefficients_integral]
  exact DFunLike.congr_fun (D.coefficient h) _
