/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnalyticPeriodSourcesRationalInversion

/-!
# Rational coefficients and the localization unit

The inverse comparison recovers the localization unit on integral coefficients.
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry AnalyticTateAdicModels AnalyticProEtaleCoefficientSources
open AnalyticCoefficientPeriodScalars MathlibExt.CategoryTheory.SheafScalarQuotients
open WantedExt.AlgebraicGeometry.AnalyticPeriodSources

example (p : ℕ) [Fact p.Prime] (X : AnalyticAdicSpace p)
    (P : AnalyticProObjectSites.PointRealization p X)
    [HasSheafify (proTopology p X P) CommRingCat.{1}]
    (hNoeth : AnalyticProObjectSites.IsLocallyNoetherian p X) :
    integralRational p X P ≫ (rationalInversionSource p X P hNoeth).iso.inv =
      localizePUnit p (Zhat p X P) := by
  rw [← (rationalInversionSource p X P hNoeth).unit_source, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
