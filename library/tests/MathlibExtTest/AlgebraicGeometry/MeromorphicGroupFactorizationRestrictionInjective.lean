/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicGroupFactorizationRestrictionInjective

/-! # Equality tests for restricted finite-pole coefficients -/

set_option autoImplicit false

open CategoryTheory MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundleModifications AnalyticMeromorphicCoordinates
open MeromorphicCoefficientCompletion WantedExt.AlgebraicGeometry.MeromorphicGroupFactorization

variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
  {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
  (A : CartierAtlas p E d U) (Q : PoleChart p E d U)
  (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))

-- A finite-pole coefficient restricting to an integral coefficient is its canonical image.
example (a : MeromorphicRing p E d U Q) (b : SectionRing p E Q.space)
    (hab : puncturedMap p E d U Q h a = sectionMap p E Q.puncture.map b) :
    a = algebraMap _ (MeromorphicRing p E d U Q) b := by
  apply meromorphic_restriction_injective p E d U A Q h
  rwa [puncturedMap_coefficients]

-- Clearing a common pole of any order on the puncture still detects equality.
example (a b : MeromorphicRing p E d U Q) (n : ℕ)
    (hab : puncturedMap p E d U Q h a * sectionMap p E Q.puncture.map Q.parameter ^ n =
      puncturedMap p E d U Q h b * sectionMap p E Q.puncture.map Q.parameter ^ n) : a = b :=
  meromorphic_restriction_injective p E d U A Q h ((h.pow n).mul_left_inj.mp hab)
