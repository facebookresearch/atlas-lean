/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDTarget

/-! # Tests for the coefficient map of the finite crystalline factorization -/

open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings
open MathlibExt.RingTheory.SemiperfectCrystallineResidues
open MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages
open MathlibExt.AlgebraicGeometry.SemiperfectCrystallineEvaluationMaps
open MathlibExt.AlgebraicGeometry.FullPDCrystallineTests
open WantedExt.AlgebraicGeometry.SemiperfectCrystallineEvaluation

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
  (hR : IsSemiperfect p R) (A : UniversalEnvelope p R) (E : ResidueIdentification A)
  (P : PDStages p R A E) (B : Obj p (hullPDBase p R A) (baseScheme p R A E))

-- Evaluation on a completed coefficient factors through the stated finite quotient.
example (n : ℕ) (hn : (p : B.ring) ^ (n + 1) = 0) (z : Acris p R A) :
    (universalCrystallinePDTargetFactorization p R hR A E P B n hn).arrow.algebra
      (finiteQuotient p R A n z) = targetCoefficient p R A E B n hn z := by
  exact RingHom.congr_fun
    (universalCrystallinePDTargetFactorization p R hR A E P B n hn).coefficient _

-- Stage zero means reduction modulo p, and the map still acts by the hull algebra structure.
example (hp : (p : B.ring) = 0) (x : A.algebra.ring) :
    (universalCrystallinePDTargetFactorization p R hR A E P B 0 (by simpa using hp)).arrow.algebra
      (finiteHullMap p R A 0 x) = algebraMap A.algebra.ring B.ring x :=
  (universalCrystallinePDTargetFactorization p R hR A E P B 0
    (by simpa using hp)).arrow.algebra.commutes x
