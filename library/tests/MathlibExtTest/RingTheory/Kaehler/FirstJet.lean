/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Kaehler.FirstJet
import Mathlib.RingTheory.Kaehler.Polynomial

/-! # Tests for the left first jet module -/

open KaehlerDifferential FirstJet Polynomial

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]

example (b c : B) (z : FirstJet A B M) : (b * c) • z = b • c • z := mul_smul b c z

-- Scalars from the base ring act componentwise.
example (a : A) (z : FirstJet A B M) :
    coords (algebraMap A B a • z) = algebraMap A B a • coords z := by
  simp [Prod.smul_def]

-- The first coordinate of X • (0, 1) has coefficient 1 in the basis dX, not 0.
example :
    let z : FirstJet ℤ ℤ[X] ℤ[X] := coords.symm (0, 1)
    polynomialEquiv ℤ (TensorProduct.rid ℤ[X] _ (coords ((X : ℤ[X]) • z)).1) = 1 := by
  simp
