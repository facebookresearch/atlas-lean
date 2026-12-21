/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittLatticeMatrixAction

/-!
# Standard orbits and bounds for the relative Witt matrix action
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.LinearAlgebra.LocalizedLattices (IsBoundedBy)
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry (latticeMatrixAction)

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [fieldK : Field k]
  {B : Type} [ringB : CommRing B] [domainB : IsDomain B] [algB : Algebra (WittVector p k) B]
  {pi : B} {n : ℕ} (D : ScalarExtension p k B pi n) (C : CoefficientData p k B pi)

-- Right multiplication by an integral matrix does not change the orbit, even after base change.
example {R S : PerfectAlgebra p k} (f : R ⟶ S) (g : GL (Fin n) (Rational p k B pi R))
    (h : GL (Fin n) (Integral p k B R)) :
    let A := latticeMatrixAction p k B pi n D C
    (D.map f (A.act R (g * Matrix.GeneralLinearGroup.map (algebraMap _ _) h)
      (A.standard R))).module = standardOrbit p k B pi S n
        (Matrix.GeneralLinearGroup.map (rationalMap p k B pi f) g) := by
  intro A
  rw [A.mul, A.positive_standard, A.naturality, A.standard_naturality, A.image,
    matrixImage, A.standard_image]
  rfl

-- The positive action reflects as well as preserves each bound.
example (R : PerfectAlgebra p k) (g : GL (Fin n) (Integral p k B R))
    (L : Lattice p k B pi R n) (N : ℕ) :
    let A := latticeMatrixAction p k B pi n D C
    IsBoundedBy _ _ _ (A.act R (Matrix.GeneralLinearGroup.map (algebraMap _ _) g) L) N ↔
      IsBoundedBy _ _ _ L N := by
  intro A
  refine ⟨fun h ↦ ?_, A.positive_bounded R g L N⟩
  have h' := A.positive_bounded R g⁻¹ _ N h
  rwa [← A.mul, map_inv, inv_mul_cancel, A.one] at h'

-- Rank zero has just one lattice, without a nonzero-ring assumption on the test.
example (D₀ : ScalarExtension p k B pi 0) (R : PerfectAlgebra p k)
    (g : GL (Fin 0) (Rational p k B pi R)) (L : Lattice p k B pi R 0) :
    let A := latticeMatrixAction p k B pi 0 D₀ C
    A.act R g L = A.standard R := by
  intro A
  apply MathlibExt.LinearAlgebra.LocalizedLattices.Lattice.ext
  ext v
  rw [show v = 0 from Subsingleton.elim _ _]
  exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)

#print axioms latticeMatrixAction
