/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeGeneralLinearPointRealization

/-! Tests for the normalized general linear point dictionary. -/

open AlgebraicGeometry CategoryTheory Opposite
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

variable (B : Type) [CommRing B] (A : CommAlgCat.{0} B)

-- Every invertible matrix gives a point with precisely the prescribed coordinates.
example (n : ℕ) (M : GL (Fin n) A) :
    ∃ g : (testSchemes B).obj (op A) ⟶ scheme B n, ∀ i j : Fin n,
      (Spec.preimage g.left).hom (algebraMap (MvPolynomial (Fin n × Fin n) B)
        (CoordinateRing B n) (MvPolynomial.X (i, j))) = M i j := by
  let P := generalLinearPointRealization B n
  let e := P.points.app A
  refine ⟨e.inv.hom M, fun i j ↦ ?_⟩
  exact (P.coordinates A (e.inv.hom M) i j).symm.trans
    (congrArg (fun N : GL (Fin n) A ↦ N i j) (Iso.inv_hom_id_apply e M))

-- Rank zero imposes no condition on the test algebra.
example : Subsingleton ((testSchemes B).obj (op A) ⟶ scheme B 0) := by
  let e := (generalLinearPointRealization B 0).points.app A
  refine ⟨fun g h ↦ (ConcreteCategory.bijective_of_isIso e.hom).injective ?_⟩
  exact Matrix.GeneralLinearGroup.ext fun i ↦ Fin.elim0 i
