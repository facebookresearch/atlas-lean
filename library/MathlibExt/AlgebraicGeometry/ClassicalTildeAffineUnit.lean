/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
public import MathlibExt.AlgebraicGeometry.AffineCoefficientModules

/-!
# Affine pullback of tilde modules

For any map of commutative rings, evaluate the comparison of the two adjunction
units on each module element and identify global sections via `tilde.isoTop`.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.AffineCoefficientModules

universe u

@[expose] public noncomputable section

/-- Native scheme tilde pullback agrees with actual coefficient extension on 1 tensor x. -/
def classical_tilde_affine_pullback_source (A B : CommRingCat.{u}) (f : A ⟶ B) :
    TildeAffinePullbackSource f where
  iso := pullbackTildeIso f
  unit_eq M x := by
    let N := (ModuleCat.extendScalars f.hom).obj M
    have h := congrArg (fun t => (ModuleCat.Hom.hom t) x) (pullbackTildeIso_unit f M)
    exact (congrArg (tilde.isoTop N).inv.hom h).trans (Iso.hom_inv_id_apply (tilde.isoTop N) _)
