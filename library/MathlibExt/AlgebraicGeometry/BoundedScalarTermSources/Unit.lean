/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorModels
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange

/-!
# The scalar-extension unit in a chosen target

For a ring map `g : R ⟶ S` and a chosen identification `S ⊗[R] M ≅ N`, the transported module
unit sends `m` to the image of `1 ⊗ m` in `N`. Its induced map on exterior algebras agrees
with exterior-algebra base change followed by the map of that identification.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

open CategoryTheory DeterminantScalarTensorModels
open scoped TensorProduct

variable {R S : CommRingCat.{0}} (g : R ⟶ S) {M : ModuleCat.{0} R} {N : ModuleCat.{0} S}

/-- The scalar-extension unit followed by a fixed identification of its target. -/
def transportedUnit (e : (ModuleCat.extendScalars g.hom).obj M ≅ N) : M →ₛₗ[g.hom] N :=
  (ModuleCat.semilinearMapAddEquiv g.hom M N).symm
    (((ModuleCat.extendRestrictScalarsAdj g.hom).homEquiv M N) e.hom)

/-- Precomposition with the transported unit is the native scalar-extension adjunction. -/
theorem transportedUnit_isScalarExtension (e : (ModuleCat.extendScalars g.hom).obj M ≅ N) :
    IsScalarExtension g.hom (transportedUnit g e) := by
  intro P
  let E := (ModuleCat.homEquiv (M := N) (N := P)).symm.trans <|
    (e.symm.homCongr (Iso.refl P)).trans <|
    ((ModuleCat.extendRestrictScalarsAdj g.hom).homEquiv M P).trans
      (ModuleCat.semilinearMapAddEquiv g.hom M P).symm.toEquiv
  exact E.bijective

/-- Exterior-algebra base change on a unit tensor agrees with the semilinear exterior map. -/
theorem exteriorBaseChange_unit (e : (ModuleCat.extendScalars g.hom).obj M ≅ N)
    (x : ExteriorAlgebra R M) :
    let _alg := g.hom.toAlgebra
    ExteriorAlgebra.map e.hom.hom (ExteriorAlgebra.baseChangeEquiv R M S ((1 : S) ⊗ₜ[R] x)) =
      ExteriorAlgebra.mapₛₗ g.hom (transportedUnit g e) x := by
  let alg := g.hom.toAlgebra
  let E := ExteriorAlgebra.baseChangeEquiv R M S
  let F := (ExteriorAlgebra.map e.hom.hom).toRingHom.comp
    (E.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight (A := S)).toRingHom)
  suffices h : F = ExteriorAlgebra.mapₛₗ g.hom (transportedUnit g e) from RingHom.congr_fun h x
  apply ExteriorAlgebra.ringHom_ext
  · intro r
    rw [ExteriorAlgebra.mapₛₗ_algebraMap]
    change ExteriorAlgebra.map e.hom.hom (E (Algebra.TensorProduct.includeRight
      (algebraMap R (ExteriorAlgebra R M) r))) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S, E.commutes]
    exact (ExteriorAlgebra.map e.hom.hom).commutes (g.hom r)
  · intro m
    change ExteriorAlgebra.map e.hom.hom (E ((1 : S) ⊗ₜ[R] ExteriorAlgebra.ι R m)) = _
    rw [ExteriorAlgebra.baseChangeEquiv_apply, ExteriorAlgebra.mapₛₗ_ι]
    exact ExteriorAlgebra.map_apply_ι e.hom.hom (vector g M m)

end MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
