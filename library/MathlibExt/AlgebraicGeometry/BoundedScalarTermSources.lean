/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedScalarTermSources.Exterior
public import MathlibExt.AlgebraicGeometry.BoundedScalarTermSources.Unit
public import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorSources

/-!
# Scalar extension of the terms of a bounded determinant

For a bounded complex of finite projective modules, the given cochain isomorphism transports
the base change of the exterior annihilator in each degree. Transporting functionals along the
inverse determinant isomorphism makes evaluation commute with scalar extension.

## References

* [F. F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves, I:
  Preliminaries on “det” and “Div”* (§§1–2) (not read; unverified)][knudsenMumford1976]
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

open CategoryTheory
open MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants
open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
open MathlibExt.AlgebraicGeometry.DeterminantScalarTensorModels
open scoped TensorProduct

/-- Normalize the completed projective exterior and dual scalar sources in every degree. -/
public def scalarTermSources {R S : CommRingCat.{0}} (g : R ⟶ S)
    (C : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)
    (D : ScalarPresentation g C) : TermSources g C D := by
  let alg := g.hom.toAlgebra
  let M (i : ℤ) := C.cochain.X i
  let L (i : ℤ) := ModuleCat.of R (determinantModule R (M i))
  let N (i : ℤ) := D.target.cochain.X i
  let e (i : ℤ) : (ModuleCat.extendScalars g.hom).obj (M i) ≅ N i :=
    (HomologicalComplex.eval _ _ i).mapIso D.cochain.symm
  let b (i : ℤ) : S ⊗[R] M i ≃ₗ[S] N i := (e i).toLinearEquiv
  let d (i : ℤ) : (ModuleCat.extendScalars g.hom).obj (L i) ≅
      ModuleCat.of S (determinantModule S (N i)) :=
    ((determinantBaseChangeEquiv (M := M i) S).trans (determinantEquiv (b i))).toModuleIso
  have fp (i : ℤ) : Module.Finite R (L i) ∧ Module.Projective R (L i) :=
    determinantModule_finite_projective (M := M i)
  let u (i : ℤ) := (scalarTensorSources g).dual (L i) (fp i).1 (fp i).2
  let δ (i : ℤ) := u i ≪≫ (d i).toLinearEquiv.symm.dualMap.toModuleIso
  refine
    { scalar := fun i ↦ transportedUnit_isScalarExtension g (e i)
      determinant := fun i ↦
        { map := transportedUnit g (d i)
          scalarExtension := transportedUnit_isScalarExtension g (d i)
          normalization := ?_ }
      dual := fun i ↦ transportedUnit g (δ i)
      dual_scalar := fun i ↦ transportedUnit_isScalarExtension g (δ i)
      dual_normalized := ?_ }
  · intro x
    change ExteriorAlgebra.map (e i).hom.hom ((determinantBaseChangeEquiv S
      ((1 : S) ⊗ₜ[R] x)).val) = _
    rw [determinantBaseChangeEquiv_val, LinearMap.baseChange_tmul]
    exact exteriorBaseChange_unit g (e i) x.val
  · intro i a v
    change (u i).hom (vector g _ a)
      ((d i).toLinearEquiv.symm ((d i).toLinearEquiv (vector g _ v))) = _
    rw [LinearEquiv.symm_apply_apply]
    simpa only [one_smul, one_mul] using
      (scalarTensorSources g).dual_normalized (L i) (fp i).1 (fp i).2 1 1 a v

end WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
