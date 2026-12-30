/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedScalarTermSources
import MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange
import Mathlib.Data.ZMod.Basic

/-!
For the complex with `ℤ` in degree one and zero elsewhere, reduction modulo two sends the
determinant generator to the reduced generator. The transported functional evaluates to `1`
on that generator and to `0` on its double.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
open MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants
open MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange
open MathlibExt.AlgebraicGeometry.DeterminantScalarTensorModels
open WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
open scoped TensorProduct

noncomputable section

private def termData (i : ℤ) : { X : ModuleCat.{0} ℤ //
    Module.Finite ℤ X ∧ Module.Projective ℤ X } :=
  if i = 1 then ⟨ModuleCat.of ℤ ℤ, inferInstance, inferInstance⟩
  else ⟨ModuleCat.of ℤ PUnit, inferInstance, inferInstance⟩

private def integral : Complex (CommRingCat.of ℤ) where
  cochain := { X := fun i ↦ (termData i).val
               d := fun _ _ ↦ 0
               shape := fun _ _ _ ↦ rfl
               d_comp_d' := fun _ _ _ _ _ ↦ zero_comp }
  finite i := (termData i).property.1
  projective i := (termData i).property.2
  bounded := by
    refine ⟨1, 1, fun i hi ↦ ?_⟩
    have h : i ≠ 1 := by omega
    change IsZero (termData i).val
    rw [termData, ite_eq_right h]
    exact ModuleCat.isZero_of_subsingleton _

private abbrev modTwo : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 2) :=
  CommRingCat.ofHom (Int.castRingHom (ZMod 2))

private abbrev sources := scalarTermSources modTwo integral (scalarPresentation modTwo integral)

-- The degree-one exterior generator is killed by wedging with any further integer vector.
private def generator : determinantModule ℤ (integral.cochain.X 1) := by
  change determinantModule ℤ ℤ
  refine ⟨ExteriorAlgebra.ι ℤ 1, ?_⟩
  simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulLeft_apply]
  intro m
  calc
    _ = (m • ExteriorAlgebra.ι ℤ (1 : ℤ)) * ExteriorAlgebra.ι ℤ 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    _ = 0 := by rw [smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

private def coefficient : Module.Dual ℤ (determinantModule ℤ (integral.cochain.X 1)) :=
  (ExteriorAlgebra.ιInv (R := ℤ) (M := ℤ)).comp (determinantSubmodule ℤ ℤ).subtype

-- The exterior map carries the actual rank-one generator to the wedge of its reduced vector.
example : ((sources.determinant 1).map generator).val =
    ExteriorAlgebra.ι (ZMod 2) (vector modTwo (integral.cochain.X 1) (1 : ℤ)) := by
  exact ((sources.determinant 1).normalization generator).trans
    (ExteriorAlgebra.mapₛₗ_ι modTwo.hom (component modTwo integral _ 1) (1 : ℤ))

-- The transported odd-degree functional detects the reduced generator, but kills its double.
example : sources.dual 1 coefficient ((sources.determinant 1).map generator) = 1 ∧
    sources.dual 1 coefficient ((sources.determinant 1).map (2 • generator)) = 0 := by
  have h : coefficient generator = 1 := ExteriorAlgebra.ι_leftInverse (1 : ℤ)
  constructor
  · exact (sources.dual_normalized 1 coefficient generator).trans (congrArg modTwo.hom h)
  · have hd : coefficient (2 • generator) = 2 := by rw [map_nsmul, h]; decide
    exact (sources.dual_normalized 1 coefficient (2 • generator)).trans
      ((congrArg modTwo.hom hd).trans (by decide))
