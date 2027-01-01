/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedAffineDeRhamSystem

/-!
# Testing the affine de Rham system

On a replacement augmentation, check the image of a coefficient times a one-form
at the vertex and the quasi-isomorphism in weight two. The unit survives in weight zero,
whereas the identity acts by zero in weight minus one.
-/

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

noncomputable section

private abbrev baseAlgebra : SAlg ℤ :=
  (SimplicialObject.const (CommAlgCat ℤ)).obj (CommAlgCat.of ℤ ℤ)

private abbrev vertex := op (SimplexCategory.mk 0)

variable (Q : AlgebraReplacementFunctor ℤ)

example (b : Fin 2 → (Q.functor.obj (Q.functor.obj baseAlgebra)).obj vertex) :
    let D := derived_affine_deRham_system ℤ Q
    let A := Q.functor.obj baseAlgebra
    let f := Q.augmentation.app baseAlgebra
    (((D.forms A).termIso 1 vertex).inv ≫ ((D.simplicial_map A baseAlgebra f).map 1).app vertex ≫
      ((D.forms baseAlgebra).termIso 1 vertex).hom) (formGenerator (Q.functor.obj A) 1 vertex b) =
      formGenerator A 1 vertex (fun i ↦ (Q.functor.map f).app vertex (b i)) :=
  ((derived_affine_deRham_system ℤ Q).simplicial_map _ _ _).generator 1 vertex b

-- At weight zero the coefficient one survives even on the replaced algebra:
-- its augmentation back to the constant integers still has coefficient one.
example :
    let D := derived_affine_deRham_system ℤ Q
    let M := D.forms baseAlgebra
    (M.termIso 0 vertex).inv
      (formGenerator (Q.functor.obj baseAlgebra) 0 vertex (fun _ ↦ 1)) ≠ 0 := by
  let B := (Q.functor.obj baseAlgebra).obj vertex
  let M := (derived_affine_deRham_system ℤ Q).forms baseAlgebra
  change (M.termIso 0 vertex).inv (formGenerator _ 0 vertex (fun _ ↦ 1)) ≠ 0
  intro h
  have hgen := ConcreteCategory.congr_arg (M.termIso 0 vertex).hom h
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, map_zero] at hgen
  change (1 : B) • exteriorPower.ιMulti B 0 _ = 0 at hgen
  have hc := congrArg (exteriorPower.zeroEquiv B Ω[B⁄ℤ]) hgen
  rw [one_smul, exteriorPower.zeroEquiv_ιMulti, map_zero] at hc
  have hint := congrArg (Q.augmentation.app baseAlgebra |>.app vertex).hom hc
  rw [map_one, map_zero] at hint
  exact one_ne_zero (α := ℤ) hint

example : QuasiIso (((derived_affine_deRham_system ℤ Q).functor.map
    (Q.augmentation.app baseAlgebra)).map 2) :=
  (derived_affine_deRham_system ℤ Q).homotopy_invariant _ _ _ (Q.trivialFibration baseAlgebra).2 2

example : (((derived_affine_deRham_system ℤ Q).functor.map (𝟙 baseAlgebra)).map (-1)) = 0 := by
  let D := derived_affine_deRham_system ℤ Q
  have hz := (D.model baseAlgebra).negative (-1) (by decide)
  rw [D.object_eq baseAlgebra] at hz
  exact hz.eq_of_src _ _

end
