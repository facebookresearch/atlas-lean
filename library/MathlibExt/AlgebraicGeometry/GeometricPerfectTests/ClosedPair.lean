/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ConePair
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CycleLift

/-! # The pair `(-z, b)` in the cone of `q` is closed when `dz = 0` and `qz = db` -/

public section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {P A B : RightModule k C}

/-- Differentiating an evaluated homogeneous family is evaluating its differential. -/
theorem component_delta {n : ℤ} (a : DGHom k n P A) (x : Cᵒᵖ) :
    δ n (n + 1) (DGFunctor.dgApp k n x a : Cochain _ _ n) =
      DGFunctor.dgApp k (n + 1) x (dgDifferential k n a) := by
  rw [DGFunctor.dgApp_dgDifferential, dgDifferential_linearHomComplex]

/-- The family `(-z,b)` into the cone is closed when `z` is closed and its image is `db`. -/
theorem conePair_neg_closed (q : A ⟶ B) {n : ℤ} (z : DGHom k (n + 1) P A)
    (hz : dgDifferential k (n + 1) z = 0) (b : DGHom k n P B)
    (h : (homPostcompose P q).f (n + 1) z = dgDifferential k n b) :
    dgDifferential k n (conePair q (-z) b) = 0 := by
  apply DGFunctor.dgHom_ext k
  intro x
  rw [← component_delta, map_zero, conePair_app]
  let zₓ : Cochain (P.toEnrichedFunctor.obj x) (A.toEnrichedFunctor.obj x) (n + 1) :=
    DGFunctor.dgApp k (n + 1) x z
  let bₓ : Cochain (P.toEnrichedFunctor.obj x) (B.toEnrichedFunctor.obj x) n :=
    DGFunctor.dgApp k n x b
  have hδ : δ (n + 1) (n + 1 + 1) zₓ = 0 := by rw [component_delta z x, hz, map_zero]
  have hb : δ n (n + 1) bₓ = zₓ.comp (Cochain.ofHom (moduleComponent q x)) (add_zero _) :=
    (component_delta b x).trans ((congrArg (DGFunctor.dgApp k (n + 1) x) h.symm).trans
      (homPostcompose_app q z x))
  let c : Cocycle _ _ (n + 1) := Cocycle.mk (-zₓ) _ rfl (by rw [δ_neg, hδ, neg_zero])
  have hp : δ n (n + 1) bₓ + c.1.comp (Cochain.ofHom (moduleComponent q x)) (add_zero _) = 0 := by
    change δ n (n + 1) bₓ + (-zₓ).comp _ _ = 0
    rw [Cochain.neg_comp, hb, add_neg_cancel]
  rw [map_neg]
  exact (mappingCone.liftCocycle (moduleComponent q x) c bₓ rfl hp).δ_eq_zero _

/-- Extract the second cochain of a cone-valued homogeneous family. -/
noncomputable def secondHom (q : A ⟶ B) {n : ℤ} (a : DGHom k n P (coneModule q)) :
    DGHom k n P B := dgComp k a (coneSecond q) (add_zero n)

/-- The extracted cochain is computed using the ordinary second projection in each fiber. -/
theorem secondHom_app (q : A ⟶ B) {n : ℤ} (a : DGHom k n P (coneModule q)) (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x (secondHom q a) = (DGFunctor.dgApp k n x a : Cochain _ _ n).comp
      (mappingCone.snd (moduleComponent q x)) (add_zero _) := by
  rw [secondHom, DGFunctor.dgApp_dgComp, dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero,
    one_smul, coneSecond_app]

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
