/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ConeCoords

/-! # Lifting a pair of homogeneous module maps into a cone -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleShifts

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {P A B : RightModule k C}

/-- Graded naturality at indices with specified differences, without a transport at the endpoint. -/
theorem component_w {n p : ℤ} (b : DGHom k n P A) {x y : Cᵒᵖ} (a : DGHom k p x y)
    (i j l t : ℤ) (hj : i + p = j) (hl : i + n = l) (ht : j + n = t) :
    (p * n).negOnePow • ((P.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j hj ≫
      (DGFunctor.dgApp k n y b : Cochain _ _ n).v j t ht) =
      (DGFunctor.dgApp k n x b : Cochain _ _ n).v i l hl ≫
        (A.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v l t (by omega) := by
  subst j l t
  exact (isNatural_iff_componentNatural.1 (DGFunctor.isNatural_dgApp k b)) p a i

private abbrev pair (q : A ⟶ B) {n : ℤ} (a : DGHom k (n + 1) P A) (b : DGHom k n P B)
    (x : Cᵒᵖ) : Cochain (P.toEnrichedFunctor.obj x) (mappingCone (moduleComponent q x)) n :=
  mappingCone.liftCochain (moduleComponent q x) (DGFunctor.dgApp k (n + 1) x a)
    (DGFunctor.dgApp k n x b) rfl

private theorem pair_natural (q : A ⟶ B) {n : ℤ} (a : DGHom k (n + 1) P A) (b : DGHom k n P B) :
    ComponentNatural P (coneModule q) n (pair q a b) := by
  intro x y p v i
  rw [coneModule_dgMap_v]
  change (p * n).negOnePow • ((P.toEnrichedFunctor.dgMap p v : Cochain _ _ p).v i (i + p) rfl ≫
    (pair q a b y).v (i + p) (i + p + n) rfl) = (pair q a b x).v i (i + n) rfl ≫
    coneAction q x y p (i + n) (i + p + n) (by omega) v
  apply mappingCone.ext_to (moduleComponent q y) (i + p + n) (i + p + n + 1) rfl
  · simp only [pair, Linear.units_smul_comp, Category.assoc, mappingCone.liftCochain_v_fst_v,
      coneAction_fst, Linear.comp_units_smul, mappingCone.liftCochain_v_fst_v_assoc]
    rw [← component_w a v i (i + p) (i + n + 1) (i + p + n + 1) rfl (by omega) (by omega),
      smul_smul, mul_add, mul_one, Int.negOnePow_add, mul_left_comm, Int.units_mul_self, mul_one]
  · simp only [pair, Linear.units_smul_comp, Category.assoc, mappingCone.liftCochain_v_snd_v,
      coneAction_snd, mappingCone.liftCochain_v_snd_v_assoc]
    exact component_w b v i (i + p) (i + n) (i + p + n) rfl rfl rfl

/-- Pair the two homogeneous coordinates in the actual cone module. -/
def conePair (q : A ⟶ B) {n : ℤ} (a : DGHom k (n + 1) P A) (b : DGHom k n P B) :
    DGHom k n P (coneModule q) :=
  (DGFunctor.dgHomEquiv k P (coneModule q) n).symm ⟨pair q a b,
    DGFunctor.mem_natTransSubmodule.2 (isNatural_iff_componentNatural.2 (pair_natural q a b))⟩

/-- The paired family is the usual lift of cochains in every fiber. -/
theorem conePair_app (q : A ⟶ B) {n : ℤ} (a : DGHom k (n + 1) P A) (b : DGHom k n P B)
    (x : Cᵒᵖ) : DGFunctor.dgApp k n x (conePair q a b) =
      mappingCone.liftCochain (moduleComponent q x)
      (DGFunctor.dgApp k (n + 1) x a) (DGFunctor.dgApp k n x b) rfl :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
