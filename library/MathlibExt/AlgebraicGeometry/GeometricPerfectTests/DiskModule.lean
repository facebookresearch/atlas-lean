/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ConeDescent

/-! # Free disks and their generators -/

public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource CochainComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k}

/-- The disk whose free generator lies in degree `n`. -/
abbrev disk (x : C) (n : ℤ) := coneModule (𝟙 (sphere x (n + 1)))

/-- The original sphere included as the boundary of the free disk. -/
abbrev boundary (x : C) (n : ℤ) : sphere x (n + 1) ⟶ disk x n := coneInclusion (𝟙 _)

/-- The free disk generator lies in the first summand. -/
@[expose] def diskGenerator (x : C) (n : ℤ) : ((disk x n).toEnrichedFunctor.obj (op x)).X n :=
  (mappingCone.inl (moduleComponent (𝟙 (sphere x (n + 1))) (op x))).v (n + 1) n (by omega)
    (generator x (n + 1))

/-- The ordinary cone inclusion is computed by the coefficient cone inclusion. -/
theorem inclusion_f {A B : RightModule k C} (q : A ⟶ B) (x : Cᵒᵖ) (n : ℤ) :
    (moduleComponent (coneInclusion q) x).f n = (mappingCone.inr (moduleComponent q x)).f n := by
  have h := (coneModelOfMap q).inclusion_eq x n
  exact (Category.comp_id _).symm.trans h

/-- The differential of the free generator is the included sphere generator. -/
theorem diskGenerator_d (x : C) (n : ℤ) :
    ((disk x n).toEnrichedFunctor.obj (op x)).d n (n + 1) (diskGenerator x n) =
      (moduleComponent (boundary x n) (op x)).f (n + 1) (generator x (n + 1)) := by
  let S := sphere x (n + 1)
  let e := moduleComponent (𝟙 S) (op x)
  have h := CategoryTheory.congr_fun (mappingCone.inl_v_d e (n + 1) n (n + 1 + 1)
    (by omega) (by omega)) (generator x (n + 1))
  refine h.trans ?_
  change (mappingCone.inr e).f (n + 1) (e.f (n + 1) (generator x (n + 1))) -
    (mappingCone.inl e).v (n + 1 + 1) (n + 1) (by omega)
      (((sphere x (n + 1)).toEnrichedFunctor.obj (op x)).d
      (n + 1) (n + 1 + 1) (generator x (n + 1))) = _
  rw [generator_closed, map_zero, sub_zero, inclusion_f]
  exact congrArg ((mappingCone.inr e).f (n + 1))
    (CategoryTheory.congr_fun (HomologicalComplex.congr_hom (component_id S (op x)) _) _)

private abbrev cellTop (x : C) (n : ℤ) (M : RightModule k C)
    (v : (M.toEnrichedFunctor.obj (op x)).X n) :=
  sphereFrom x (n + 1) (-1) n (by omega) M v

private abbrev cellBottom (x : C) (n : ℤ) (M : RightModule k C)
    (v : (M.toEnrichedFunctor.obj (op x)).X n) :=
  sphereMap x (n + 1) M ((M.toEnrichedFunctor.obj (op x)).d n (n + 1) v) (by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl)

private theorem cellEq (x : C) (n : ℤ) (M : RightModule k C)
    (v : (M.toEnrichedFunctor.obj (op x)).X n) :
    dgDifferential k (-1) (cellTop x n M v) = moduleCycle (𝟙 _ ≫ cellBottom x n M v) := by
  apply readAt_injective x (n + 1) 0 (n + 1) (add_zero _) M
  rw [Category.id_comp]
  refine (readAt_d (cellTop x n M v) n (n + 1) (by omega) (by omega)).trans ?_
  exact (congrArg ((M.toEnrichedFunctor.obj (op x)).d n (n + 1))
    (readAt_from x (n + 1) (-1) n (by omega) v)).trans
      ((sphereMap_generator x (n + 1) M _ _).symm.trans (readAt_cycle (cellBottom x n M v)).symm)

/-- The module map taking the free disk generator to an arbitrary element. -/
def diskMap (x : C) (n : ℤ) (M : RightModule k C)
    (v : (M.toEnrichedFunctor.obj (op x)).X n) :
    disk x n ⟶ M := by
  exact descendCone (𝟙 _) (cellTop x n M v) (cellBottom x n M v) (cellEq x n M v)

/-- Evaluation of the disk map recovers its prescribed value. -/
theorem diskMap_generator (x : C) (n : ℤ) (M : RightModule k C)
    (v : (M.toEnrichedFunctor.obj (op x)).X n) :
    (moduleComponent (diskMap x n M v) (op x)).f n (diskGenerator x n) = v := by
  exact (CategoryTheory.congr_fun (inl_desc (𝟙 _) (cellTop x n M v) (cellBottom x n M v)
    (cellEq x n M v) (op x) (n + 1) n (by omega)) (generator x (n + 1))).trans
      (readAt_from x (n + 1) (-1) n (by omega) v)

end MathlibExt.CategoryTheory.DGModuleCells
