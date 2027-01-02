/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.DiskMaps
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PrimitiveLift
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-! # Projective sphere and disk cells -/

public section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k}

/-- The value of any sphere map at the generator is closed. -/
theorem image_closed {x : C} {n : ℤ} {A : RightModule k C} (a : sphere x n ⟶ A) :
    (A.toEnrichedFunctor.obj (op x)).d n (n + 1)
      ((moduleComponent a (op x)).f n (generator x n)) = 0 :=
  (CategoryTheory.congr_fun ((moduleComponent a (op x)).comm n (n + 1)) (generator x n)).trans
    ((congrArg ((moduleComponent a (op x)).f (n + 1)) (generator_closed x n)).trans (map_zero _))

/-- Shifted representable spheres are projectively cofibrant over any commutative ring. -/
theorem sphere_cofibrant (x : C) (n : ℤ) : IsCofibrantModule (sphere x n) := by
  intro A B q hq f
  let v := (moduleComponent f (op x)).f n (generator x n)
  obtain ⟨a, ha, hev⟩ := CochainComplex.exists_primitive_over (moduleComponent q (op x))
    (hq (op x)).1 (hq (op x)).2 n 0 (map_zero _) v ((map_zero _).trans (image_closed f).symm)
  refine ⟨sphereMap x n A a ha, sphereMap_ext ?_⟩
  rw [comp_eval, sphereMap_generator]
  exact hev

/-- A free disk is projectively cofibrant: its generator can be lifted in its degree. -/
theorem disk_cofibrant (x : C) (n : ℤ) : IsCofibrantModule (disk x n) := by
  intro A B q hq f
  obtain ⟨a, ha⟩ := (hq (op x)).2 n ((moduleComponent f (op x)).f n (diskGenerator x n))
  refine ⟨diskMap x n A a, diskMap_ext ?_⟩
  rw [comp_eval, diskMap_generator]
  exact ha

/-- Attaching a disk along its boundary lifts on the left against every surjective
quasi-isomorphism of right DG modules. -/
theorem boundary_lifts (x : C) (n : ℤ) {A B : RightModule k C} (q : A ⟶ B)
    (hq : IsModuleTrivialFibration q) : HasLiftingProperty (boundary x n) q where
  sq_hasLift {f g} sq := by
    let z := (moduleComponent f (op x)).f (n + 1) (generator x (n + 1))
    let b := (moduleComponent g (op x)).f n (diskGenerator x n)
    have hz : (A.toEnrichedFunctor.obj (op x)).d (n + 1) (n + 2) z = 0 := by
      rw [show n + 2 = n + 1 + 1 by omega]
      exact image_closed f
    have hb : (moduleComponent q (op x)).f (n + 1) z =
        (B.toEnrichedFunctor.obj (op x)).d n (n + 1) b :=
      (comp_eval f q _ _ _).symm.trans ((congrArg (fun m ↦ (moduleComponent m (op x)).f (n + 1)
        (generator x (n + 1))) sq.w).trans (diskMap_boundary g))
    obtain ⟨a, ha, hqa⟩ := CochainComplex.exists_primitive_over (moduleComponent q (op x))
      (hq (op x)).1 (hq (op x)).2 n z hz b hb
    refine ⟨⟨diskMap x n A a, sphereMap_ext ?_, diskMap_ext ?_⟩⟩
    · rw [diskMap_boundary, diskMap_generator]
      exact ha
    · rw [comp_eval, diskMap_generator]
      exact hqa

end MathlibExt.CategoryTheory.DGModuleCells
