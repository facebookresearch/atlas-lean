/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.FiberColimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Cycles in filtered colimits of right DG modules

Suppose the coefficient module category has colimits of the given filtered shape and the forgetful
functor to types preserves them. Every cycle in a colimit fiber is the image of a stage cycle,
and a stage element mapping to zero vanishes at some later stage.
-/

public section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleColimits

universe u v w
variable {k : Type u} [CommRing k] {C : DGCat k} {J : Type v} [Category.{w} J] [IsFiltered J]
    (D : J ⥤ RightModule k C) [HasColimitsOfShape J (ModuleCat.{u} k)]
    [PreservesColimitsOfShape J (forget (ModuleCat.{u} k))]

omit [IsFiltered J] in
/-- Every element of the fiber colimit comes from a stage. -/
theorem leg_jointly_surjective (x : Cᵒᵖ) (n : ℤ) (z : (value D x).X n) :
    ∃ (t : J) (a : ((D.obj t).toEnrichedFunctor.obj x).X n), leg D t x n a = z :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (ModuleCat k)) (colimit.isColimit (fiber D x n))) z

/-- An element mapping to zero already maps to zero at some later stage. -/
theorem zero_at_stage {t : J} (x : Cᵒᵖ) (n : ℤ) (a : ((D.obj t).toEnrichedFunctor.obj x).X n)
    (h : leg D t x n a = 0) : ∃ (t' : J) (f : t ⟶ t'), (moduleComponent (D.map f) x).f n a = 0 := by
  let H := isColimitOfPreserves (forget (ModuleCat k)) (colimit.isColimit (fiber D x n))
  obtain ⟨t', f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' H (i := t) a 0).1
    (h.trans (map_zero (leg D t x n).hom).symm)
  exact ⟨t', f, hf.trans (map_zero ((moduleComponent (D.map f) x).f n).hom)⟩

/-- A cycle of the colimit has a representative that is already a cycle at one finite stage
when the diagram is a sequence, or at one object for a general filtered index. -/
theorem cycle_at_stage (x : Cᵒᵖ) (i j : ℤ) (z : (value D x).X i) (hz : (value D x).d i j z = 0) :
    ∃ (t : J) (a : ((D.obj t).toEnrichedFunctor.obj x).X i),
      ((D.obj t).toEnrichedFunctor.obj x).d i j a = 0 ∧ leg D t x i a = z := by
  obtain ⟨t, a, ha⟩ := leg_jointly_surjective D x i z
  have h : leg D t x j (((D.obj t).toEnrichedFunctor.obj x).d i j a) = 0 :=
    (CategoryTheory.congr_fun (leg_d D t x i j) a).symm.trans
      ((congrArg ((value D x).d i j) ha).trans hz)
  obtain ⟨s, f, hf⟩ := zero_at_stage D x j _ h
  refine ⟨s, (moduleComponent (D.map f) x).f i a, ?_, ?_⟩
  · exact (CategoryTheory.congr_fun ((moduleComponent (D.map f) x).comm i j) a).trans hf
  · exact (CategoryTheory.congr_fun (colimit.w (fiber D x i) f) a).trans ha

end MathlibExt.CategoryTheory.DGModuleColimits
