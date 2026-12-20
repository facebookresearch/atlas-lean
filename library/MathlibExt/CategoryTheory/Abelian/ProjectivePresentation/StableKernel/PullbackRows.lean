/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Actual pullback rows of projective presentations

Two native projective presentations of the same object have a common
pullback object. Pulling the second kernel sequence back through the first
presentation gives the actual short exact row from the second kernel to
that pullback and then to the first projective object. The native pullback
and short-exact APIs supply every map and exactness statement.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (P Q : ProjectivePresentation X)

/-- The actual common pullback carries the two original presentation projections. -/
abbrev pullbackObject : C := pullback P.f Q.f

/-- The original second kernel sequence pulled through the first presentation. -/
abbrev pullbackRow : ShortComplex C := (ShortComplex.kernelSequence Q.f).pull P.f

/-- The first object of the pulled row is the original second presentation kernel. -/
@[simp] lemma pullbackRow_X₁ : (pullbackRow P Q).X₁ = kernel Q.f := rfl

/-- The middle object is exactly the native common pullback. -/
@[simp] lemma pullbackRow_X₂ : (pullbackRow P Q).X₂ = pullbackObject P Q := rfl

/-- The last object is the original first projective presentation object. -/
@[simp] lemma pullbackRow_X₃ : (pullbackRow P Q).X₃ = P.p := rfl

/-- The last map retains the native first pullback projection. -/
@[simp] lemma pullbackRow_g : (pullbackRow P Q).g = pullback.fst P.f Q.f := rfl

/-- The kernel inclusion has zero first presentation component. -/
@[reassoc (attr := simp)] lemma pullbackRow_f_fst :
    (pullbackRow P Q).f ≫ pullback.fst P.f Q.f = 0 := by
  change pullback.lift (0 : kernel Q.f ⟶ P.p) (kernel.ι Q.f) (by simp) ≫
    pullback.fst P.f Q.f = 0
  exact pullback.lift_fst _ _ _

/-- The second presentation component is the original native kernel inclusion. -/
@[reassoc (attr := simp)] lemma pullbackRow_f_snd :
    (pullbackRow P Q).f ≫ pullback.snd P.f Q.f = kernel.ι Q.f := by
  change pullback.lift (0 : kernel Q.f ⟶ P.p) (kernel.ι Q.f) (by simp) ≫
    pullback.snd P.f Q.f = kernel.ι Q.f
  exact pullback.lift_snd _ _ _

/-- The native short-exact pullback theorem earns the actual common-presentation row. -/
lemma pullbackRow_shortExact : (pullbackRow P Q).ShortExact := by
  have hQ : (ShortComplex.kernelSequence Q.f).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact Q.f
      mono_f := inferInstance
      epi_g := inferInstance }
  exact hQ.pull P.f

/-- The first pullback projection is epic because the second presentation is epic. -/
instance pullbackObject_fst_epi : Epi (pullback.fst P.f Q.f) := by infer_instance

/-- The second pullback projection is epic because the first presentation is epic. -/
instance pullbackObject_snd_epi : Epi (pullback.snd P.f Q.f) := by infer_instance

/-- Both original presentation maps have the same value on the common pullback. -/
@[reassoc] lemma pullbackObject_condition :
    pullback.fst P.f Q.f ≫ P.f = pullback.snd P.f Q.f ≫ Q.f :=
  pullback.condition

end CategoryTheory.ProjectivePresentation.StableKernel
