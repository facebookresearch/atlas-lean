/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Complement
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The native kernel of the split homology projection

The computed boundary complement maps to the actual chosen kernel of the
homology projection. Its inverse reads the two boundary coordinates of the
original kernel inclusion. No comparison isomorphism is a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- The actual kernel of the specified termwise homology projection is the boundary complement. -/
def projectionKernelIso (i : ι) :
    R.boundaryComplement i ≅ kernel (R.homologyProjection.f i) where
  hom := kernel.lift _ (R.complementInclusion i)
    (R.complementInclusion_homologyProjection i)
  inv := kernel.ι _ ≫ R.complementProjection i
  hom_inv_id := by
    rw [← Category.assoc, kernel.lift_ι]
    exact R.complementInclusion_projection i
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (R.homologyProjection.f i))).1
    simp only [Category.assoc, kernel.lift_ι, Category.id_comp]
    exact R.factor_through_complement i (kernel.ι _) (kernel.condition _)

/-- The constructed isomorphism retains the original kernel inclusion. -/
@[reassoc]
lemma projectionKernelIso_hom_ι (i : ι) :
    (R.projectionKernelIso i).hom ≫ kernel.ι (R.homologyProjection.f i) =
      R.complementInclusion i :=
  kernel.lift_ι _ _ _

/-- The inverse coordinate map followed by the boundary inclusion is the native kernel inclusion. -/
lemma projectionKernelIso_inv_complementInclusion (i : ι) :
    (R.projectionKernelIso i).inv ≫ R.complementInclusion i =
      kernel.ι (R.homologyProjection.f i) := by
  rw [← R.projectionKernelIso_hom_ι, Iso.inv_hom_id_assoc]

/-- The inverse reads the actual kernel inclusion through the computed boundary projection. -/
lemma projectionKernelIso_inv (i : ι) :
    (R.projectionKernelIso i).inv =
      kernel.ι (R.homologyProjection.f i) ≫ R.complementProjection i := rfl

/-- The first kernel coordinate is the incoming boundary coordinate of its native inclusion. -/
lemma projectionKernelIso_inv_fst (i : ι) :
    (R.projectionKernelIso i).inv ≫ biprod.fst =
      kernel.ι (R.homologyProjection.f i) ≫ (R.splitting₂ i).r ≫
        (R.splitting₁ i).r := by
  simp only [R.projectionKernelIso_inv, Category.assoc, R.complementProjection_fst]

/-- The second kernel coordinate is the outgoing boundary map of its native inclusion. -/
lemma projectionKernelIso_inv_snd (i : ι) :
    (R.projectionKernelIso i).inv ≫ biprod.snd =
      kernel.ι (R.homologyProjection.f i) ≫ R.d i := by
  simp only [R.projectionKernelIso_inv, Category.assoc, R.complementProjection_snd]

/-- A native kernel lift reads the same two coordinates as the original zero-coordinate map. -/
lemma kernelLift_projectionKernelIso_inv {W : C} (i : ι) (f : W ⟶ K.X i)
    (hf : f ≫ R.homologyProjection.f i = 0) :
    kernel.lift _ f hf ≫ (R.projectionKernelIso i).inv =
      f ≫ R.complementProjection i := by
  simp only [R.projectionKernelIso_inv, kernel.lift_ι_assoc]

/-- The incoming boundary generator keeps its actual map into the original term. -/
lemma inl_projectionKernelIso_hom_ι (i : ι) :
    biprod.inl ≫ (R.projectionKernelIso i).hom ≫ kernel.ι (R.homologyProjection.f i) =
      R.b i ≫ R.z i := by
  rw [R.projectionKernelIso_hom_ι]
  exact R.inl_complementInclusion i

/-- The outgoing boundary generator keeps its specified section into the original term. -/
lemma inr_projectionKernelIso_hom_ι (i : ι) :
    biprod.inr ≫ (R.projectionKernelIso i).hom ≫ kernel.ι (R.homologyProjection.f i) =
      (R.splitting₂ i).s := by
  rw [R.projectionKernelIso_hom_ι]
  exact R.inr_complementInclusion i

end HomologicalComplex.SplitCycleRows
