/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowTransformations
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowTransformations
public import MathlibExt.Algebra.Homology.WideKernelComparisonReindexExactness
public import MathlibExt.Algebra.Homology.WideCokernelComparisonReindexExactness

/-!
# Actual equation selection and natural coefficients commute on original comparison rows

Arbitrary selection maps retain the original joint-kernel or joint-quotient
reindex map. Native naturality on that map, together with the actual
product and coproduct component equations, proves both cubes. Neither
surjectivity of the selection nor preservation of products is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w w' uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {J : Type w'}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C} (r : J → I)

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X (fun j => (K (r j)).pt) (fun j => (K (r j)).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun j => F.obj (Y (r j)))]
  [HasProduct (fun i => G.obj (Y i))] [HasProduct (fun j => G.obj (Y (r j)))]

/-- Actual arbitrary equation selection commutes with original natural kernel-row coefficients. -/
theorem wideKernelComparisonRow_reindex_transformation_cube
    (hK : ∀ i, IsLimit (K i)) (a : F ⟶ G) :
    wideKernelComparisonRowReindex F f K r hK ≫
      wideKernelComparisonRowTransformation F G (fun j => f (r j)) (fun j => K (r j)) a =
        wideKernelComparisonRowTransformation F G f K a ≫
          wideKernelComparisonRowReindex G f K r hK := by
  apply ShortComplex.hom_ext
  · exact a.naturality (wideJointKernelReindex f K r hK)
  · change 𝟙 _ ≫ a.app X = a.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  · change Pi.map' r (fun j => 𝟙 (F.obj (Y (r j)))) ≫
        Pi.map (fun j => a.app (Y (r j))) =
      Pi.map (fun i => a.app (Y i)) ≫ Pi.map' r (fun j => 𝟙 (G.obj (Y (r j))))
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, Pi.map_π, Pi.map'_comp_π_assoc,
      Pi.map'_comp_π, Pi.map_π_assoc, Category.id_comp, Category.comp_id]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X (fun j => (Q (r j)).pt) (fun j => (Q (r j)).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun j => F.obj (Y (r j)))]
  [HasCoproduct (fun i => G.obj (Y i))] [HasCoproduct (fun j => G.obj (Y (r j)))]

/-- Actual arbitrary image selection commutes with original natural quotient-row coefficients. -/
theorem wideCokernelComparisonRow_reindex_transformation_cube
    (hQ : ∀ i, IsColimit (Q i)) (a : F ⟶ G) :
    wideCokernelComparisonRowReindex F f Q r hQ ≫
      wideCokernelComparisonRowTransformation F G f Q a =
        wideCokernelComparisonRowTransformation F G (fun j => f (r j)) (fun j => Q (r j)) a ≫
          wideCokernelComparisonRowReindex G f Q r hQ := by
  apply ShortComplex.hom_ext
  · change Sigma.map' r (fun j => 𝟙 (F.obj (Y (r j)))) ≫
        Sigma.map (fun i => a.app (Y i)) =
      Sigma.map (fun j => a.app (Y (r j))) ≫ Sigma.map' r (fun j => 𝟙 (G.obj (Y (r j))))
    apply Sigma.hom_ext
    intro j
    simp only [← Category.assoc, Sigma.ι_comp_map', Sigma.ι_map,
      Category.id_comp, Category.comp_id]
    simp only [Category.assoc, Sigma.ι_comp_map', Category.id_comp]
  · change 𝟙 _ ≫ a.app X = a.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  · exact a.naturality (wideJointCokernelReindex f Q r hQ)

end Cokernel

end CategoryTheory.Limits.JointEquations
