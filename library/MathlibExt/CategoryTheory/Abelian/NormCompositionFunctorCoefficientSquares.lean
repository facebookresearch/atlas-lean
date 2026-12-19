/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionFunctorRows

/-!
# Arbitrary functor coefficients act on the actual comparison rows

An arbitrary natural transformation between functors preserving zero morphisms
gives the coefficient squares for their forward kernel-row and backward
cokernel-row comparisons. All components use the original kernel inclusions,
quotient projections and naturality at the original objects. No coefficient
invertibility, homology preservation or exact-functor hypothesis is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Abelian

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (τ : F ⟶ G)

private theorem kernelComparison_coefficient {U V : C} (a : U ⟶ V) :
    kernelComparison a F ≫
        kernel.map (F.map a) (G.map a) (τ.app U) (τ.app V) (τ.naturality a) =
      τ.app (kernel a) ≫ kernelComparison a G := by
  apply (cancel_mono (kernel.ι (G.map a))).mp
  calc
    (kernelComparison a F ≫
        kernel.map (F.map a) (G.map a) (τ.app U) (τ.app V) (τ.naturality a)) ≫
        kernel.ι (G.map a) =
      (kernelComparison a F ≫ kernel.ι (F.map a)) ≫ τ.app U := by
        rw [Category.assoc, kernel.map, kernel.lift_ι, ← Category.assoc]
    _ = F.map (kernel.ι a) ≫ τ.app U := by rw [kernelComparison_comp_ι]
    _ = τ.app (kernel a) ≫ G.map (kernel.ι a) := τ.naturality (kernel.ι a)
    _ = (τ.app (kernel a) ≫ kernelComparison a G) ≫ kernel.ι (G.map a) := by
      rw [Category.assoc, kernelComparison_comp_ι]

private theorem cokernelComparison_coefficient {U V : C} (a : U ⟶ V) :
    cokernel.map (F.map a) (G.map a) (τ.app U) (τ.app V) (τ.naturality a) ≫
        cokernelComparison a G =
      cokernelComparison a F ≫ τ.app (cokernel a) := by
  apply (cancel_epi (cokernel.π (F.map a))).mp
  calc
    cokernel.π (F.map a) ≫
        (cokernel.map (F.map a) (G.map a) (τ.app U) (τ.app V) (τ.naturality a) ≫
          cokernelComparison a G) =
      τ.app V ≫ (cokernel.π (G.map a) ≫ cokernelComparison a G) := by
        rw [← Category.assoc, cokernel.map, cokernel.π_desc, Category.assoc]
    _ = τ.app V ≫ G.map (cokernel.π a) := by rw [π_comp_cokernelComparison]
    _ = F.map (cokernel.π a) ≫ τ.app (cokernel a) :=
      (τ.naturality (cokernel.π a)).symm
    _ = cokernel.π (F.map a) ≫
        (cokernelComparison a F ≫ τ.app (cokernel a)) := by
      rw [← Category.assoc, π_comp_cokernelComparison]

private theorem compositeKernelComparison_coefficient :
    normCompositeKernelFunctorComparison F f g ≫
        kernel.map (F.map f ≫ F.map g) (G.map f ≫ G.map g) (τ.app X) (τ.app Z)
          (normCompositeCoefficient_square (F.map f) (F.map g) (G.map f) (G.map g)
            (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g)) =
      τ.app (kernel (f ≫ g)) ≫ normCompositeKernelFunctorComparison G f g := by
  apply (cancel_mono (kernel.ι (G.map f ≫ G.map g))).mp
  calc
    (normCompositeKernelFunctorComparison F f g ≫
        kernel.map (F.map f ≫ F.map g) (G.map f ≫ G.map g) (τ.app X) (τ.app Z)
          (normCompositeCoefficient_square (F.map f) (F.map g) (G.map f) (G.map g)
            (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g))) ≫
        kernel.ι (G.map f ≫ G.map g) =
      (normCompositeKernelFunctorComparison F f g ≫
        kernel.ι (F.map f ≫ F.map g)) ≫ τ.app X := by
          rw [Category.assoc, kernel.map, kernel.lift_ι, ← Category.assoc]
    _ = F.map (kernel.ι (f ≫ g)) ≫ τ.app X := by
      rw [normCompositeKernelFunctorComparison_inclusion]
    _ = τ.app (kernel (f ≫ g)) ≫ G.map (kernel.ι (f ≫ g)) :=
      τ.naturality (kernel.ι (f ≫ g))
    _ = (τ.app (kernel (f ≫ g)) ≫ normCompositeKernelFunctorComparison G f g) ≫
        kernel.ι (G.map f ≫ G.map g) := by
      rw [Category.assoc, normCompositeKernelFunctorComparison_inclusion]

private theorem compositeCokernelComparison_coefficient :
    cokernel.map (F.map f ≫ F.map g) (G.map f ≫ G.map g) (τ.app X) (τ.app Z)
        (normCompositeCoefficient_square (F.map f) (F.map g) (G.map f) (G.map g)
          (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g)) ≫
      normCompositeCokernelFunctorComparison G f g =
    normCompositeCokernelFunctorComparison F f g ≫ τ.app (cokernel (f ≫ g)) := by
  apply (cancel_epi (cokernel.π (F.map f ≫ F.map g))).mp
  calc
    cokernel.π (F.map f ≫ F.map g) ≫
        (cokernel.map (F.map f ≫ F.map g) (G.map f ≫ G.map g) (τ.app X) (τ.app Z)
          (normCompositeCoefficient_square (F.map f) (F.map g) (G.map f) (G.map g)
            (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g)) ≫
          normCompositeCokernelFunctorComparison G f g) =
      τ.app Z ≫ (cokernel.π (G.map f ≫ G.map g) ≫
        normCompositeCokernelFunctorComparison G f g) := by
          rw [← Category.assoc, cokernel.map, cokernel.π_desc, Category.assoc]
    _ = τ.app Z ≫ G.map (cokernel.π (f ≫ g)) := by
      rw [normCompositeCokernelFunctorComparison_projection]
    _ = F.map (cokernel.π (f ≫ g)) ≫ τ.app (cokernel (f ≫ g)) :=
      (τ.naturality (cokernel.π (f ≫ g))).symm
    _ = cokernel.π (F.map f ≫ F.map g) ≫
        (normCompositeCokernelFunctorComparison F f g ≫
          τ.app (cokernel (f ≫ g))) := by
      rw [← Category.assoc, normCompositeCokernelFunctorComparison_projection]

/-- **An arbitrary functor coefficient gives the actual forward kernel-row square.**
Let \(C,D\) be abelian, \(F,G:C\to D\) preserve zero morphisms,
\(f:X\to Y\), \(g:Y\to Z\), and \(\tau:F\to G\) be arbitrary.
For the original kernel row \(K\), its native comparisons satisfy
\[\kappa_F;K(\tau)=K(\tau);\kappa_G,\]
where the left \(K(\tau)\) uses the actual factor coefficients
\((\tau_X,\tau_Y,\tau_Z)\), and the right one is the actual mapped-row transformation.
Each component square is original naturality at its native kernel inclusion.

Source: derived here.
-/
theorem normCompositeKernelRowFunctorComparison_coefficient :
    normCompositeKernelRowFunctorComparison F f g ≫
        normCompositeKernelRowHom (F.map f) (F.map g) (G.map f) (G.map g)
          (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g) =
      (normCompositeKernelRow f g).mapNatTrans τ ≫
        normCompositeKernelRowFunctorComparison G f g := by
  apply ShortComplex.Hom.ext
  · exact kernelComparison_coefficient F G τ f
  · exact compositeKernelComparison_coefficient F G f g τ
  · exact kernelComparison_coefficient F G τ g

/-- **An arbitrary functor coefficient gives the actual backward quotient-row square.**
For abelian \(C,D\), zero-preserving \(F,G:C\to D\), original factors
\(f:X\to Y\), \(g:Y\to Z\), and arbitrary \(\tau:F\to G\),
the native quotient comparisons satisfy
\[Q(\tau);\chi_G=\chi_F;Q(\tau).\]
The first map uses the actual factor coefficients \((\tau_X,\tau_Y,\tau_Z)\),
and the last map is the actual transformation of the original quotient row.
Native epic quotient projections detect all three original naturality squares.

Source: derived here.
-/
theorem normCompositeCokernelRowFunctorComparison_coefficient :
    normCompositeCokernelRowHom (F.map f) (F.map g) (G.map f) (G.map g)
        (τ.app X) (τ.app Y) (τ.app Z) (τ.naturality f) (τ.naturality g) ≫
      normCompositeCokernelRowFunctorComparison G f g =
    normCompositeCokernelRowFunctorComparison F f g ≫
      (normCompositeCokernelRow f g).mapNatTrans τ := by
  apply ShortComplex.Hom.ext
  · exact cokernelComparison_coefficient F G τ f
  · exact compositeCokernelComparison_coefficient F G f g τ
  · exact cokernelComparison_coefficient F G τ g

end CategoryTheory.Abelian
