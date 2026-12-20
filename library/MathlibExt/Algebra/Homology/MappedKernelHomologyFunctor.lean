/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappedKernelShortComplexNaturality
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The mapped-kernel homology functor

Commuting squares of original morphisms give a functor to mapped kernel
rows and hence a homology functor. Transport through the derived homology
isomorphisms gives the functor of kernel-comparison cokernels. Its map on
each square is the native cokernel map of the comparison square, and its
projection equation retains the native kernel map on mapped morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasKernels C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Original commuting squares map functorially to mapped kernel rows. -/
def mappedKernelShortComplexFunctor : Arrow C ⥤ ShortComplex D where
  obj a := F.mappedKernelShortComplex a.hom
  map {a b} s := F.mappedKernelShortComplexMap a.hom b.hom s.left s.right s.w.symm
  map_id a := F.mappedKernelShortComplexMap_id a.hom
  map_comp {a b c} s t :=
    F.mappedKernelShortComplexMap_comp a.hom b.hom c.hom
      s.left s.right s.w.symm t.left t.right t.w.symm

/-- Homology of the mapped kernel rows is functorial in the original morphism. -/
def mappedKernelHomologyFunctor : Arrow C ⥤ D :=
  F.mappedKernelShortComplexFunctor ⋙ ShortComplex.homologyFunctor D

/-- Comparison cokernels inherit this functor structure through the derived homology chart. -/
def kernelComparisonCokernelFunctor : Arrow C ⥤ D where
  obj a := cokernel (kernelComparison a.hom F)
  map {a b} s := (F.mappedKernelHomologyIso a.hom).inv ≫
    F.mappedKernelHomologyFunctor.map s ≫ (F.mappedKernelHomologyIso b.hom).hom
  map_id a := by
    change (F.mappedKernelHomologyIso a.hom).inv ≫
      F.mappedKernelHomologyFunctor.map (𝟙 a) ≫
        (F.mappedKernelHomologyIso a.hom).hom = 𝟙 _
    rw [Functor.map_id]
    simp
  map_comp {a b c} s t := by
    change (F.mappedKernelHomologyIso a.hom).inv ≫
        F.mappedKernelHomologyFunctor.map (s ≫ t) ≫
        (F.mappedKernelHomologyIso c.hom).hom =
      ((F.mappedKernelHomologyIso a.hom).inv ≫ F.mappedKernelHomologyFunctor.map s ≫
        (F.mappedKernelHomologyIso b.hom).hom) ≫
      ((F.mappedKernelHomologyIso b.hom).inv ≫ F.mappedKernelHomologyFunctor.map t ≫
        (F.mappedKernelHomologyIso c.hom).hom)
    rw [Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The derived homology charts form a natural isomorphism to comparison cokernels. -/
def mappedKernelHomologyNatIso :
    F.mappedKernelHomologyFunctor ≅ F.kernelComparisonCokernelFunctor :=
  NatIso.ofComponents (fun a => F.mappedKernelHomologyIso a.hom) (by
    intro a b s
    simp only [kernelComparisonCokernelFunctor, Category.assoc, Iso.hom_inv_id_assoc])

/-- The transported functor map is the native map of comparison cokernels. -/
theorem kernelComparisonCokernelFunctor_map {a b : Arrow C} (s : a ⟶ b) :
    F.kernelComparisonCokernelFunctor.map s =
      cokernel.map (kernelComparison a.hom F) (kernelComparison b.hom F)
        (F.map (kernel.map a.hom b.hom s.left s.right s.w.symm))
        (kernel.map (F.map a.hom) (F.map b.hom) (F.map s.left) (F.map s.right)
          (by rw [← F.map_comp, s.w.symm, F.map_comp]))
        (kernelComparison_comp_kernel_map a.hom F b.hom s.left s.right s.w.symm) := by
  apply (cancel_epi (F.mappedKernelHomologyIso a.hom).hom).1
  change (F.mappedKernelHomologyIso a.hom).hom ≫
      ((F.mappedKernelHomologyIso a.hom).inv ≫ F.mappedKernelHomologyFunctor.map s ≫
        (F.mappedKernelHomologyIso b.hom).hom) = _
  rw [Iso.hom_inv_id_assoc]
  exact F.mappedKernelHomologyIso_naturality a.hom b.hom s.left s.right s.w.symm

/-- The original quotient projection followed by the functor map is the mapped kernel square. -/
@[reassoc]
theorem kernelComparisonCokernelFunctor_map_π {a b : Arrow C} (s : a ⟶ b) :
    cokernel.π (kernelComparison a.hom F) ≫ F.kernelComparisonCokernelFunctor.map s =
      kernel.map (F.map a.hom) (F.map b.hom) (F.map s.left) (F.map s.right)
          (by rw [← F.map_comp, s.w.symm, F.map_comp]) ≫
        cokernel.π (kernelComparison b.hom F) := by
  rw [F.kernelComparisonCokernelFunctor_map]
  simp only [cokernel.map, cokernel.π_desc]

end CategoryTheory.Functor
