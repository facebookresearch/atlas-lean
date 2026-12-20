/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MappedKernelCoefficientNaturality
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Composition of kernel-comparison errors

The kernel comparison for a composite coefficient functor factors through
the two original comparisons. If the second functor preserves the cokernel
of the first comparison, the native cokernel-composition sequence gives
an exact sequence from its image of the first error to the composite error
and then to the second error. The last map is epic; no monicity of the
first error map is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (G : D ⥤ E) [G.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [HasKernel f]
  [PreservesColimit (parallelPair (kernelComparison f F) 0) G]

local notation "a" => G.map (kernelComparison f F)
local notation "b" => kernelComparison (F.map f) G
local notation "midIso" => cokernelIsoOfEq (kernelComparison_comp_functors f F G)

/-- The two comparison errors form the native cokernel-composition short complex. -/
def kernelComparisonErrorComposition : ShortComplex E where
  X₁ := G.obj (cokernel (kernelComparison f F))
  X₂ := cokernel (kernelComparison f (F ⋙ G))
  X₃ := cokernel b
  f := (PreservesCokernel.iso G (kernelComparison f F)).hom ≫
    cokernel.map a (a ≫ b) (𝟙 _) b (by simp) ≫ midIso.inv
  g := midIso.hom ≫ cokernel.map (a ≫ b) b a (𝟙 _) (by simp)
  zero := by
    let p := cokernel.map a (a ≫ b) (𝟙 _) b (by simp)
    let q := cokernel.map (a ≫ b) b a (𝟙 _) (by simp)
    have hp : cokernel.π a ≫ p = b ≫ cokernel.π (a ≫ b) := by
      simp only [p, cokernel.map, cokernel.π_desc]
    have hq : cokernel.π (a ≫ b) ≫ q = cokernel.π b := by
      simp only [q, cokernel.map, cokernel.π_desc, Category.id_comp]
    have hpq : p ≫ q = 0 := by
      apply (cancel_epi (cokernel.π a)).1
      rw [← Category.assoc, hp, Category.assoc, hq, cokernel.condition, comp_zero]
    change ((PreservesCokernel.iso G (kernelComparison f F)).hom ≫ p ≫ midIso.inv) ≫
      (midIso.hom ≫ q) = 0
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hpq, comp_zero]

/-- The comparison-error sequence is exact at the composite error. -/
theorem kernelComparisonErrorComposition_exact :
    (F.kernelComparisonErrorComposition G f).Exact := by
  let h := kernelCokernelCompSequence_exact a b
  let T := h.sc' 3 4 5
  let e : F.kernelComparisonErrorComposition G f ≅ T :=
    ShortComplex.isoMk (PreservesCokernel.iso G (kernelComparison f F)) midIso (Iso.refl _)
      (by
        change (PreservesCokernel.iso G (kernelComparison f F)).hom ≫
          cokernel.map a (a ≫ b) (𝟙 _) b (by simp) =
          ((PreservesCokernel.iso G (kernelComparison f F)).hom ≫
            cokernel.map a (a ≫ b) (𝟙 _) b (by simp) ≫ midIso.inv) ≫ midIso.hom
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (by
        change midIso.hom ≫ cokernel.map (a ≫ b) b a (𝟙 _) (by simp) =
          (midIso.hom ≫ cokernel.map (a ≫ b) b a (𝟙 _) (by simp)) ≫ 𝟙 _
        rw [Category.comp_id])
  exact ShortComplex.exact_of_iso e.symm (h.exact' 3 4 5)

/-- The final comparison-error map is an epimorphism. -/
theorem kernelComparisonErrorComposition_epi_g :
    Epi (F.kernelComparisonErrorComposition G f).g := by
  let q := cokernel.map (a ≫ b) b a (𝟙 _) (by simp)
  haveI : Epi q := by
    change Epi ((kernelCokernelCompSequence a b).map' 4 5)
    infer_instance
  change Epi (midIso.hom ≫ q)
  infer_instance

/-- The first map sends the image of the first quotient projection to the second comparison. -/
@[reassoc]
theorem kernelComparisonErrorComposition_f_π :
    G.map (cokernel.π (kernelComparison f F)) ≫ (F.kernelComparisonErrorComposition G f).f =
      b ≫ cokernel.π (kernelComparison f (F ⋙ G)) := by
  let p := cokernel.map a (a ≫ b) (𝟙 _) b (by simp)
  have hp : cokernel.π a ≫ p = b ≫ cokernel.π (a ≫ b) := by
    simp only [p, cokernel.map, cokernel.π_desc]
  change G.map (cokernel.π (kernelComparison f F)) ≫
    ((PreservesCokernel.iso G (kernelComparison f F)).hom ≫ p ≫ midIso.inv) = _
  calc
    G.map (cokernel.π (kernelComparison f F)) ≫
        ((PreservesCokernel.iso G (kernelComparison f F)).hom ≫ p ≫ midIso.inv) =
        (cokernel.π a ≫ p) ≫ midIso.inv := by
      rw [← Category.assoc, PreservesCokernel.π_iso_hom, ← Category.assoc]
    _ = (b ≫ cokernel.π (a ≫ b)) ≫ midIso.inv := by rw [hp]
    _ = b ≫ cokernel.π (kernelComparison f (F ⋙ G)) := by
      rw [Category.assoc, π_comp_cokernelIsoOfEq_inv]

/-- The last map carries the composite-error projection to the second-error projection. -/
@[reassoc]
theorem kernelComparisonErrorComposition_g_π :
    cokernel.π (kernelComparison f (F ⋙ G)) ≫
        (F.kernelComparisonErrorComposition G f).g = cokernel.π b := by
  change cokernel.π (kernelComparison f (F ⋙ G)) ≫
    (midIso.hom ≫ cokernel.map (a ≫ b) b a (𝟙 _) (by simp)) = _
  rw [← Category.assoc, π_comp_cokernelIsoOfEq_hom]
  simp only [cokernel.map, cokernel.π_desc, Category.id_comp]

/-- Vanishing of both original errors forces vanishing of the composite comparison error. -/
theorem isZero_composite_kernelComparison_cokernel
    (hF : IsZero (cokernel (kernelComparison f F)))
    (hG : IsZero (cokernel (kernelComparison (F.map f) G))) :
    IsZero (cokernel (kernelComparison f (F ⋙ G))) :=
  (F.kernelComparisonErrorComposition_exact G f).isZero_of_both_isZero
    (G.map_isZero hF) hG

end CategoryTheory.Functor
