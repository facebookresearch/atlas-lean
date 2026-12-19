/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectCoefficientIsomorphisms

/-!
# Vanishing and nonvanishing of opposite defects under coefficient retracts

For actual coefficient maps i:F→G,r:G→F with i;r=id_F, the maps on
coker(kernelComparison) and ker(cokernelComparison) form retracts. A zero
G-defect therefore forces its F-defect to be zero; contraposition preserves
nonvanishing. An actual coefficient isomorphism gives equivalence in both
directions, with no assumed exactness or defect-model outcome.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y)

/-- **A zero G kernel-comparison cokernel forces the F defect to vanish through a retract.**
For actual i:F→G,r:G→F with i;r=id_F and original f, the induced defect
split equation forces id on cokerκker,F to be zero if cokerκker,G is a
zero object. Native IsZero supplies the conclusion on the actual quotient.

Source: derived here.
-/
theorem kernelComparisonCokernel_isZero_of_coefficient_retract
    (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)]
    (hG : IsZero (cokernel (kernelComparison f G))) :
    IsZero (cokernel (kernelComparison f F)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← kernelComparisonCokernelCoefficientMap_retract F G f i r hir,
    hG.eq_zero_of_tgt (kernelComparisonCokernelCoefficientMap F G i f), zero_comp]

/-- **A zero G cokernel-comparison kernel forces the F defect to vanish through a retract.**
For actual i,r with i;r=id_F and original f, the induced opposite-defect
split equation forces id on kerκcoker,F to be zero if kerκcoker,G is
zero. The conclusion needs no preservation-of-cokernel hypothesis.

Source: derived here.
-/
theorem cokernelComparisonKernel_isZero_of_coefficient_retract
    (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)]
    (hG : IsZero (kernel (cokernelComparison f G))) :
    IsZero (kernel (cokernelComparison f F)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← cokernelComparisonKernelCoefficientMap_retract F G f i r hir,
    hG.eq_zero_of_tgt (cokernelComparisonKernelCoefficientMap F G i f), zero_comp]

/-- **Actual coefficient retracts retain nonvanishing of the kernel-comparison cokernel.**
For i;r=id_F and original f, a nonzero cokerκker,F cannot map as a
retract into a zero cokerκker,G. This is the contrapositive of earned
vanishing descent and retains the actual opposite defect quotient.

Source: derived here.
-/
theorem kernelComparisonCokernel_not_isZero_of_coefficient_retract
    (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)]
    (hF : ¬ IsZero (cokernel (kernelComparison f F))) :
    ¬ IsZero (cokernel (kernelComparison f G)) := by
  intro hG
  exact hF (kernelComparisonCokernel_isZero_of_coefficient_retract F G f i r hir hG)

/-- **Actual coefficient isomorphisms preserve and reflect the opposite kernel-comparison defect.**
For e:F≅G and original f, its inverse/forward pairs are structural
coefficient retracts. Applying vanishing descent in both directions yields
IsZero cokerκker,F iff IsZero cokerκker,G without an expected quotient chart.

Source: derived here.
-/
theorem kernelComparisonCokernel_isZero_iff_of_coefficient_iso
    (e : F ≅ G)
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    IsZero (cokernel (kernelComparison f F)) ↔ IsZero (cokernel (kernelComparison f G)) := by
  constructor
  · exact kernelComparisonCokernel_isZero_of_coefficient_retract G F f e.inv e.hom
      e.inv_hom_id
  · exact kernelComparisonCokernel_isZero_of_coefficient_retract F G f e.hom e.inv
      e.hom_inv_id

end CategoryTheory.Limits
