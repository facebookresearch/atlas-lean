/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectCoefficient

/-!
# Row and coefficient transport commute on comparison defects

An original row morphism and an arbitrary natural coefficient transformation
give a square of mapped short complexes. Homology of that square supplies the
cokernel-defect relation; ordinary coefficient naturality supplies the kernel
relation. Neither relation assumes preservation of kernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  {S T : ShortComplex C} (τ : F ⟶ G) (φ : S ⟶ T)

/-- The original mapped-row square follows from the three coefficient naturality equations. -/
lemma mappedRowSquare :
    F.mapShortComplex.map φ ≫ T.mapNatTrans τ =
      S.mapNatTrans τ ≫ G.mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · change F.map φ.τ₁ ≫ τ.app T.X₁ = τ.app S.X₁ ≫ G.map φ.τ₁
    exact τ.naturality φ.τ₁
  · change F.map φ.τ₂ ≫ τ.app T.X₂ = τ.app S.X₂ ≫ G.map φ.τ₂
    exact τ.naturality φ.τ₂
  · change F.map φ.τ₃ ≫ τ.app T.X₃ = τ.app S.X₃ ≫ G.map φ.τ₃
    exact τ.naturality φ.τ₃

/-- Homology retains the actual mapped-row square. -/
lemma coefficientHomologySquare :
    homologyMap (F.mapShortComplex.map φ) ≫ homologyMap (T.mapNatTrans τ) =
      homologyMap (S.mapNatTrans τ) ≫ homologyMap (G.mapShortComplex.map φ) := by
  have h := congrArg (fun f => homologyMap f) (mappedRowSquare F G τ φ)
  simpa only [homologyMap_comp] using h

variable [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair S.toCycles 0) G]
  [PreservesColimit (parallelPair T.toCycles 0) F]
  [PreservesColimit (parallelPair T.toCycles 0) G]

/-- Original row transport and coefficient transport commute on kernel defects. -/
@[reassoc]
lemma mapKernel_coefficientKernel :
    mapKernel F φ ≫ coefficientKernel F G T τ =
      coefficientKernel F G S τ ≫ mapKernel G φ := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison T G))).1
  simp only [Category.assoc, mapKernel_ι, mapKernel_ι_assoc,
    coefficientKernel_ι, coefficientKernel_ι_assoc]
  rw [τ.naturality (homologyMap φ)]

/-- The same two original transports commute on cokernel defects. -/
@[reassoc]
lemma mapCokernel_coefficientCokernel :
    mapCokernel F φ ≫ coefficientCokernel F G T τ =
      coefficientCokernel F G S τ ≫ mapCokernel G φ := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  simp only [Category.assoc, π_mapCokernel, π_mapCokernel_assoc,
    π_coefficientCokernel, π_coefficientCokernel_assoc]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ cokernel.π (homologyCokernelComparison T G))
      (coefficientHomologySquare F G τ φ)

end CategoryTheory.ShortComplex.HomologyComparisonDefect
