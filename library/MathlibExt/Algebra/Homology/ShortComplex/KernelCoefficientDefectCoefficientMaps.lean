/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectRows

/-!
# Natural coefficient maps with an invertible source component

Let σ : F ⟶ G be a natural transformation of additive functors C ⥤ D and fix P.
Only σ_P is assumed invertible. On intermediate kernel Hom groups, the map is
b ↦ σ_P⁻¹ ⋆ b ⋆ σ_ker(g). On compared kernel Hom groups it is
k ↦ σ_P⁻¹ ⋆ k ⋆ ker(σ). The native kernel-comparison square and σ's original
naturality show that these maps carry both source images and comparison images
to the corresponding G-images. They therefore induce a morphism of the three
obstruction quotients. No other component of σ is required to be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [HasKernel (F.map S.g)] [HasKernel (G.map S.g)]
  (σ : F ⟶ G) [IsIso (σ.app P)]

/-- The natural coefficient square induces the native map ker F(g) → ker G(g). -/
abbrev coefficientKernelMap : kernel (F.map S.g) ⟶ kernel (G.map S.g) :=
  kernel.map (F.map S.g) (G.map S.g) (σ.app S.X₂) (σ.app S.X₃) (σ.naturality S.g)

/-- The original and compared kernel coefficients commute:
σ_ker(g) ⋆ κ_G = κ_F ⋆ ker(σ). -/
theorem kernelComparison_coefficient_square :
    σ.app (kernel S.g) ≫ kernelComparison S.g G =
      kernelComparison S.g F ≫ coefficientKernelMap (S := S) F G σ := by
  apply (cancel_mono (kernel.ι (G.map S.g))).1
  dsimp only [coefficientKernelMap, kernel.map]
  rw [Category.assoc, kernelComparison_comp_ι, Category.assoc, kernel.lift_ι,
    ← Category.assoc, kernelComparison_comp_ι]
  exact (σ.naturality (kernel.ι S.g)).symm

/-- With invertible σ_P, coefficient transport on the intermediate Hom group is
b ↦ σ_P⁻¹ ⋆ b ⋆ σ_ker(g). -/
def intermediateCoefficientMap :
    (F.obj P ⟶ F.obj (kernel S.g)) →+ (G.obj P ⟶ G.obj (kernel S.g)) :=
  (Preadditive.rightComp (G.obj P) (σ.app (kernel S.g))).comp
    (Preadditive.leftComp (F.obj (kernel S.g)) (inv (σ.app P)))

/-- Coefficient transport on the compared Hom group uses the native ker(σ). -/
def comparedCoefficientMap :
    (F.obj P ⟶ kernel (F.map S.g)) →+ (G.obj P ⟶ kernel (G.map S.g)) :=
  (Preadditive.rightComp (G.obj P) (coefficientKernelMap (S := S) F G σ)).comp
    (Preadditive.leftComp (kernel (F.map S.g)) (inv (σ.app P)))

/-- The intermediate coefficient map has its specified conjugation formula. -/
@[simp]
theorem intermediateCoefficientMap_apply (b : F.obj P ⟶ F.obj (kernel S.g)) :
    intermediateCoefficientMap (S := S) P F G σ b =
      (inv (σ.app P) ≫ b) ≫ σ.app (kernel S.g) := by
  rfl

/-- The compared coefficient map has its specified kernel-transport formula. -/
@[simp]
theorem comparedCoefficientMap_apply (k : F.obj P ⟶ kernel (F.map S.g)) :
    comparedCoefficientMap (S := S) P F G σ k =
      (inv (σ.app P) ≫ k) ≫ coefficientKernelMap (S := S) F G σ := by
  rfl

/-- An original kernel morphism k retains its coefficient image under transport. -/
@[simp]
theorem intermediateCoefficientMap_original (k : P ⟶ kernel S.g) :
    intermediateCoefficientMap (S := S) P F G σ (F.map k) = G.map k := by
  rw [intermediateCoefficientMap_apply, Category.assoc, σ.naturality,
    ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- The coefficient maps commute with postcomposition by the actual kernel comparisons. -/
theorem comparedCoefficientMap_postcomp (b : F.obj P ⟶ F.obj (kernel S.g)) :
    comparedCoefficientMap (S := S) P F G σ (b ≫ kernelComparison S.g F) =
      intermediateCoefficientMap (S := S) P F G σ b ≫ kernelComparison S.g G := by
  rw [comparedCoefficientMap_apply, intermediateCoefficientMap_apply]
  simp only [Category.assoc]
  rw [← kernelComparison_coefficient_square]

/-- The transported compared coefficient action is the G-action on the same original k. -/
@[simp]
theorem comparedCoefficientMap_original (k : P ⟶ kernel S.g) :
    comparedCoefficientMap (S := S) P F G σ
        (kernelFiberCoefficientHomMap (S := S) P F k) =
      kernelFiberCoefficientHomMap (S := S) P G k := by
  change comparedCoefficientMap (S := S) P F G σ (F.map k ≫ kernelComparison S.g F) =
    G.map k ≫ kernelComparison S.g G
  rw [comparedCoefficientMap_postcomp, intermediateCoefficientMap_original]

/-- Natural coefficient transport preserves source images and their quotient. -/
def sourceDefectCoefficientMap :
    sourceDefect (S := S) P F →+ sourceDefect (S := S) P G :=
  QuotientAddGroup.map (sourceImage (S := S) P F) (sourceImage (S := S) P G)
    (intermediateCoefficientMap (S := S) P F G σ) (by
      rintro b ⟨k, rfl⟩
      exact ⟨k, (intermediateCoefficientMap_original (S := S) P F G σ k).symm⟩)

/-- Natural coefficient transport preserves the compared original image quotient. -/
def coefficientDefectCoefficientMap :
    ((F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) →+
    ((G.obj P ⟶ kernel (G.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P G).range) :=
  QuotientAddGroup.map (kernelFiberCoefficientHomMap (S := S) P F).range
    (kernelFiberCoefficientHomMap (S := S) P G).range
    (comparedCoefficientMap (S := S) P F G σ) (by
      rintro b ⟨k, rfl⟩
      exact ⟨k, (comparedCoefficientMap_original (S := S) P F G σ k).symm⟩)

/-- Natural coefficient transport preserves comparison images and their quotient. -/
def comparisonDefectCoefficientMap :
    comparisonDefect (S := S) P F →+ comparisonDefect (S := S) P G :=
  QuotientAddGroup.map
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range
    (Preadditive.rightComp (G.obj P) (kernelComparison S.g G)).range
    (comparedCoefficientMap (S := S) P F G σ) (by
      rintro k ⟨b, rfl⟩
      exact ⟨intermediateCoefficientMap (S := S) P F G σ b,
        (comparedCoefficientMap_postcomp (S := S) P F G σ b).symm⟩)

/-- The source quotient transports each representative by its intermediate coefficient map. -/
@[simp]
theorem sourceDefectCoefficientMap_mk (b : F.obj P ⟶ F.obj (kernel S.g)) :
    sourceDefectCoefficientMap (S := S) P F G σ (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (intermediateCoefficientMap (S := S) P F G σ b) := by
  rfl

/-- The combined quotient transports each representative by its compared coefficient map. -/
@[simp]
theorem coefficientDefectCoefficientMap_mk (k : F.obj P ⟶ kernel (F.map S.g)) :
    coefficientDefectCoefficientMap (S := S) P F G σ (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk (comparedCoefficientMap (S := S) P F G σ k) := by
  rfl

/-- The comparison quotient transports each representative by the same compared map. -/
@[simp]
theorem comparisonDefectCoefficientMap_mk (k : F.obj P ⟶ kernel (F.map S.g)) :
    comparisonDefectCoefficientMap (S := S) P F G σ (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk (comparedCoefficientMap (S := S) P F G σ k) := by
  rfl

/-- The source-to-combined quotient square is natural under σ with only σ_P invertible. -/
theorem sourceDefectMap_coefficient (x : sourceDefect (S := S) P F) :
    coefficientDefectCoefficientMap (S := S) P F G σ (sourceDefectMap (S := S) P F x) =
      sourceDefectMap (S := S) P G (sourceDefectCoefficientMap (S := S) P F G σ x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro b
  rw [sourceDefectMap_mk, coefficientDefectCoefficientMap_mk,
    sourceDefectCoefficientMap_mk, sourceDefectMap_mk, comparedCoefficientMap_postcomp]

/-- The combined-to-comparison quotient square is natural under the same σ. -/
theorem comparisonDefectMap_coefficient
    (x : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    comparisonDefectCoefficientMap (S := S) P F G σ
        (comparisonDefectMap (S := S) P F x) =
      comparisonDefectMap (S := S) P G (coefficientDefectCoefficientMap (S := S) P F G σ x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rfl

end CategoryTheory.ShortComplex.KernelCoefficientDefects
