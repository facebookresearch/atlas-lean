/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectCoefficientMaps

/-!
# Identity and composition of natural coefficient transport

For additive functors F,G,J and natural transformations σ : F → G, τ : G → J,
assume only the components σ_P and τ_P at the original source object invertible.
The intermediate and compared kernel Hom maps preserve identity coefficients and
compose in the actual natural-transformation order. Passing to the three defect
quotients retains these identities. The inverse source component of σ ⋆ τ is
τ_P⁻¹ ⋆ σ_P⁻¹; the target kernel map is the native composite kernel map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F G J : C ⥤ D) [F.Additive] [G.Additive] [J.Additive]
  [HasKernel (F.map S.g)] [HasKernel (G.map S.g)] [HasKernel (J.map S.g)]

/-- The native kernel map of an identity natural coefficient is the identity. -/
@[simp]
theorem coefficientKernelMap_id :
    coefficientKernelMap (S := S) F F (𝟙 F) = 𝟙 (kernel (F.map S.g)) := by
  apply (cancel_mono (kernel.ι (F.map S.g))).1
  simp [coefficientKernelMap, kernel.map]

/-- Two natural coefficient kernel maps compose as the map of σ ⋆ τ. -/
theorem coefficientKernelMap_comp (σ : F ⟶ G) (τ : G ⟶ J) :
    coefficientKernelMap (S := S) F G σ ≫ coefficientKernelMap (S := S) G J τ =
      coefficientKernelMap (S := S) F J (σ ≫ τ) := by
  apply (cancel_mono (kernel.ι (J.map S.g))).1
  simp [coefficientKernelMap, kernel.map, Category.assoc]

/-- Identity coefficient transport fixes every intermediate morphism b. -/
@[simp]
theorem intermediateCoefficientMap_id (b : F.obj P ⟶ F.obj (kernel S.g)) :
    intermediateCoefficientMap (S := S) P F F (𝟙 F) b = b := by
  rw [intermediateCoefficientMap_apply]
  change (inv (𝟙 (F.obj P)) ≫ b) ≫ 𝟙 (F.obj (kernel S.g)) = b
  simp

/-- Identity coefficient transport fixes every compared kernel morphism k. -/
@[simp]
theorem comparedCoefficientMap_id (k : F.obj P ⟶ kernel (F.map S.g)) :
    comparedCoefficientMap (S := S) P F F (𝟙 F) k = k := by
  rw [comparedCoefficientMap_apply, coefficientKernelMap_id]
  change (inv (𝟙 (F.obj P)) ≫ k) ≫ 𝟙 (kernel (F.map S.g)) = k
  simp

/-- With σ_P and τ_P invertible, intermediate transport composes in coefficient order. -/
theorem intermediateCoefficientMap_comp (σ : F ⟶ G) (τ : G ⟶ J)
    [IsIso (σ.app P)] [IsIso (τ.app P)]
    (b : F.obj P ⟶ F.obj (kernel S.g)) :
    intermediateCoefficientMap (S := S) P G J τ
        (intermediateCoefficientMap (S := S) P F G σ b) =
      intermediateCoefficientMap (S := S) P F J (σ ≫ τ) b := by
  rw [intermediateCoefficientMap_apply, intermediateCoefficientMap_apply,
    intermediateCoefficientMap_apply]
  simp only [NatTrans.comp_app, IsIso.inv_comp, Category.assoc]

/-- With the same source-component hypotheses, compared kernel transport also composes. -/
theorem comparedCoefficientMap_comp (σ : F ⟶ G) (τ : G ⟶ J)
    [IsIso (σ.app P)] [IsIso (τ.app P)]
    (k : F.obj P ⟶ kernel (F.map S.g)) :
    comparedCoefficientMap (S := S) P G J τ
        (comparedCoefficientMap (S := S) P F G σ k) =
      comparedCoefficientMap (S := S) P F J (σ ≫ τ) k := by
  rw [comparedCoefficientMap_apply, comparedCoefficientMap_apply,
    comparedCoefficientMap_apply]
  simp only [NatTrans.comp_app, IsIso.inv_comp, Category.assoc]
  rw [← coefficientKernelMap_comp]
  simp only [Category.assoc]

/-- The identity natural coefficient fixes every source-defect class. -/
@[simp]
theorem sourceDefectCoefficientMap_id (x : sourceDefect (S := S) P F) :
    sourceDefectCoefficientMap (S := S) P F F (𝟙 F) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro b
  rw [sourceDefectCoefficientMap_mk, intermediateCoefficientMap_id]

/-- The identity natural coefficient fixes every combined coefficient class. -/
@[simp]
theorem coefficientDefectCoefficientMap_id
    (x : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    coefficientDefectCoefficientMap (S := S) P F F (𝟙 F) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rw [coefficientDefectCoefficientMap_mk, comparedCoefficientMap_id]

/-- The identity natural coefficient fixes every comparison-defect class. -/
@[simp]
theorem comparisonDefectCoefficientMap_id (x : comparisonDefect (S := S) P F) :
    comparisonDefectCoefficientMap (S := S) P F F (𝟙 F) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rw [comparisonDefectCoefficientMap_mk, comparedCoefficientMap_id]

/-- Natural coefficient composition is retained by the source-defect quotient. -/
theorem sourceDefectCoefficientMap_comp (σ : F ⟶ G) (τ : G ⟶ J)
    [IsIso (σ.app P)] [IsIso (τ.app P)] (x : sourceDefect (S := S) P F) :
    sourceDefectCoefficientMap (S := S) P G J τ
        (sourceDefectCoefficientMap (S := S) P F G σ x) =
      sourceDefectCoefficientMap (S := S) P F J (σ ≫ τ) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro b
  rw [sourceDefectCoefficientMap_mk, sourceDefectCoefficientMap_mk,
    sourceDefectCoefficientMap_mk, intermediateCoefficientMap_comp]

/-- Natural coefficient composition is retained by the combined quotient. -/
theorem coefficientDefectCoefficientMap_comp (σ : F ⟶ G) (τ : G ⟶ J)
    [IsIso (σ.app P)] [IsIso (τ.app P)]
    (x : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    coefficientDefectCoefficientMap (S := S) P G J τ
        (coefficientDefectCoefficientMap (S := S) P F G σ x) =
      coefficientDefectCoefficientMap (S := S) P F J (σ ≫ τ) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rw [coefficientDefectCoefficientMap_mk, coefficientDefectCoefficientMap_mk,
    coefficientDefectCoefficientMap_mk, comparedCoefficientMap_comp]

/-- Natural coefficient composition is retained by the comparison quotient. -/
theorem comparisonDefectCoefficientMap_comp (σ : F ⟶ G) (τ : G ⟶ J)
    [IsIso (σ.app P)] [IsIso (τ.app P)] (x : comparisonDefect (S := S) P F) :
    comparisonDefectCoefficientMap (S := S) P G J τ
        (comparisonDefectCoefficientMap (S := S) P F G σ x) =
      comparisonDefectCoefficientMap (S := S) P F J (σ ≫ τ) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rw [comparisonDefectCoefficientMap_mk, comparisonDefectCoefficientMap_mk,
    comparisonDefectCoefficientMap_mk, comparedCoefficientMap_comp]

end CategoryTheory.ShortComplex.KernelCoefficientDefects
