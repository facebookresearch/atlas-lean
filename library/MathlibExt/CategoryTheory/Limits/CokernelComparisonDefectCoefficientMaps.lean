/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.KernelComparisonDefectCoefficientMaps
public import MathlibExt.CategoryTheory.Limits.CokernelComparisonCoefficientNaturality

/-!
# Actual coefficient naturality on native cokernel-comparison defect cokernels

For zero-preserving F,G:C→D and actual τ:F→G, native cokernel comparison
naturality supplies an actual square between κF,κG. Domain map is native
cokernel.map of τ(X),τ(Y), target map is τ at original coker f. Its native
cokernel.map gives an actual coefficient map between cokerκF,cokerκG, retaining
opposite comparison direction without expected defect models or outcome fields.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

open WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ : F ⟶ G) {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)]
  [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)]

/-- **Actual coefficient naturality gives a native map on cokernel-comparison defect cokernels.**
For τ and f, the original κ square has domain cokernel.map(τX,τY)
and target τ(coker f). Native cokernel.map of that square gives the actual
map cokerκF→cokerκG, preserving original coefficients and without a supplied
expected comparison Iso, defect model or exactness outcome.

Source: derived here.
-/
def cokernelComparisonDefectCoefficientMap :
    cokernel (cokernelComparison f F) ⟶ cokernel (cokernelComparison f G) :=
  cokernel.map (cokernelComparison f F) (cokernelComparison f G)
    (cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f))
    (τ.app (cokernel f)) (cokernelComparison_natTrans F G τ f)

/-- **The actual cokernel-defect coefficient map retains the original projection characteristic.**
For the earned native map, original πκF followed by the coefficient defect
map equals τ(coker f) followed by πκG. Native cokernel descent proves this
actual quotient equation without expected defect readers or coefficient-model maps
assumed as premises.

Source: derived here.
-/
@[reassoc] theorem cokernelComparisonDefectCoefficientMap_π :
    cokernel.π (cokernelComparison f F) ≫ cokernelComparisonDefectCoefficientMap F G τ f =
      τ.app (cokernel f) ≫ cokernel.π (cokernelComparison f G) :=
  cokernel.π_desc _ _ _

/-- **The actual identity coefficient transformation induces the original defect identity map.**
For F,f and τ=id_F, native coefficient cokernel squares and projections
are identities. Epimorphic original πκF cancellation gives the actual cokernel
defect map identity, with no desired defect or model identity supplied as data.

Source: derived here.
-/
theorem cokernelComparisonDefectCoefficientMap_id :
    cokernelComparisonDefectCoefficientMap F F (𝟙 F) f = 𝟙 (cokernel (cokernelComparison f F)) := by
  apply (cancel_epi (cokernel.π (cokernelComparison f F))).mp
  simp only [cokernelComparisonDefectCoefficientMap_π, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

end CategoryTheory.Limits
