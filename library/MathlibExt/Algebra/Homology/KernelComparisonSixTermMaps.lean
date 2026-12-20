/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonErrorComposition

/-!
# Kernel maps and the signed comparison connecting morphism

For additive functors `F` and `G`, put `a = G.map (kernelComparison f F)` and
`b = kernelComparison (F.map f) G`. Their composite is the kernel comparison for `F ⋙ G`.
The first two kernel maps and the signed connecting map are defined without a preservation
assumption. Preservation of the cokernel of the first comparison is used in the six-term chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  {X Y : C} (f : X ⟶ Y)

local notation "κ" => kernelComparison f F
local notation "a" => G.map κ
local notation "b" => kernelComparison (F.map f) G
local notation "c" => kernelComparison f (F ⋙ G)

/-- The kernel of the mapped first comparison maps into the kernel of the composite comparison. -/
def kernelComparisonLeftKernelMap : kernel a ⟶ kernel c :=
  kernel.map a c (𝟙 _) b (by
    rw [Category.id_comp]
    exact (kernelComparison_comp_functors f F G).symm)

/-- The composite comparison kernel maps to the kernel of the second comparison. -/
def kernelComparisonRightKernelMap : kernel c ⟶ kernel b :=
  kernel.map c b a (𝟙 _) (by
    rw [Category.comp_id]
    exact kernelComparison_comp_functors f F G)

/-- The connecting morphism has the sign of the native kernel-cokernel composition sequence. -/
def kernelComparisonConnectingMap : kernel b ⟶ G.obj (cokernel κ) :=
  -kernel.ι b ≫ G.map (cokernel.π κ)

/-- Inclusion after the left kernel map is the original kernel inclusion. -/
@[reassoc]
theorem kernelComparisonLeftKernelMap_ι :
    F.kernelComparisonLeftKernelMap G f ≫ kernel.ι c = kernel.ι a := by
  simp only [kernelComparisonLeftKernelMap, kernel.map, kernel.lift_ι, Category.comp_id]

/-- Inclusion after the right kernel map is the composite kernel inclusion followed by `a`. -/
@[reassoc]
theorem kernelComparisonRightKernelMap_ι :
    F.kernelComparisonRightKernelMap G f ≫ kernel.ι b = kernel.ι c ≫ a := by
  simp only [kernelComparisonRightKernelMap, kernel.map, kernel.lift_ι]

/-- The first kernel map is monic, without requiring either comparison to be monic. -/
instance kernelComparisonLeftKernelMap_mono : Mono (F.kernelComparisonLeftKernelMap G f) := by
  dsimp [kernelComparisonLeftKernelMap, kernel.map]
  infer_instance

/-- The first two kernel maps have zero composite. -/
theorem kernelComparisonLeftKernelMap_comp_right :
    F.kernelComparisonLeftKernelMap G f ≫ F.kernelComparisonRightKernelMap G f = 0 := by
  apply (cancel_mono (kernel.ι b)).1
  rw [Category.assoc, F.kernelComparisonRightKernelMap_ι, ← Category.assoc,
    F.kernelComparisonLeftKernelMap_ι]
  simp only [kernel.condition, zero_comp]

/-- The right kernel map followed by the signed connecting morphism is zero. -/
theorem kernelComparisonRightKernelMap_comp_connecting :
    F.kernelComparisonRightKernelMap G f ≫ F.kernelComparisonConnectingMap G f = 0 := by
  rw [kernelComparisonConnectingMap, ← Category.assoc, Preadditive.comp_neg,
    F.kernelComparisonRightKernelMap_ι, Preadditive.neg_comp, Category.assoc,
    ← G.map_comp, cokernel.condition, G.map_zero]
  simp only [comp_zero, neg_zero]

variable [PreservesColimit (parallelPair κ 0) G]

/-- The native connecting morphism followed by the preservation chart is the signed readout. -/
theorem kernelComparisonConnectingMap_native :
    kernelCokernelCompSequence.δ a b ≫ (PreservesCokernel.iso G κ).inv =
      F.kernelComparisonConnectingMap G f := by
  rw [kernelCokernelCompSequence.δ_fac, Category.assoc, PreservesCokernel.iso_inv,
    π_comp_cokernelComparison]
  rfl

/-- The connecting morphism followed by the first comparison-cokernel map is zero. -/
theorem kernelComparisonConnectingMap_comp_cokernel :
    F.kernelComparisonConnectingMap G f ≫ (F.kernelComparisonErrorComposition G f).f = 0 := by
  rw [kernelComparisonConnectingMap, Category.assoc,
    F.kernelComparisonErrorComposition_f_π, ← Category.assoc, Preadditive.neg_comp]
  simp only [kernel.condition, neg_zero, zero_comp]

end CategoryTheory.Functor
