/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberCoefficientLifts

/-!
# Sharp coefficient criteria on nonempty endpoint fibers

For an additive functor `H`, the image of a kernel-Hom map is
`H.map k ≫ kernelComparison S.g H`. Choosing a lift in the source
fiber makes injectivity and surjectivity of the coefficient fiber map
equivalent to those properties of this compared Hom action. The
comparison itself need not be invertible or monic.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] {P : C}
  (H : C ⥤ D) [H.Additive] [HasKernel (H.map S.g)] {y : P ⟶ S.X₃}

/-- Injectivity of the coefficient fiber map is exactly injectivity of the compared kernel-Hom
action.

\(H_*\text{ injective}\Longleftrightarrow(k\mapsto H(k)\star\kappa_H)\text{ injective}\).

Source: derived here. -/
theorem kernelFiberMap_injective_iff_kernel_hom (b : S.endpointFiber y) :
    Function.Injective (endpointFiberMap H (y := y)) ↔
      Function.Injective (fun k : P ⟶ kernel S.g => H.map k ≫ kernelComparison S.g H) := by
  constructor
  · intro h k l hkl
    have hp : endpointFiberMap H (kernelFiberTranslate k b) =
        endpointFiberMap H (kernelFiberTranslate l b) := by
      rw [kernelFiberTranslate_map_comparison, kernelFiberTranslate_map_comparison, hkl]
    have hc := congrArg (fun x : S.endpointFiber y => kernelFiberDifference x b) (h hp)
    simpa only [kernelFiberDifference_translate] using hc
  · intro h
    exact kernelFiberMap_injective_of_kernel_hom H h y

/-- Surjectivity of the coefficient fiber map is exactly surjectivity of the compared kernel-Hom
action.

\(H_*\text{ surjective}\Longleftrightarrow(k\mapsto H(k)\star\kappa_H)\text{ surjective}\).

Source: derived here. -/
theorem kernelFiberMap_surjective_iff_kernel_hom (b : S.endpointFiber y) :
    Function.Surjective (endpointFiberMap H (y := y)) ↔
      Function.Surjective (fun k : P ⟶ kernel S.g => H.map k ≫ kernelComparison S.g H) := by
  constructor
  · intro h k
    obtain ⟨x, hx⟩ := h (kernelFiberTranslate k (endpointFiberMap H b))
    refine ⟨kernelFiberDifference x b, ?_⟩
    have hc := kernelFiberDifference_map_comparison H x b
    rw [hx, kernelFiberDifference_translate] at hc
    exact hc
  · intro h
    exact kernelFiberMap_surjective_of_kernel_hom H h b

/-- Bijectivity is equivalent to bijectivity of the compared kernel-Hom action.

\(H_*\text{ bijective}\Longleftrightarrow(k\mapsto H(k)\star\kappa_H)\text{ bijective}\).

Source: derived here. -/
theorem kernelFiberMap_bijective_iff_kernel_hom (b : S.endpointFiber y) :
    Function.Bijective (endpointFiberMap H (y := y)) ↔
      Function.Bijective (fun k : P ⟶ kernel S.g => H.map k ≫ kernelComparison S.g H) :=
  and_congr (kernelFiberMap_injective_iff_kernel_hom H b)
    (kernelFiberMap_surjective_iff_kernel_hom H b)

end CategoryTheory.ShortComplex
