/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberCoefficients

/-!
# Local coefficient lifting in kernel endpoint fibers

An additive coefficient functor acts on a kernel-Hom map by mapping it
and then composing with the native kernel comparison. If this action
is surjective for the fixed source, a chosen original lift lets every
lift in the image endpoint fiber be lifted. If the same action is
injective, equality of image lifts reflects equality of original lifts.
These are Hom conditions on the displayed kernel map, not global
preservation or full-faithfulness assumptions.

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
  (H : C ⥤ D) [H.Additive] [HasKernel (H.map S.g)]

/-- Injectivity of the compared kernel-Hom action reflects equality of endpoint lifts.

\((k\mapsto H(k)\star\kappa_H)\text{ injective}\Longrightarrow H_*\text{ injective}\).

Source: derived here. -/
theorem kernelFiberMap_injective_of_kernel_hom
    (h : Function.Injective
      (fun k : P ⟶ kernel S.g => H.map k ≫ kernelComparison S.g H))
    (y : P ⟶ S.X₃) : Function.Injective (endpointFiberMap H (y := y)) := by
  intro x z hxz
  apply (kernelFiberDifference_eq_zero_iff x z).mp
  apply h
  have hh := (kernelFiberMap_eq_iff_comparison_zero H x z).mp hxz
  simpa only [H.map_zero, zero_comp] using hh

/-- Surjectivity of the compared kernel-Hom action lifts the target fiber from a chosen base.

\((k\mapsto H(k)\star\kappa_H)\text{ surjective},\ b\in\operatorname{Fiber}_S(P,y)
\Longrightarrow H_*\text{ surjective on that fiber}\).

Source: derived here. -/
theorem kernelFiberMap_surjective_of_kernel_hom
    (h : Function.Surjective
      (fun k : P ⟶ kernel S.g => H.map k ≫ kernelComparison S.g H))
    {y : P ⟶ S.X₃} (b : S.endpointFiber y) :
    Function.Surjective (endpointFiberMap H (y := y)) := by
  intro z
  obtain ⟨k, hk⟩ := h (kernelFiberDifference z (endpointFiberMap H b))
  refine ⟨kernelFiberTranslate k b, ?_⟩
  rw [kernelFiberTranslate_map_comparison, hk]
  exact kernelFiberTranslate_difference z (endpointFiberMap H b)

/-- Bijectivity of the compared kernel-Hom action gives a bijection of the chosen endpoint fiber.

\((k\mapsto H(k)\star\kappa_H)\text{ bijective},\ b\in\operatorname{Fiber}_S(P,y)
\Longrightarrow H_*\text{ bijective}\).

Source: derived here. -/
theorem kernelFiberMap_bijective_of_kernel_hom
    (h : Function.Bijective
      (fun k : P ⟶ kernel S.g => H.map k ≫ kernelComparison S.g H))
    {y : P ⟶ S.X₃} (b : S.endpointFiber y) :
    Function.Bijective (endpointFiberMap H (y := y)) := by
  exact ⟨kernelFiberMap_injective_of_kernel_hom H h.1 y,
    kernelFiberMap_surjective_of_kernel_hom H h.2 b⟩

/-- A nonzero kernel-Hom map killed by the compared coefficient action creates distinct
original lifts with identical coefficient images.

\(k\ne0,\ H(k)\star\kappa_H=0\Longrightarrow H_*(T_k(b))=H_*(b),\ T_k(b)\ne b\).

Source: derived here. -/
theorem kernelFiberMap_loses_nonzero_difference (k : P ⟶ kernel S.g) (hk : k ≠ 0)
    (hH : H.map k ≫ kernelComparison S.g H = 0)
    {y : P ⟶ S.X₃} (b : S.endpointFiber y) :
    endpointFiberMap H (kernelFiberTranslate k b) = endpointFiberMap H b ∧
      kernelFiberTranslate k b ≠ b := by
  constructor
  · apply (kernelFiberMap_eq_iff_comparison_zero H _ _).mpr
    rw [kernelFiberDifference_translate]
    exact hH
  · intro h
    have hh := (kernelFiberDifference_eq_zero_iff _ _).mpr h
    rw [kernelFiberDifference_translate] at hh
    exact hk hh

end CategoryTheory.ShortComplex
