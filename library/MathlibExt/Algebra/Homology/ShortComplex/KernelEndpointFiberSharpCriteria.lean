/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberLocalCriteria

/-!
# Sharp kernel-Hom criteria for row maps on endpoint fibers

Choose a lift `b` of `y` in a short complex whose last map has a kernel.
The fiber map induced by a row morphism `φ : S ⟶ T` is injective or
surjective exactly when postcomposition by `kernel.map` has that
property on `Hom(P,kernel S.g)`. The source lift is the only
nonemptiness data required; all kernels are the native kernels of the
two displayed last maps.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} [HasKernel S.g] [HasKernel T.g] {P : C}
  (φ : S ⟶ T) {y : P ⟶ S.X₃}

/-- Injectivity on a nonempty endpoint fiber is equivalent to injectivity of the kernel-Hom action.

\(\phi_*\text{ injective}\Longleftrightarrow(k\mapsto k\star\ker(\phi))\text{ injective}\).

Source: derived here. -/
theorem kernelFiberRowMap_injective_iff (b : S.endpointFiber y) :
    Function.Injective (endpointFiberRowMap φ (y := y)) ↔
      Function.Injective
        (fun k : P ⟶ kernel S.g => k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) := by
  constructor
  · intro h k l hkl
    have hpoints : endpointFiberRowMap φ (kernelFiberTranslate k b) =
        endpointFiberRowMap φ (kernelFiberTranslate l b) := by
      rw [kernelFiberTranslate_row, kernelFiberTranslate_row, hkl]
    have hbase := h hpoints
    have hc := congrArg (fun x : S.endpointFiber y => kernelFiberDifference x b) hbase
    simpa only [kernelFiberDifference_translate] using hc
  · intro h
    exact kernelFiberRowMap_injective_of_kernel_hom φ h y

/-- Surjectivity on a nonempty endpoint fiber is equivalent to surjectivity of the kernel-Hom
action.

\(\phi_*\text{ surjective}\Longleftrightarrow(k\mapsto k\star\ker(\phi))\text{ surjective}\).

Source: derived here. -/
theorem kernelFiberRowMap_surjective_iff (b : S.endpointFiber y) :
    Function.Surjective (endpointFiberRowMap φ (y := y)) ↔
      Function.Surjective
        (fun k : P ⟶ kernel S.g => k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) := by
  constructor
  · intro h k
    obtain ⟨x, hx⟩ := h (kernelFiberTranslate k (endpointFiberRowMap φ b))
    refine ⟨kernelFiberDifference x b, ?_⟩
    have hc := kernelFiberDifference_row φ x b
    rw [hx, kernelFiberDifference_translate] at hc
    exact hc.symm
  · intro h
    exact kernelFiberRowMap_surjective_of_kernel_hom φ h b

/-- Bijectivity of a nonempty endpoint-fiber map is equivalent to bijectivity of the kernel-Hom
action.

\(\phi_*\text{ bijective}\Longleftrightarrow(k\mapsto k\star\ker(\phi))\text{ bijective}\).

Source: derived here. -/
theorem kernelFiberRowMap_bijective_iff (b : S.endpointFiber y) :
    Function.Bijective (endpointFiberRowMap φ (y := y)) ↔
      Function.Bijective
        (fun k : P ⟶ kernel S.g => k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) := by
  exact and_congr (kernelFiberRowMap_injective_iff φ b) (kernelFiberRowMap_surjective_iff φ b)

end CategoryTheory.ShortComplex
