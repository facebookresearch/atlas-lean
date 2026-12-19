/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberLaws
public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberMaps

/-!
# Source and row transport of kernel fiber differences

For a fixed endpoint fiber, source precomposition precomposes its
kernel differences. A short-complex morphism `φ : S ⟶ T` maps those
differences through the native map from `kernel S.g` to `kernel T.g`.
The same map sends kernel translations to target translations. All
kernel hypotheses concern the two displayed last maps.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} [HasKernel S.g] [HasKernel T.g] {P Q : C}

/-- Source precomposition takes kernel translations to precomposed kernel translations.

\(u^*(T_k(x))=T_{u\star k}(u^*(x))\).

Source: derived here. -/
theorem kernelFiberTranslate_source (u : Q ⟶ P) (k : P ⟶ kernel S.g)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    endpointFiberPrecompose u (kernelFiberTranslate k x) =
      kernelFiberTranslate (u ≫ k) (endpointFiberPrecompose u x) := by
  apply endpointFiber_ext
  change u ≫ (k ≫ kernel.ι S.g + x.val) = (u ≫ k) ≫ kernel.ι S.g + u ≫ x.val
  rw [Preadditive.comp_add, Category.assoc]

/-- Source precomposition precomposes the kernel difference.

\(d_K(u^*(x),u^*(z))=u\star d_K(x,z)\).

Source: derived here. -/
theorem kernelFiberDifference_source (u : Q ⟶ P) {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    kernelFiberDifference (endpointFiberPrecompose u x) (endpointFiberPrecompose u z) =
      u ≫ kernelFiberDifference x z := by
  apply (cancel_mono (kernel.ι S.g)).mp
  rw [kernelFiberDifference_ι, Category.assoc, kernelFiberDifference_ι]
  change u ≫ x.val - u ≫ z.val = u ≫ (x.val - z.val)
  exact (Preadditive.comp_sub _ _ _).symm

/-- A row morphism carries a kernel translation through its native kernel map.

\(\phi_*(T_k(x))=T_{k\star\ker(\phi)}(\phi_*(x))\).

Source: derived here. -/
theorem kernelFiberTranslate_row (φ : S ⟶ T) (k : P ⟶ kernel S.g)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    endpointFiberRowMap φ (kernelFiberTranslate k x) =
      kernelFiberTranslate (k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)
        (endpointFiberRowMap φ x) := by
  apply endpointFiber_ext
  change (k ≫ kernel.ι S.g + x.val) ≫ φ.τ₂ =
    (k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫ kernel.ι T.g + x.val ≫ φ.τ₂
  rw [Preadditive.add_comp]
  have hk : (k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫ kernel.ι T.g =
      (k ≫ kernel.ι S.g) ≫ φ.τ₂ := by
    rw [Category.assoc, kernel.map, kernel.lift_ι, Category.assoc]
  rw [hk]
  simp only [Category.assoc]

/-- The native kernel map carries the difference of two row-mapped lifts.

\(d_{K_T}(\phi_*(x),\phi_*(z))=d_{K_S}(x,z)\star\ker(\phi)\).

Source: derived here. -/
theorem kernelFiberDifference_row (φ : S ⟶ T) {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    kernelFiberDifference (endpointFiberRowMap φ x) (endpointFiberRowMap φ z) =
      kernelFiberDifference x z ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm := by
  apply (cancel_mono (kernel.ι T.g)).mp
  have hk : (kernelFiberDifference x z ≫
      kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫ kernel.ι T.g =
      (x.val - z.val) ≫ φ.τ₂ := by
    rw [Category.assoc, kernel.map, kernel.lift_ι,
      ← Category.assoc, kernelFiberDifference_ι]
  rw [kernelFiberDifference_ι, hk]
  change x.val ≫ φ.τ₂ - z.val ≫ φ.τ₂ = (x.val - z.val) ≫ φ.τ₂
  exact (Preadditive.sub_comp _ _ _).symm

end CategoryTheory.ShortComplex
