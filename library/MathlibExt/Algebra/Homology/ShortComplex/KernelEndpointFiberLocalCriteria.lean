/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberMaps

/-!
# Local kernel-Hom criteria for endpoint-fiber row transport

For a row morphism `φ : S ⟶ T`, the difference of row-mapped lifts is
the source kernel difference followed by `kernel.map`. Consequently
injectivity of that kernel-Hom action reflects equality of lifts.
If a source fiber has a chosen lift and the kernel-Hom action is
surjective, every target lift over the corresponding endpoint is hit.
Both criteria are local to the chosen source object and endpoint.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} [HasKernel S.g] [HasKernel T.g] {P : C}

/-- Row-mapped fiber equality is exactly vanishing of the transported kernel difference.

\(\phi_*(x)=\phi_*(z)\Longleftrightarrow d_K(x,z)\star\ker(\phi)=0\).

Source: derived here. -/
theorem kernelFiberRowMap_eq_iff (φ : S ⟶ T) {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    endpointFiberRowMap φ x = endpointFiberRowMap φ z ↔
      kernelFiberDifference x z ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm = 0 := by
  rw [← kernelFiberDifference_row, kernelFiberDifference_eq_zero_iff]

/-- Injectivity of the kernel-Hom action gives injectivity on the endpoint fiber.

\((k\mapsto k\star\ker(\phi))\text{ injective}\Longrightarrow\phi_*\text{ injective}\).

Source: derived here. -/
theorem kernelFiberRowMap_injective_of_kernel_hom (φ : S ⟶ T)
    (h : Function.Injective
      (fun k : P ⟶ kernel S.g => k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm))
    (y : P ⟶ S.X₃) : Function.Injective (endpointFiberRowMap φ (y := y)) := by
  intro x z hxz
  apply (kernelFiberDifference_eq_zero_iff x z).mp
  apply h
  have hh := (kernelFiberRowMap_eq_iff φ x z).mp hxz
  simpa only [zero_comp] using hh

/-- Monicity of the native kernel map gives injectivity on the endpoint fiber.

\(\ker(\phi)\text{ monic}\Longrightarrow\phi_*\text{ injective}\).

Source: derived here. -/
theorem kernelFiberRowMap_injective_of_mono_kernel (φ : S ⟶ T)
    [Mono (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)] (y : P ⟶ S.X₃) :
    Function.Injective (endpointFiberRowMap φ (y := y)) := by
  apply kernelFiberRowMap_injective_of_kernel_hom φ
  intro k l h
  exact (cancel_mono _).mp h

/-- Surjectivity of the kernel-Hom action lifts every target point once a source lift is chosen.

\((k\mapsto k\star\ker(\phi))\text{ surjective},\ b\in\operatorname{Fiber}_S(P,y)
\Longrightarrow\phi_*\text{ surjective on that fiber}\).

Source: derived here. -/
theorem kernelFiberRowMap_surjective_of_kernel_hom (φ : S ⟶ T)
    (h : Function.Surjective
      (fun k : P ⟶ kernel S.g => k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm))
    {y : P ⟶ S.X₃} (b : S.endpointFiber y) :
    Function.Surjective (endpointFiberRowMap φ (y := y)) := by
  intro z
  obtain ⟨k, hk⟩ := h (kernelFiberDifference z (endpointFiberRowMap φ b))
  change k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm =
    kernelFiberDifference z (endpointFiberRowMap φ b) at hk
  refine ⟨kernelFiberTranslate k b, ?_⟩
  rw [kernelFiberTranslate_row, hk]
  exact kernelFiberTranslate_difference z (endpointFiberRowMap φ b)

/-- A right inverse of the kernel map gives the local kernel-Hom lifting condition.

\(r\star\ker(\phi)=1\Longrightarrow\phi_*\text{ surjective whenever a source lift exists}\).

Source: derived here. -/
theorem kernelFiberRowMap_surjective_of_kernel_retraction (φ : S ⟶ T)
    (r : kernel T.g ⟶ kernel S.g)
    (hr : r ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm = 𝟙 _)
    {y : P ⟶ S.X₃} (b : S.endpointFiber y) :
    Function.Surjective (endpointFiberRowMap φ (y := y)) := by
  refine kernelFiberRowMap_surjective_of_kernel_hom φ ?_ b
  intro k
  refine ⟨k ≫ r, ?_⟩
  change (k ≫ r) ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm = k
  rw [Category.assoc, hr, Category.comp_id]

/-- An invertible kernel map gives a bijection on each nonempty source fiber.

\(\ker(\phi)\text{ invertible},\ b\in\operatorname{Fiber}_S(P,y)
\Longrightarrow\phi_*\text{ bijective}\).

Source: derived here. -/
theorem kernelFiberRowMap_bijective_of_isIso_kernel (φ : S ⟶ T)
    [IsIso (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)]
    {y : P ⟶ S.X₃} (b : S.endpointFiber y) :
    Function.Bijective (endpointFiberRowMap φ (y := y)) := by
  constructor
  · exact kernelFiberRowMap_injective_of_mono_kernel φ y
  · exact kernelFiberRowMap_surjective_of_kernel_retraction φ
      (inv (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)) (IsIso.inv_hom_id _) b

end CategoryTheory.ShortComplex
