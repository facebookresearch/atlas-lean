/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Actual native kernel and cokernel functors on original arrows

The native Arrow category records original morphisms and squares.
Native kernel.map and cokernel.map give actual functors under their
respective existence hypotheses. Their identity and composition laws
follow from the native inclusions and projections, with no expected
functor or homology model as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u v

namespace CategoryTheory.Limits

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- **Actual native kernel functor on original arrows.**
Local data: $C$ has zero morphisms with the stated native kernels or cokernels.
For an original arrow $a$ and square $\sigma$, write $K(a)=\operatorname{ker}(a.hom)$,
$L(a)=\operatorname{coker}(a.hom)$ and $\iota_a,\pi_a$ for native inclusion and quotient.

Fix $C$ with zero morphisms, kernels and independent universes.
For a native arrow $a:a.left\to a.right$, the actual object is
$\operatorname{ker}(a.hom)$. A native square $\sigma:a\to b$ maps by
$\operatorname{kernel.map}(a.hom,b.hom,\sigma.left,\sigma.right)$,
using the original Arrow commutation equation.

Source: derived here.
-/
def originalArrowKernelFunctor [HasKernels C] : Arrow C ⥤ C where
  obj a := kernel a.hom
  map σ := kernel.map _ _ σ.left σ.right (Arrow.w σ).symm
  map_id a := by
    apply (cancel_mono (kernel.ι a.hom)).1
    simp only [kernel.map, kernel.lift_ι, Arrow.id_left, Category.comp_id, Category.id_comp]
  map_comp σ τ := by
    apply (cancel_mono (kernel.ι _)).1
    simp only [kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
      Arrow.comp_left, Category.assoc]

/-- **The actual native original-arrow kernel functor retains the original inclusion.**
Local data: $C$ has zero morphisms with the stated native kernels or cokernels.
For an original arrow $a$ and square $\sigma$, write $K(a)=\operatorname{ker}(a.hom)$,
$L(a)=\operatorname{coker}(a.hom)$ and $\iota_a,\pi_a$ for native inclusion and quotient.

Fix $C$ with zero morphisms and kernels and a native square $\sigma:a\to b$.
The actual functor map satisfies
$K(\sigma);\iota_b=\iota_a;\sigma.left$.

Source: derived here.
-/
@[reassoc]
theorem originalArrowKernelFunctor_inclusion [HasKernels C] {a b : Arrow C} (σ : a ⟶ b) :
    (originalArrowKernelFunctor C).map σ ≫ kernel.ι b.hom = kernel.ι a.hom ≫ σ.left := by
  simp only [originalArrowKernelFunctor, kernel.map, kernel.lift_ι]

/-- **Actual native cokernel functor on original arrows.**
Local data: $C$ has zero morphisms with the stated native kernels or cokernels.
For an original arrow $a$ and square $\sigma$, write $K(a)=\operatorname{ker}(a.hom)$,
$L(a)=\operatorname{coker}(a.hom)$ and $\iota_a,\pi_a$ for native inclusion and quotient.

Fix $C$ with zero morphisms, cokernels and independent universes.
For a native arrow $a$, the actual object is $\operatorname{coker}(a.hom)$.
A native square $\sigma:a\to b$ maps by
$\operatorname{cokernel.map}(a.hom,b.hom,\sigma.left,\sigma.right)$,
using the original native Arrow commutation.

Source: derived here.
-/
def originalArrowCokernelFunctor [HasCokernels C] : Arrow C ⥤ C where
  obj a := cokernel a.hom
  map σ := cokernel.map _ _ σ.left σ.right (Arrow.w σ).symm
  map_id a := by
    apply (cancel_epi (cokernel.π a.hom)).1
    simp only [cokernel.map, cokernel.π_desc, Arrow.id_right, Category.id_comp, Category.comp_id]
  map_comp σ τ := by
    apply (cancel_epi (cokernel.π _)).1
    simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc,
      Arrow.comp_right, Category.assoc]

/-- **The actual native original-arrow cokernel functor retains the original quotient.**
Local data: $C$ has zero morphisms with the stated native kernels or cokernels.
For an original arrow $a$ and square $\sigma$, write $K(a)=\operatorname{ker}(a.hom)$,
$L(a)=\operatorname{coker}(a.hom)$ and $\iota_a,\pi_a$ for native inclusion and quotient.

Fix $C$ with zero morphisms and cokernels and a native square $\sigma:a\to b$.
The actual functor map satisfies
$\pi_a;L(\sigma)=\sigma.right;\pi_b$.

Source: derived here.
-/
@[reassoc]
theorem originalArrowCokernelFunctor_projection [HasCokernels C] {a b : Arrow C} (σ : a ⟶ b) :
    cokernel.π a.hom ≫ (originalArrowCokernelFunctor C).map σ = σ.right ≫ cokernel.π b.hom := by
  simp only [originalArrowCokernelFunctor, cokernel.map, cokernel.π_desc]

end CategoryTheory.Limits
