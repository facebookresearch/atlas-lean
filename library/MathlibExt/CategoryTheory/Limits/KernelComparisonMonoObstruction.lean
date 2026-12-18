/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Native original monomorphisms detect kernel comparison failure

For an original monomorphism f and a zero-preserving coefficient functor F,
native kernelComparison f F followed by the actual image-kernel inclusion is
zero. If that comparison is epi, the image-kernel inclusion is zero; in an
abelian target this forces F(f) mono. Thus actual failure to preserve an
original mono obstructs even epimorphicity of the native kernel comparison,
without assumed kernel preservation or an expected comparison model outcome.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [Mono f] [HasKernel f]

/-- **An original mono makes the native coefficient kernel comparison vanish after inclusion.**
For f mono, original kernel.ι f=0. Native kernelComparison's characteristic
is κ;ι_F=F(ι_f), so zero preservation makes it zero. This is an actual
original map equation, not an expected kernel-model or coefficient left-exactness
hypothesis.

Source: derived here.
-/
theorem kernelComparison_mono_comp_ι_zero :
    kernelComparison f F ≫ kernel.ι (F.map f) = 0 := by
  rw [kernelComparison_comp_ι, kernel.ι_of_mono, F.map_zero]

/-- **An epimorphic native kernel comparison forces preservation of the original monomorphism.**
For original mono f and Epi κ, cancel κ from its actual zero inclusion
characteristic. The native image kernel inclusion is zero, so the abelian target
makes F(f) mono. No coefficient kernel-preservation or expected comparison
isomorphism is supplied as a premise.

Source: derived here.
-/
theorem mono_map_of_epi_kernelComparison [Epi (kernelComparison f F)] : Mono (F.map f) :=
  Abelian.mono_of_kernel_ι_eq_zero
    ((comp_eq_zero_iff_of_epi (kernelComparison f F)).mp
      (kernelComparison_mono_comp_ι_zero F f))

/-- **Actual failure to preserve an original monomorphism obstructs native kernel comparison epi.**
For original f mono, if F(f) is not mono then its native comparison κ
cannot be epi, since that would force zero image kernel. This yields a
specific actual coefficient obstruction with no abstract nonflatness, left-exactness
or expected kernel-model premise.

Source: derived here.
-/
theorem not_epi_kernelComparison_of_not_mono_map (hF : ¬ Mono (F.map f)) :
    ¬ Epi (kernelComparison f F) := by
  intro hκ
  letI := hκ
  exact hF (mono_map_of_epi_kernelComparison F f)

/-- **Actual original-mono failure obstructs native kernel comparison invertibility.**
For original f mono and F(f) nonmono, an actual IsIso κ would make κ
epi and force mono preservation. Thus κ is not invertible on the same
native original kernel objects, without an expected comparison failure outcome.

Source: derived here.
-/
theorem not_isIso_kernelComparison_of_not_mono_map (hF : ¬ Mono (F.map f)) :
    ¬ IsIso (kernelComparison f F) := by
  intro hκ
  letI := hκ
  exact not_epi_kernelComparison_of_not_mono_map F f hF inferInstance

end CategoryTheory.Limits
