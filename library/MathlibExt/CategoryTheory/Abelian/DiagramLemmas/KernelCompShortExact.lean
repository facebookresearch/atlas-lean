/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Kernels of a composite with an epimorphism

For composable morphisms f and g in an abelian category, the first three
terms of the native kernel-cokernel exact sequence are

`kernel f ⟶ kernel (f ≫ g) ⟶ kernel g`.

The native exact sequence supplies their exactness and the monicity of the
first map. When f is an epimorphism, its cokernel is zero, so exactness of
the next three terms makes the second kernel map epimorphic. The resulting
short exact sequence uses the actual native kernel maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The first three terms of the native kernel-cokernel exact sequence of the original composite. -/
abbrev kernelCompShortComplex : ShortComplex C :=
  (kernelCokernelCompSequence_exact f g).sc 0

/-- The original first object is the native kernel of f. -/
@[simp]
lemma kernelCompShortComplex_X₁ : (kernelCompShortComplex f g).X₁ = kernel f := rfl

/-- The original middle object is the native kernel of the original composite. -/
@[simp]
lemma kernelCompShortComplex_X₂ : (kernelCompShortComplex f g).X₂ = kernel (f ≫ g) := rfl

/-- The original last object is the native kernel of g. -/
@[simp]
lemma kernelCompShortComplex_X₃ : (kernelCompShortComplex f g).X₃ = kernel g := rfl

/-- The first map is the actual native kernel map induced by the identity and g. -/
@[simp]
lemma kernelCompShortComplex_f :
    (kernelCompShortComplex f g).f = kernel.map f (f ≫ g) (𝟙 X) g (by simp) := rfl

/-- The second map is the actual native kernel map induced by f and the identity. -/
@[simp]
lemma kernelCompShortComplex_g :
    (kernelCompShortComplex f g).g = kernel.map (f ≫ g) g f (𝟙 Z) (by simp) := rfl

/-- The first map retains the original kernel inclusion strictly. -/
@[reassoc]
lemma kernelCompShortComplex_f_ι :
    (kernelCompShortComplex f g).f ≫ kernel.ι (f ≫ g) = kernel.ι f := by
  simp [kernelCompShortComplex, kernel.map]

/-- The second map followed by the native inclusion is the original inclusion followed by f. -/
@[reassoc]
lemma kernelCompShortComplex_g_ι :
    (kernelCompShortComplex f g).g ≫ kernel.ι g = kernel.ι (f ≫ g) ≫ f := by
  simp [kernelCompShortComplex, kernel.map]

/-- Native exactness supplies exactness of the original three-kernel short complex. -/
theorem kernelCompShortComplex_exact : (kernelCompShortComplex f g).Exact :=
  (kernelCokernelCompSequence_exact f g).exact 0

/-- The native first kernel map is monomorphic without an epimorphism hypothesis. -/
instance kernelCompShortComplex_mono_f : Mono (kernelCompShortComplex f g).f := by
  change Mono ((kernelCokernelCompSequence f g).map' 0 1)
  infer_instance

/-- If f is epimorphic, the second native kernel map is epimorphic. -/
theorem kernelCompShortComplex_epi_g [Epi f] : Epi (kernelCompShortComplex f g).g := by
  let T := kernelCokernelCompSequence f g
  let hT := kernelCokernelCompSequence_exact f g
  have hz : T.map' 2 3 = 0 := (isZero_cokernel_of_epi f).eq_of_tgt _ _
  have he : Epi (T.map' 1 2) := (hT.exact 1).epi_f hz
  exact he

/-- The native three-kernel sequence is short exact whenever the original f is epimorphic. -/
theorem kernelCompShortComplex_shortExact [Epi f] :
    (kernelCompShortComplex f g).ShortExact where
  exact := kernelCompShortComplex_exact f g
  mono_f := kernelCompShortComplex_mono_f f g
  epi_g := kernelCompShortComplex_epi_g f g

end CategoryTheory
