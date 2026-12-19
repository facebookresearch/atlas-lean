/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageCommonMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# Actual native snake input from original image-corrected coefficient rows

Original coefficient exactness and surjectivity earn both native image rows'
short exactness for arbitrary source modules M,N. The original source map i
then gives a native short-complex map. Its actual chosen kernel and cokernel
supply the remaining snake input rows by native universal properties.

No flatness, tensor-left-injectivity, expected exact row or supplied kernel
comparison is assumed. The carrier height is fixed for the complete diagram,
retaining independent source/coefficient worlds and the actual original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN u0 u1 u2 uH

namespace MathlibExt.TensorCoefficientImageRows

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- Fix the original exact coefficient pair f,g with g surjective and source
map i:M→N. The two earned image rows, their actual common-carrier map, and its
native chosen kernel/cokernel form an actual SnakeInput. Its original middle
rows are short exact without any Flat or tensor-left-monomorphism premise.

Source: native kernel/cokernel universal properties and earned image-row short exactness. -/
def tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    ShortComplex.SnakeInput
      (ModuleCat.{max (max uH uR) (max uM (max uN (max u0 (max u1 u2))))} R) := by
  let S₀ := tensorImageShortComplex.{uR, uM, u0, u1, u2, max (max uH uR) (max uM uN)} f g hfg hg
  let S₁ := tensorImageShortComplex.{uR, uN, u0, u1, u2, max (max uH uR) (max uM uN)} f g hfg hg
  let α := tensorImageShortComplexMapCommon.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  have hs₀ : S₀.ShortExact := tensorImageShortComplex_shortExact f g hfg hg
  have hs₁ : S₁.ShortExact := tensorImageShortComplex_shortExact f g hfg hg
  exact {
    L₀ := kernel α
    L₁ := S₀
    L₂ := S₁
    L₃ := cokernel α
    v₀₁ := kernel.ι α
    v₁₂ := α
    v₂₃ := cokernel.π α
    w₀₂ := kernel.condition α
    w₁₃ := cokernel.condition α
    h₀ := kernelIsKernel α
    h₃ := cokernelIsCokernel α
    L₁_exact := hs₀.exact
    epi_L₁_g := hs₀.epi_g
    L₂_exact := hs₁.exact
    mono_L₂_f := hs₁.mono_f }

/-- The first native middle row is the actual original M image row, with
short exactness earned from the original coefficient pair.

Source: the constructed SnakeInput middle row and image-row short exactness. -/
theorem tensorImageSnakeInput_first_shortExact
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    (tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).L₁.ShortExact :=
  tensorImageShortComplex_shortExact f g hfg hg

/-- The second native middle row is the actual original N image row, with
short exactness earned independently of source injectivity or Flat conditions.

Source: the constructed SnakeInput middle row and image-row short exactness. -/
theorem tensorImageSnakeInput_second_shortExact
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    (tensorImageSnakeInput.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).L₂.ShortExact :=
  tensorImageShortComplex_shortExact f g hfg hg

end MathlibExt.TensorCoefficientImageRows
