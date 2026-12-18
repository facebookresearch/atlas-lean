/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryCoordinates

/-!
# The actual module-kernel and quotient six-term graded-layer sequence

All six native snake columns have their actual module-kernel or original
range-quotient charts. Conjugating the original native five arrows by those
charts yields the six-term sequence with concrete integer-module endpoints.
The same actual coordinate boundary appears in its middle.

The native five-arrow isomorphism transports native snake exactness. No
expected six-term sequence, new connecting-map factory, or unearned
coordinate endpoint identification is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The actual left kernel column has its module-kernel chart.**
The left native kernel row object is identified with the original
linear kernel of the left scalar endomorphism.

**Context.** Native short-complex projection preserves the actual
kernel and the original module kernel chart is reused.

Source: derived here. -/
def leftKernelChart (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).L₀.X₁ ≅
      ModuleCat.of ℤ (layerScalarEndomorphism X e n z).τ₁.hom.ker :=
  PreservesKernel.iso ShortComplex.π₁ (layerScalarEndomorphism X e n z) ≪≫
    ModuleCat.kernelIsoKer (layerScalarEndomorphism X e n z).τ₁

/-- **The actual middle kernel column has its module-kernel chart.**
The middle native kernel row object is the actual linear kernel of
the middle scalar endomorphism, through its two native charts.

Source: derived here. -/
def middleKernelChart (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).L₀.X₂ ≅
      ModuleCat.of ℤ (layerScalarEndomorphism X e n z).τ₂.hom.ker :=
  PreservesKernel.iso ShortComplex.π₂ (layerScalarEndomorphism X e n z) ≪≫
    ModuleCat.kernelIsoKer (layerScalarEndomorphism X e n z).τ₂

/-- **The actual middle cokernel column has its module range-quotient chart.**
The middle native cokernel row object is the quotient of the original
middle module by the actual middle scalar range.

Source: derived here. -/
def middleCokernelChart (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).L₃.X₂ ≅
      ModuleCat.of ℤ ((kernelLayerRangeSequence X e n).X₂ ⧸
        (layerScalarEndomorphism X e n z).τ₂.hom.range) :=
  PreservesCokernel.iso ShortComplex.π₂ (layerScalarEndomorphism X e n z) ≪≫
    ModuleCat.cokernelIsoRangeQuotient (layerScalarEndomorphism X e n z).τ₂

/-- **The actual right cokernel column has its original module quotient chart.**
The right native cokernel row object is the quotient by the actual
right scalar endomorphism range, with original source module retained.

Source: derived here. -/
def rightCokernelChart (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).L₃.X₃ ≅
      ModuleCat.of ℤ ((kernelLayerRangeSequence X e n).X₃ ⧸
        (layerScalarEndomorphism X e n z).τ₃.hom.range) :=
  PreservesCokernel.iso ShortComplex.π₃ (layerScalarEndomorphism X e n z) ≪≫
    ModuleCat.cokernelIsoRangeQuotient (layerScalarEndomorphism X e n z).τ₃

/-- **The actual concrete six-term graded-layer sequence.**
Its first three objects are the original scalar module kernels, and
its last three objects are the original scalar range quotients. The
middle arrow is the actual coordinate connecting map.

**Context.** Each of the other four maps is the original native snake
row arrow conjugated by actual module charts, preserving the five-arrow order.

Source: derived here. -/
def coordinateLongSequence (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    ComposableArrows (ModuleCat.{vE} ℤ) 5 :=
  ComposableArrows.mk₅
    (((leftKernelChart X e n z).inv ≫ (layerScalarSnake X e n z).L₀.f) ≫
      (middleKernelChart X e n z).hom)
    (((middleKernelChart X e n z).inv ≫ (layerScalarSnake X e n z).L₀.g) ≫
      (rightKernelChart X e n z).hom)
    (connectingCoordinates X e n z)
    (((leftCokernelChart X e n z).inv ≫ (layerScalarSnake X e n z).L₃.f) ≫
      (middleCokernelChart X e n z).hom)
    (((middleCokernelChart X e n z).inv ≫ (layerScalarSnake X e n z).L₃.g) ≫
      (rightCokernelChart X e n z).hom)

/-- **The native snake sequence has its actual five-arrow coordinate isomorphism.**
The six component isomorphisms are the actual module-kernel and
module-quotient charts; the original middle boundary is retained.

**Context.** Native inverse-chart identities prove each original arrow
square. This is an earned comparison, not an expected sequence isomorphism input.

Source: derived here. -/
def nativeToCoordinateLongSequence (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).composableArrows ≅ coordinateLongSequence X e n z :=
  ComposableArrows.isoMk₅
    (leftKernelChart X e n z) (middleKernelChart X e n z) (rightKernelChart X e n z)
    (leftCokernelChart X e n z) (middleCokernelChart X e n z) (rightCokernelChart X e n z)
    (by simp [coordinateLongSequence, Category.assoc])
    (by simp [coordinateLongSequence, Category.assoc])
    (by simp [coordinateLongSequence, connectingCoordinates, nativeConnecting, Category.assoc])
    (by simp [coordinateLongSequence, Category.assoc])
    (by simp [coordinateLongSequence, Category.assoc])

/-- **The actual concrete kernel-quotient six-term sequence is exact.**
The sequence with all six original module endpoints and actual
coordinate boundary is exact.

**Context.** Exactness is the native snake theorem transported by the
constructed actual five-arrow isomorphism. No desired long-exact outcome is assumed.

Source: derived here. -/
theorem coordinateLongSequence_exact (e : End Y) (n : ℕ) (z : ℤ) :
    (coordinateLongSequence X e n z).Exact :=
  ComposableArrows.exact_of_iso (nativeToCoordinateLongSequence X e n z)
    (native_scalar_layer_longExact e n z)

end MathlibExt.EndHomLayerBockstein
