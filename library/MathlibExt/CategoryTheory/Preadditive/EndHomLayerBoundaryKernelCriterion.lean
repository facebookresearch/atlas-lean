/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerLongExactCoordinates

/-!
# Actual kernel criterion of the coordinate graded-layer boundary

Exactness of the native coordinate six-term sequence identifies the kernel
of the actual connecting map with the image of the original middle scalar
kernel. The resulting criterion retains the actual module-kernel element
and original native kernel-row map in its two coordinate charts.

This is an exact-sequence conclusion, not a desired zero-boundary premise or
a choice of expected connecting-map factory. Independent original Hom
carrier universes and actual quotient endpoints are retained.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The coordinate boundary kernel is the actual middle scalar-kernel image.**
For \(y\) in the original right scalar kernel, one has
\(\partial(y)=0\) exactly when an actual middle scalar-kernel element
maps to \(y\) under the original native kernel-row map and its two charts.

**Context.** Exactness of the constructed six-term coordinate sequence
supplies the actual lift. No zero-boundary or image-equality outcome is assumed.

Source: derived here. -/
theorem connectingCoordinates_zero_iff_middle_kernel_image (e : End Y) (n : ℕ) (z : ℤ)
    (y : (layerScalarEndomorphism X e n z).τ₃.hom.ker) :
    connectingCoordinates X e n z y = 0 ↔
      ∃ m : (layerScalarEndomorphism X e n z).τ₂.hom.ker,
        (((middleKernelChart X e n z).inv ≫ (layerScalarSnake X e n z).L₀.g) ≫
          (rightKernelChart X e n z).hom) m = y := by
  let h := coordinateLongSequence_exact (X := X) e n z
  let T := h.sc 1 (by decide)
  have ht : T.Exact := h.exact 1 (by decide)
  constructor
  · intro hy
    change T.g y = 0 at hy
    rcases T.moduleCat_exact_iff.mp ht y hy with ⟨m, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    change T.g y = 0
    change T.f m = y at hm
    rw [← hm]
    exact congrArg (fun f : T.X₁ ⟶ T.X₃ => f m) T.zero

/-- **Two actual lifts give the same original quotient boundary value.**
If the same right kernel element has two original middle/left lift pairs,
their left values have equal classes in the actual scalar-range quotient.

**Context.** Both pairs satisfy the original actual lift equations;
the two native coordinate boundary formulas force equality without choosing
or assuming a preferred lift representative.

Source: derived here. -/
theorem connectingCoordinates_two_lifts_same_class (e : End Y) (n : ℕ) (z : ℤ)
    (y : (layerScalarEndomorphism X e n z).τ₃.hom.ker)
    (m m' : (kernelLayerRangeSequence X e n).X₂)
    (a a' : (kernelLayerRangeSequence X e n).X₁)
    (hm : (kernelLayerRangeSequence X e n).g m = (y : _))
    (hm' : (kernelLayerRangeSequence X e n).g m' = (y : _))
    (ha : (kernelLayerRangeSequence X e n).f a =
      (layerScalarEndomorphism X e n z).τ₂ m)
    (ha' : (kernelLayerRangeSequence X e n).f a' =
      (layerScalarEndomorphism X e n z).τ₂ m') :
    (Submodule.Quotient.mk a : (kernelLayerRangeSequence X e n).X₁ ⧸
      (layerScalarEndomorphism X e n z).τ₁.hom.range) = Submodule.Quotient.mk a' := by
  exact (connectingCoordinates_apply_of_lift e n z y m a hm ha).symm.trans
    (connectingCoordinates_apply_of_lift e n z y m' a' hm' ha')

end MathlibExt.EndHomLayerBockstein
