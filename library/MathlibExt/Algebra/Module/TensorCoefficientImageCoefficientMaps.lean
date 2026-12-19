/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageSourceMaps

/-!
# Original coefficient squares transport actual tensor image terms

For original f:C₀→C₁, f':D₀→D₁ and coefficient maps a₀,a₁ with
 a₁∘f=f'∘a₀, the actual image map sends f_M(x) to a₁_M(f_M(x)), with target
membership earned from the same original square. This map commutes with every
original source map i:M→N by native tensor interchange, giving the actual
range relation needed for original cokernel-quotient transport.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN u0 u1 v0 v1

namespace MathlibExt.TensorCoefficientImageRows

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {D₀ : Type v0} [AddCommGroup D₀] [Module R D₀]
variable {D₁ : Type v1} [AddCommGroup D₁] [Module R D₁]

/-- The original coefficient square gives an actual map range(f_M)→range(f'_M)
with value a₁_M(x). Its target representative is f'_M(a₀_M(y)) for any original
source representative f_M(y)=x, using no expected range-map premise.

Source: original coefficient square and native lTensor composition. -/
def tensorImageCoefficientMap (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (h : a₁.comp f = f'.comp a₀) :
    (f.lTensor M).range →ₗ[R] (f'.lTensor M).range :=
  (a₁.lTensor M).restrict (fun x hx => by
    obtain ⟨y, hy⟩ := hx
    refine ⟨(a₀.lTensor M) y, ?_⟩
    have ht := congrArg (fun b : C₀ →ₗ[R] D₁ => b.lTensor M) h
    rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp] at ht
    have hv : (a₁.lTensor M) ((f.lTensor M) y) =
        (f'.lTensor M) ((a₀.lTensor M) y) :=
      congrArg (fun b : M ⊗[R] C₀ →ₗ[R] M ⊗[R] D₁ => b y) ht
    exact hv.symm.trans (congrArg (a₁.lTensor M) hy))

/-- The coefficient image map keeps the original tensor value a₁_M(x).
Source: native restricted linear-map carrier. -/
theorem tensorImageCoefficientMap_value (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (h : a₁.comp f = f'.comp a₀)
    (x : (f.lTensor M).range) :
    (tensorImageCoefficientMap f f' a₀ a₁ h x).val = (a₁.lTensor M) x.val := rfl

/-- Original source change i and original coefficient change a₀,a₁ commute
on the actual image terms. The common value is a₁_N(i_C₁(x)); all source and
coefficient worlds remain independent and no desired mixed square is assumed.

Source: native source/coefficient tensor interchange and original image values. -/
theorem tensorImageCoefficientMap_source_square
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (h : a₁.comp f = f'.comp a₀)
    (i : M →ₗ[R] N) :
    (tensorImageSourceMap f' i).comp (tensorImageCoefficientMap f f' a₀ a₁ h) =
      (tensorImageCoefficientMap f f' a₀ a₁ h).comp (tensorImageSourceMap f i) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (i.rTensor D₁) ((a₁.lTensor M) x.val) =
    (a₁.lTensor N) ((i.rTensor C₁) x.val)
  have hs := (LinearMap.rTensor_comp_lTensor M i a₁).trans
    (LinearMap.lTensor_comp_rTensor M i a₁).symm
  exact congrArg (fun b : M ⊗[R] C₁ →ₗ[R] N ⊗[R] D₁ => b x.val) hs

/-- The actual target coefficient image map carries range(t_i) into
range(t'_i), using the original mixed square. This is the original range
containment needed for the native cokernel quotient map.

Source: original image representatives and the earned mixed source/coefficient square. -/
theorem tensorImageCoefficientMap_source_range
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (h : a₁.comp f = f'.comp a₀)
    (i : M →ₗ[R] N) :
    (tensorImageSourceMap f i).range ≤
      (tensorImageSourceMap f' i).range.comap
        (tensorImageCoefficientMap (M := N) f f' a₀ a₁ h) := by
  intro x hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨tensorImageCoefficientMap f f' a₀ a₁ h y, ?_⟩
  have hs := tensorImageCoefficientMap_source_square f f' a₀ a₁ h i
  have hv : tensorImageSourceMap f' i (tensorImageCoefficientMap f f' a₀ a₁ h y) =
      tensorImageCoefficientMap f f' a₀ a₁ h (tensorImageSourceMap f i y) :=
    congrArg (fun b : (f.lTensor M).range →ₗ[R] (f'.lTensor N).range => b y) hs
  exact hv.trans (congrArg (tensorImageCoefficientMap (M := N) f f' a₀ a₁ h) hy)

/-- The original coefficient square gives an actual map between the original
source-image range quotients, retaining every quotient representative via the
actual target image map. Range containment is earned, not assumed.

Source: native Submodule.mapQ and the earned image-source range relation. -/
def tensorImageCoefficientCokernelMap
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (h : a₁.comp f = f'.comp a₀)
    (i : M →ₗ[R] N) :
    (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range →ₗ[R]
      (f'.lTensor N).range ⧸ (tensorImageSourceMap f' i).range :=
  Submodule.mapQ (tensorImageSourceMap f i).range (tensorImageSourceMap f' i).range
    (tensorImageCoefficientMap (M := N) f f' a₀ a₁ h)
    (tensorImageCoefficientMap_source_range f f' a₀ a₁ h i)

/-- The actual cokernel coefficient map retains each original quotient value:
B(q(z))=q'(a_image,N(z)), with the original target image element z.

Source: native quotient-map representative formula. -/
theorem tensorImageCoefficientCokernelMap_mk
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁) (h : a₁.comp f = f'.comp a₀)
    (i : M →ₗ[R] N) (z : (f.lTensor N).range) :
    tensorImageCoefficientCokernelMap f f' a₀ a₁ h i
        ((tensorImageSourceMap f i).range.mkQ z) =
      (tensorImageSourceMap f' i).range.mkQ
        (tensorImageCoefficientMap (M := N) f f' a₀ a₁ h z) := rfl

end MathlibExt.TensorCoefficientImageRows
