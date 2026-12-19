/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageRows

/-!
# Actual source maps between original image-corrected coefficient rows

A linear source map i:M→N carries the actual range of id_M⊗f into that of
id_N⊗f. Native tensor squares retain every original image representative and
both short-complex squares. Identity and ordered source composition remain
literal linear-map equalities. No flatness or source injectivity is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP u0 u1 u2

namespace MathlibExt.TensorCoefficientImageRows

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {P : Type uP} [AddCommGroup P] [Module R P]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- For original f:C₀→C₁ and i:M→N, the actual source image map carries
f_M(z) to i_C₁(f_M(z))=f_N(i_C₀(z)). The native tensor square proves target
range membership, with all original source/coefficients and worlds retained.

Source: native `lTensor_comp_rTensor`, `rTensor_comp_lTensor` and `restrict`. -/
def tensorImageSourceMap (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N) :
    (f.lTensor M).range →ₗ[R] (f.lTensor N).range :=
  (i.rTensor C₁).restrict (fun x hx => by
    obtain ⟨z, hz⟩ := hx
    refine ⟨(i.rTensor C₀) z, ?_⟩
    have hs := (LinearMap.lTensor_comp_rTensor M i f).trans
      (LinearMap.rTensor_comp_lTensor M i f).symm
    have hv : (f.lTensor N) ((i.rTensor C₀) z) =
        (i.rTensor C₁) ((f.lTensor M) z) :=
      congrArg (fun h : M ⊗[R] C₀ →ₗ[R] N ⊗[R] C₁ => h z) hs
    exact hv.trans (congrArg (i.rTensor C₁) hz))

/-- The source image map retains the actual tensor value i_C₁(x).
Source: the native restricted linear-map carrier. -/
theorem tensorImageSourceMap_value (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N)
    (x : (f.lTensor M).range) :
    (tensorImageSourceMap f i x).val = (i.rTensor C₁) x.val := rfl

/-- The original source identity gives the actual identity on its image row.
Source: native `LinearMap.rTensor_id` and subtype equality. -/
theorem tensorImageSourceMap_id (f : C₀ →ₗ[R] C₁) :
    tensorImageSourceMap f (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (LinearMap.id : M →ₗ[R] M).rTensor C₁ x.val = x.val
  rw [LinearMap.rTensor_id]

/-- Original source maps i:M→N and j:N→P retain their order on actual tensor
images: t_(j∘i)=t_j∘t_i. No equal-world restriction or expected-map premise is added.

Source: native `LinearMap.rTensor_comp` and original image carriers. -/
theorem tensorImageSourceMap_comp (f : C₀ →ₗ[R] C₁)
    (i : M →ₗ[R] N) (j : N →ₗ[R] P) :
    tensorImageSourceMap f (j.comp i) = (tensorImageSourceMap f j).comp
      (tensorImageSourceMap f i) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (j.comp i).rTensor C₁ x.val = (j.rTensor C₁) ((i.rTensor C₁) x.val)
  rw [LinearMap.rTensor_comp]

/-- The first actual image-row square commutes on original source values:
i_C₁∘ι_M=ι_N∘t_i. Its first terms are the actual tensor ranges.

Source: the original image-map carrier formula. -/
theorem tensorImageSourceMap_first_square (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N) :
    (i.rTensor C₁).comp (f.lTensor M).range.subtype =
      (f.lTensor N).range.subtype.comp (tensorImageSourceMap f i) := by
  apply LinearMap.ext
  intro x
  rfl

/-- The final actual image-row square g_N∘i_C₁=i_C₂∘g_M is the native tensor
square for the original source map i and original coefficient map g.

Source: native tensor interchange; no desired short-complex square is supplied. -/
theorem tensorImageSourceMap_last_square (g : C₁ →ₗ[R] C₂) (i : M →ₗ[R] N) :
    (g.lTensor N).comp (i.rTensor C₁) = (i.rTensor C₂).comp (g.lTensor M) :=
  (LinearMap.lTensor_comp_rTensor M i g).trans
    (LinearMap.rTensor_comp_lTensor M i g).symm

/-- A surjective original source map gives a surjective actual image-row map.
Each target image f_N(z) is lifted through native tensor surjectivity of i,
retaining the original source generator; no global source section is assumed.

Source: `LinearMap.rTensor_surjective` and the actual first tensor square. -/
theorem tensorImageSourceMap_surjective (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N)
    (hi : Function.Surjective i) : Function.Surjective (tensorImageSourceMap f i) := by
  intro y
  obtain ⟨z, hz⟩ := y.property
  obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective C₀ hi z
  refine ⟨⟨(f.lTensor M) x, ⟨x, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  have hs := (LinearMap.rTensor_comp_lTensor M i f).trans
    (LinearMap.lTensor_comp_rTensor M i f).symm
  have hv : (i.rTensor C₁) ((f.lTensor M) x) =
      (f.lTensor N) ((i.rTensor C₀) x) :=
    congrArg (fun h : M ⊗[R] C₀ →ₗ[R] N ⊗[R] C₁ => h x) hs
  exact hv.trans ((congrArg (f.lTensor N) hx).trans hz)

end MathlibExt.TensorCoefficientImageRows
