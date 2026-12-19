/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Original semilinear tensor squares across an arbitrary ring map

Let σ:R→S be a homomorphism of commutative rings. Original source and
target modules have independent universes. Native TensorProduct.map
acts on raw σ-semilinear source and coefficient maps, producing a
σ-semilinear map between tensor products over R and S.

Actual coefficient and source squares earn the corresponding tensor
squares. No ring-map surjectivity, base-change exactness, flatness,
regular-scalar transport or expected tensor comparison is assumed.

Source: native semilinear TensorProduct.map, pure tensor values and
actual original linear/semilinear input squares.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.TensorImageSemilinearOriginalSquares

universe uR uS uM uN vM vN u0 u1 v0 v1

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable {M : Type uM} {N : Type uN} {M' : Type vM} {N' : Type vN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
variable {C₀ : Type u0} {C₁ : Type u1} {D₀ : Type v0} {D₁ : Type v1}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]

/-- An actual original coefficient square a₁f=f'a₀ earns
\((\beta\otimes a_1)f_M=f'_{M'}(\beta\otimes a_0)\) across σ.
The source and target tensor rings and all four coefficient worlds are
retained, without an exact-functor or expected-comparison premise.

Source: native semilinear tensor values and the actual input coefficient square. -/
theorem tensorSemilinearCoefficientSquare
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁)
    (β : M →ₛₗ[σ] M') (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (h : a₁.comp f = f'.comp a₀) :
    (TensorProduct.map β a₁).comp (f.lTensor M) =
      (f'.lTensor M').comp (TensorProduct.map β a₀) := by
  apply TensorProduct.ext
  intro m c
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul]
  exact congrArg (fun d : D₁ => β m ⊗ₜ[S] d) (LinearMap.congr_fun h c)

/-- An actual source square β_N i=i'β_M earns
\((\beta_N\otimes a)i_C=i'_D(\beta_M\otimes a)\) for any raw
σ-semilinear coefficient map a:C→D. No coefficient or ring map is
assumed surjective or injective.

Source: native semilinear pure tensor values and the actual source square. -/
theorem tensorSemilinearSourceSquare
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a : C₁ →ₛₗ[σ] D₁) (h : βN.comp i = i'.comp βM) :
    (TensorProduct.map βN a).comp (i.rTensor C₁) =
      (i'.rTensor D₁).comp (TensorProduct.map βM a) := by
  apply TensorProduct.ext
  intro m c
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
  exact congrArg (fun n : N' => n ⊗ₜ[S] a c) (LinearMap.congr_fun h m)

/-- The original coefficient square restricts the native tensor map to
the actual image: \(\operatorname{range}(f_M)\to_\sigma
\operatorname{range}(f'_{M'})\). Its membership is earned from that square,
not an assumed image comparison.

Source: the actual tensor coefficient square and native semilinear restriction. -/
def tensorImageSemilinearCoefficientMap
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁)
    (β : M →ₛₗ[σ] M') (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (h : a₁.comp f = f'.comp a₀) :
    (f.lTensor M).range →ₛₗ[σ] (f'.lTensor M').range :=
  (TensorProduct.map β a₁).restrict (by
    intro z hz
    obtain ⟨y, hy⟩ := hz
    refine ⟨TensorProduct.map β a₀ y, ?_⟩
    have hs := tensorSemilinearCoefficientSquare σ f f' β a₀ a₁ h
    have hv := LinearMap.congr_fun hs y
    exact hv.symm.trans (congrArg (TensorProduct.map β a₁) hy))

/-- The actual image-map value remains
\(\Psi(z)_{\rm val}=(\beta\otimes a_1)(z_{\rm val})\). Both tensor rings
and the original image representatives remain specified.

Source: native semilinear restriction and original tensor-map values. -/
theorem tensorImageSemilinearCoefficientMap_value
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁)
    (β : M →ₛₗ[σ] M') (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (h : a₁.comp f = f'.comp a₀) (z : (f.lTensor M).range) :
    (tensorImageSemilinearCoefficientMap σ f f' β a₀ a₁ h z).val =
      TensorProduct.map β a₁ z.val := rfl

/-- The actual source square restricts the native tensor map to
\(\ker(i_C)\to_\sigma\ker(i'_D)\). Kernel membership is earned from
the original source square; no isomorphic kernel comparison is supplied.

Source: the actual source tensor square and native semilinear restriction. -/
def tensorImageSemilinearKernelMap
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a : C₁ →ₛₗ[σ] D₁) (h : βN.comp i = i'.comp βM) :
    (i.rTensor C₁).ker →ₛₗ[σ] (i'.rTensor D₁).ker :=
  (TensorProduct.map βM a).restrict (by
    intro x hx
    have hs := tensorSemilinearSourceSquare σ i i' βM βN a h
    have hv := LinearMap.congr_fun hs x
    exact hv.symm.trans (by rw [LinearMap.comp_apply, hx, map_zero]))

/-- The actual kernel-map value retains the original raw tensor formula
\(\kappa(x)_{\rm val}=(\beta_M\otimes a)(x_{\rm val})\).

Source: native semilinear restriction and original tensor-map values. -/
theorem tensorImageSemilinearKernelMap_value
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a : C₁ →ₛₗ[σ] D₁) (h : βN.comp i = i'.comp βM) (x : (i.rTensor C₁).ker) :
    (tensorImageSemilinearKernelMap σ i i' βM βN a h x).val =
      TensorProduct.map βM a x.val := rfl

end MathlibExt.TensorImageSemilinearOriginalSquares
