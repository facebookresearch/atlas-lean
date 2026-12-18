/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.CoefficientQuotientSourceTransport

/-!
# Actual commuting source and coefficient transports of tensor range quotients

The original source map f:M→M' and coefficient map u:N→N' preserving
the actual coefficient submodules define a combined tensor quotient map.
It agrees with source transport after coefficient transport and with
coefficient transport after source transport. The native tensor quotient
charts retain the original combined map on their pure tensor classes.

No source or coefficient injectivity, flatness or expected quotient
comparison is required; both actual transport orders are proved equal.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vM' vN vN'

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {M' : Type vM'} [AddCommGroup M'] [Module R M']
variable {N : Type vN} [AddCommGroup N] [Module R N]
variable {N' : Type vN'} [AddCommGroup N'] [Module R N']

/-- **The actual combined tensor map preserves the original coefficient image.**
For \(u(K)\subseteq K'\), one has \((f\otimes u)(J_{M,K})\subseteq J_{M',K'}\).

**Context.** The actual combined map factors as original source and
coefficient tensor transports; their proved range restrictions retain both witnesses.

Source: derived here. -/
theorem combinedMap_preserves_coefficientRange (f : M →ₗ[R] M')
    (K : Submodule R N) (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    coefficientRange M K ≤ (coefficientRange M' K').comap (TensorProduct.map f u) := by
  intro x hx
  have h₁ := coefficientMap_preserves_coefficientRange (M := M) K K' u hu hx
  have h₂ := sourceMap_preserves_coefficientRange f K' h₁
  change f.rTensor N' (u.lTensor M x) ∈ coefficientRange M' K' at h₂
  have h : (f.rTensor N').comp (u.lTensor M) = TensorProduct.map f u :=
    LinearMap.rTensor_comp_lTensor M f u
  simpa only [← LinearMap.comp_apply, h] using h₂

/-- **The combined original source/coefficient map induces the native range quotient map.**
The map \(Q_{f,u}\) sends \([x]\) to \([(f\otimes u)(x)]\)
between the original quotients by \(J_{M,K}\) and \(J_{M',K'}\).

**Context.** The original coefficient submodule condition supplies
the actual combined range preservation, not an expected quotient comparison.

Source: derived here. -/
def combinedQuotientMap (f : M →ₗ[R] M') (K : Submodule R N) (K' : Submodule R N')
    (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    ((M ⊗[R] N) ⧸ coefficientRange M K) →ₗ[R]
      ((M' ⊗[R] N') ⧸ coefficientRange M' K') :=
  (coefficientRange M K).mapQ (coefficientRange M' K') (TensorProduct.map f u)
    (combinedMap_preserves_coefficientRange f K K' u hu)

/-- **The actual combined quotient map retains each original tensor class.**
For all \(x\), one has \(Q_{f,u}([x])=[(f\otimes u)(x)]\).

**Context.** The two denominators remain the actual original
coefficient inclusion images and use their native quotient projections.

Source: derived here. -/
@[simp] theorem combinedQuotientMap_mk (f : M →ₗ[R] M') (K : Submodule R N)
    (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) (x : M ⊗[R] N) :
    combinedQuotientMap f K K' u hu (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (TensorProduct.map f u x) := rfl

/-- **Combined quotient transport is actual source transport after coefficient transport.**
One has \(Q_{f,u}=Q_fQ_u\) on the original tensor coefficient quotients.

**Context.** The actual native tensor interchange equality identifies
both maps on the original retained quotient representatives.

Source: derived here. -/
theorem combinedQuotientMap_eq_source_after_coefficient (f : M →ₗ[R] M')
    (K : Submodule R N) (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    combinedQuotientMap f K K' u hu =
      (sourceQuotientMap f K').comp (coefficientQuotientMap (M := M) K K' u hu) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk (TensorProduct.map f u x) =
    Submodule.Quotient.mk (f.rTensor N' (u.lTensor M x))
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor M f u) x).symm

/-- **Combined quotient transport is actual coefficient transport after source transport.**
One has \(Q_{f,u}=Q_uQ_f\) with the original source and coefficient order reversed.

**Context.** Native tensor interchange proves the equality on each
actual quotient class; no source or coefficient exactness is needed.

Source: derived here. -/
theorem combinedQuotientMap_eq_coefficient_after_source (f : M →ₗ[R] M')
    (K : Submodule R N) (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    combinedQuotientMap f K K' u hu =
      (coefficientQuotientMap (M := M') K K' u hu).comp (sourceQuotientMap f K) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange M K).mkQ_surjective q
  change Submodule.Quotient.mk (TensorProduct.map f u x) =
    Submodule.Quotient.mk (u.lTensor M' (f.rTensor N x))
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor M f u) x).symm

/-- **The original source and coefficient quotient transports actually commute.**
One has \(Q_fQ_u=Q_uQ_f\) between the four original tensor range quotients.

**Context.** Both sides equal the combined map \(Q_{f,u}\) just
constructed from the original source map, coefficient map and submodule condition.

Source: derived here. -/
theorem source_coefficient_quotient_transports_commute (f : M →ₗ[R] M')
    (K : Submodule R N) (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    (sourceQuotientMap f K').comp (coefficientQuotientMap (M := M) K K' u hu) =
      (coefficientQuotientMap (M := M') K K' u hu).comp (sourceQuotientMap f K) :=
  (combinedQuotientMap_eq_source_after_coefficient f K K' u hu).symm.trans
    (combinedQuotientMap_eq_coefficient_after_source f K K' u hu)

/-- **The native tensor quotient charts retain the actual combined source/coefficient square.**
One has \(c_{M',K'}(f\otimes\bar u)=Q_{f,u}c_{M,K}\).

**Context.** The coefficient quotient map \(\bar u\) is native mapQ
of the original \(u\), and both charts retain the original pure tensor classes.

Source: derived here. -/
theorem tensorQuotientChart_combined_square (f : M →ₗ[R] M') (K : Submodule R N)
    (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    (TensorProduct.tensorQuotientEquiv M' K').toLinearMap.comp
        (TensorProduct.map f (K.mapQ K' u hu)) =
      (combinedQuotientMap f K K' u hu).comp
        (TensorProduct.tensorQuotientEquiv M K).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := K.mkQ_surjective q
  rfl

end MathlibExt.TensorCoefficientQuotient
