/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.RelationCoefficientEndAction
public import MathlibExt.LinearAlgebra.TensorProduct.CoefficientQuotientNaturality

/-!
# Actual relation-preserving coefficient actions on the original tensor quotient

For an actual relation End pair (b,d), the original coefficient map b
preserves range(A). The already-published coefficient quotient map gives
its actual End action on the quotient of M tensor N by the actual
coefficient inclusion image. Addition, identity, composition and powers
retain the original coefficient End order.

The base ring is an arbitrary commutative ring and all module universes
are independent. No tensor exactness or coefficient flatness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vP vN

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : Type vP} [AddCommGroup P] [Module R P]
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **The actual tensor quotient coefficient End of an original relation pair.**
The map sends \([t]\) to \([(1_M\otimes b)(t)]\) on
\((M\otimes N)/J_{M,\operatorname{range}(A)}\).

**Context.** This reuses the published actual coefficientQuotientMap
with the original relation image, whose preservation follows from \(bA=Ad\).

Source: derived here. -/
def tensorRelationEnd (M : Type vM) [AddCommGroup M] [Module R M]
    {A : P →ₗ[R] N} (x : relationEndPairs A) :
    Module.End R ((M ⊗[R] N) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)) :=
  TensorCoefficientQuotient.coefficientQuotientMap (LinearMap.range A) (LinearMap.range A)
    (coefficientEnd x) (coefficientEnd_preserves_range x)

/-- **The actual tensor relation End retains the original quotient class.**
One has \(T_x([t])=[(1_M\otimes b_x)(t)]\) for every original tensor \(t\).

Source: derived here. -/
@[simp] theorem tensorRelationEnd_mk {A : P →ₗ[R] N} (x : relationEndPairs A) (t : M ⊗[R] N) :
    tensorRelationEnd M x (Submodule.Quotient.mk t) =
      Submodule.Quotient.mk ((coefficientEnd x).lTensor M t) := rfl

/-- **The actual tensor relation coefficient action is a native ring homomorphism.**
The map \(x\mapsto T_x\) retains \(0,1,+,\times\)
on the original tensor coefficient-range quotient.

**Context.** Published quotient-map composition and native tensor
additivity retain actual original coefficient values. No assumed
assignment-additivity or End-ring-linear premise is used.

Source: derived here. -/
def tensorRelationEndRingHom (M : Type vM) [AddCommGroup M] [Module R M] (A : P →ₗ[R] N) :
    relationEndPairs A →+* Module.End R
      ((M ⊗[R] N) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)) where
  toFun := tensorRelationEnd M
  map_zero' := by
    apply LinearMap.ext
    intro q
    obtain ⟨t, rfl⟩ :=
      (TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)).mkQ_surjective q
    change Submodule.Quotient.mk ((0 : N →ₗ[R] N).lTensor M t) = 0
    rw [LinearMap.lTensor_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero]
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨t, rfl⟩ :=
      (TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)).mkQ_surjective q
    change Submodule.Quotient.mk ((LinearMap.id : N →ₗ[R] N).lTensor M t) = _
    rw [LinearMap.lTensor_id] <;> rfl
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro q
    obtain ⟨t, rfl⟩ :=
      (TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)).mkQ_surjective q
    change Submodule.Quotient.mk ((coefficientEnd x + coefficientEnd y).lTensor M t) = _
    rw [LinearMap.lTensor_add, LinearMap.add_apply]
    exact (TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)).mkQ.map_add _ _
  map_mul' := by
    intro x y
    exact TensorCoefficientQuotient.coefficientQuotientMap_comp
      (LinearMap.range A) (LinearMap.range A) (LinearMap.range A)
      (coefficientEnd y) (coefficientEnd x)
      (coefficientEnd_preserves_range y) (coefficientEnd_preserves_range x)

/-- **Actual tensor relation actions preserve original End-pair powers.**
For every \(k\), one has \(T_{x^k}=T_x^k\).

**Context.** This is the ordinary native power law of the earned
tensor relation ring homomorphism on the original quotient object.

Source: derived here. -/
theorem tensorRelationEnd_pow {A : P →ₗ[R] N} (x : relationEndPairs A) (k : ℕ) :
    tensorRelationEnd M (x ^ k) = (tensorRelationEnd M x) ^ k :=
  (tensorRelationEndRingHom M A).map_pow x k

/-- **An actual nilpotent relation pair kills the corresponding original tensor power.**
If \(x^k=0\), then \(T_x^k=0\).

**Context.** The original nilpotency equation is mapped by the
constructed actual tensor ring action; no desired tensor power outcome is an input.

Source: derived here. -/
theorem tensorRelationEnd_nilpotent {A : P →ₗ[R] N} (x : relationEndPairs A)
    (k : ℕ) (hk : x ^ k = 0) : (tensorRelationEnd M x) ^ k = 0 := by
  rw [← tensorRelationEnd_pow, hk] <;> exact (tensorRelationEndRingHom M A).map_zero

end MathlibExt.FiniteRelationCoefficient
