/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.RelationPreservingEndPairs
public import Mathlib.LinearAlgebra.Prod

/-!
# Original product relations retain their actual coefficient End pairs

For two original relation maps A0 and A1, native prodMap forms the actual
product relation map. Two actual relation End pairs give its original
coefficient/relation product pair. Native product End multiplication makes
this a ring homomorphism, retaining the original component order.

No quotient comparison or scalar-linear End-ring functor is assumed.
The base ring and all four relation/coefficient module universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

universe uR vP₀ vP₁ vN₀ vN₁

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [Ring R]
variable {P₀ : Type vP₀} [AddCommGroup P₀] [Module R P₀]
variable {P₁ : Type vP₁} [AddCommGroup P₁] [Module R P₁]
variable {N₀ : Type vN₀} [AddCommGroup N₀] [Module R N₀]
variable {N₁ : Type vN₁} [AddCommGroup N₁] [Module R N₁]

/-- **Actual component relation End pairs give the original product relation pair.**

**Local data.** Fix a ring R and R-modules P_i,N_i, with their stated component universes. Let
A_i:P_i→ₗ[R]N_i and x_i=(b_i,d_i)∈relationEndPairs A_i, so b_i∘A_i=A_i∘d_i. The product pair has
coefficient b_0.prodMap b_1 and relation d_0.prodMap d_1.

For \(b_iA_i=A_id_i\), the pair \((b_0\times b_1,d_0\times d_1)\) preserves the actual native
product relation \(A_0\times A_1\).

**Context.** All maps are the original native prodMap maps. The coefficient and relation End
composition order is retained without an expected comparison.

Source: derived here.
-/
def productRelationPair {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) :
    relationEndPairs (A₀.prodMap A₁) :=
  ⟨((coefficientEnd x₀).prodMap (coefficientEnd x₁),
      (relationEnd x₀).prodMap (relationEnd x₁)),by
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · exact LinearMap.congr_fun (relationEndPair_square x₀) p.1
    · exact LinearMap.congr_fun (relationEndPair_square x₁) p.2⟩

/-- **The actual product coefficient End retains both original component values.**

**Local data.** Fix a ring R and R-modules P_i,N_i, with their stated component universes. Let
A_i:P_i→ₗ[R]N_i and x_i=(b_i,d_i)∈relationEndPairs A_i, so b_i∘A_i=A_i∘d_i. The product pair has
coefficient b_0.prodMap b_1 and relation d_0.prodMap d_1.

One has \(b_{x_0,x_1}(n_0,n_1)=(b_0n_0,b_1n_1)\).

Source: derived here.
-/
@[simp] theorem productRelationPair_coefficient_value {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) (n : N₀ × N₁) :
    coefficientEnd (productRelationPair x₀ x₁) n =
      (coefficientEnd x₀ n.1,coefficientEnd x₁ n.2) := rfl

/-- **The actual product relation End retains both original relation values.**

**Local data.** Fix a ring R and R-modules P_i,N_i, with their stated component universes. Let
A_i:P_i→ₗ[R]N_i and x_i=(b_i,d_i)∈relationEndPairs A_i, so b_i∘A_i=A_i∘d_i. The product pair has
coefficient b_0.prodMap b_1 and relation d_0.prodMap d_1.

One has \(d_{x_0,x_1}(p_0,p_1)=(d_0p_0,d_1p_1)\).

Source: derived here.
-/
@[simp] theorem productRelationPair_relation_value {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) (p : P₀ × P₁) :
    relationEnd (productRelationPair x₀ x₁) p =
      (relationEnd x₀ p.1,relationEnd x₁ p.2) := rfl

/-- **Original product relation-pair assembly is an earned native ring homomorphism.**

**Local data.** Fix a ring R and R-modules P_i,N_i, with their stated component universes. Let
A_i:P_i→ₗ[R]N_i and x_i=(b_i,d_i)∈relationEndPairs A_i, so b_i∘A_i=A_i∘d_i. The product pair has
coefficient b_0.prodMap b_1 and relation d_0.prodMap d_1.

The map \((x_0,x_1)\mapsto x_0\times x_1\) preserves \(0,1,+,\times\) in the actual relation-pair
rings.

**Context.** Native prodMapRingHom supplies the original coefficient and relation product End laws;
the relation square was proved componentwise.

Source: derived here.
-/
def productRelationPairRingHom (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁) :
    relationEndPairs A₀ × relationEndPairs A₁ →+* relationEndPairs (A₀.prodMap A₁) where
  toFun x := productRelationPair x.1 x.2
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (LinearMap.prodMapRingHom R N₀ N₁).map_zero
    · exact (LinearMap.prodMapRingHom R P₀ P₁).map_zero
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (LinearMap.prodMapRingHom R N₀ N₁).map_one
    · exact (LinearMap.prodMapRingHom R P₀ P₁).map_one
  map_add' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · exact (LinearMap.prodMapRingHom R N₀ N₁).map_add _ _
    · exact (LinearMap.prodMapRingHom R P₀ P₁).map_add _ _
  map_mul' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · exact (LinearMap.prodMapRingHom R N₀ N₁).map_mul _ _
    · exact (LinearMap.prodMapRingHom R P₀ P₁).map_mul _ _

/-- **Actual product relation pairs retain original component powers.**

**Local data.** Fix a ring R and R-modules P_i,N_i, with their stated component universes. Let
A_i:P_i→ₗ[R]N_i and x_i=(b_i,d_i)∈relationEndPairs A_i, so b_i∘A_i=A_i∘d_i. The product pair has
coefficient b_0.prodMap b_1 and relation d_0.prodMap d_1. Fix k∈ℕ; every displayed power is the
ordinary k-th End power from the actual statement.

For every \(k\), one has \((x_0\times x_1)^k=x_0^k\times x_1^k\).

**Context.** This is the native power law of the earned product relation-pair ring homomorphism,
without a duplicated End power factory.

Source: derived here.
-/
theorem productRelationPair_pow {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁) (k : ℕ) :
    productRelationPair (x₀ ^ k) (x₁ ^ k) = (productRelationPair x₀ x₁) ^ k :=
  (productRelationPairRingHom A₀ A₁).map_pow (x₀,x₁) k

end MathlibExt.ProductRelationCoefficient
