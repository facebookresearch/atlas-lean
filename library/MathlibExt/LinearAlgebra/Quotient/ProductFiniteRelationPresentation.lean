/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.ProductRelationKernelNaturality

/-!
# Original finite product relations give genuine finite presented coefficients

Two original finite matrix relation maps have finite free source and
generator modules. Their native product relation has finitely generated
image. Native finite-presentation transport therefore proves that the
original product coefficient quotient is finitely presented, retaining all
original relation and coefficient entries.

The native quotient product chart retains the two original component
coefficient quotients. No Noetherian, flatness or expected finite-presentation premise is used.

Source: derived here.
-/

@[expose] public noncomputable section

universe uR

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R] {n₀ n₁ m₀ m₁ : ℕ}

/-- **The actual finite product relation image is finitely generated.**

**Local data.** Fix a commutative ring R, natural n_i,m_i and matrices A_i in Matrix (Fin n_i) (Fin
m_i) R. Put P_i=(Fin m_i→R), N_i=(Fin n_i→R), and A_{i,ℓ}=matrixRelation A_i:P_i→ₗ[R]N_i.

For original matrices \(A_i\), the submodule \(\operatorname{range}(A_{0,\ell}\times A_{1,\ell})\)
is finitely generated.

**Context.** The original product relation module is finite; its native top submodule and actual
image retain finite generation without Noetherian assumptions.

Source: derived here.
-/
theorem productMatrixRelation_range_fg (A₀ : Matrix (Fin n₀) (Fin m₀) R)
    (A₁ : Matrix (Fin n₁) (Fin m₁) R) :
    (LinearMap.range ((matrixRelation A₀).prodMap (matrixRelation A₁))).FG := by
  rw [LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- **The original finite product coefficient quotient is genuinely finitely presented.**

**Local data.** Fix a commutative ring R, natural n_i,m_i and matrices A_i in Matrix (Fin n_i) (Fin
m_i) R. Put P_i=(Fin m_i→R), N_i=(Fin n_i→R), and A_{i,ℓ}=matrixRelation A_i:P_i→ₗ[R]N_i.

One has finite presentation of \((R^{n_0}\times R^{n_1})/\operatorname{range}(A_{0,\ell}\times
A_{1,\ell})\).

**Context.** The original generator product is natively finitely presented; its actual quotient
projection is surjective and its original relation image is finitely generated.

Source: derived here.
-/
instance productMatrixRelation_quotient_finitePresentation
    (A₀ : Matrix (Fin n₀) (Fin m₀) R) (A₁ : Matrix (Fin n₁) (Fin m₁) R) :
    Module.FinitePresentation R (((Fin n₀ → R) × (Fin n₁ → R)) ⧸
      LinearMap.range ((matrixRelation A₀).prodMap (matrixRelation A₁))) := by
  apply Module.finitePresentation_of_surjective
    (LinearMap.range ((matrixRelation A₀).prodMap (matrixRelation A₁))).mkQ
    (LinearMap.range ((matrixRelation A₀).prodMap (matrixRelation A₁))).mkQ_surjective
  rw [Submodule.ker_mkQ]
  exact productMatrixRelation_range_fg A₀ A₁

end MathlibExt.ProductRelationCoefficient
