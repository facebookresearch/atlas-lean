/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.AlgebraTensorHom

/-!
# Hom from a scalar-extension tensor product

For a commutative semiring `k`, a possibly noncommutative `k`-algebra `E`,
and a `k`-semimodule `V`, an `E`-linear map from `E ⊗[k] V` is determined
by its values on `1 ⊗ v`. The target has its original `k`-module structure
and a compatible `E`-module structure. The inverse sends `e ⊗ v` to
`e • g(v)`.

The equivalence is the existing `TensorProduct.algebraTensorHomEquiv`.
The two naturality results below retain the original coefficient and middle maps.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace TensorProduct.AlgebraTensorModule

universe u v w z t

variable (k : Type u) [CommSemiring k]
variable (E : Type v) [Semiring E] [Algebra k E]
variable (V : Type w) [AddCommMonoid V] [Module k V]
variable (M : Type z) [AddCommMonoid M] [Module k M] [Module E M]
  [IsScalarTower k E M]

variable (N : Type t) [AddCommMonoid N] [Module k N] [Module E N]
  [IsScalarTower k E N]

/-- Postcomposition by an `E`-linear coefficient map corresponds to its restriction to `k`. -/
theorem regularTensorHomEquiv_postcomp (ψ : M →ₗ[E] N) (f : E ⊗[k] V →ₗ[E] M) :
    TensorProduct.algebraTensorHomEquiv k E V N (ψ.comp f) =
      (ψ.restrictScalars k).comp (TensorProduct.algebraTensorHomEquiv k E V M f) := by
  ext x
  rfl

variable (W : Type t) [AddCommMonoid W] [Module k W]

/-- Precomposition by the native tensor map of a `k`-linear middle map is ordinary
precomposition after unit evaluation. -/
theorem regularTensorHomEquiv_precomp (g : V →ₗ[k] W) (f : E ⊗[k] W →ₗ[E] M) :
    TensorProduct.algebraTensorHomEquiv k E V M
      (f.comp (TensorProduct.AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) g)) =
      (TensorProduct.algebraTensorHomEquiv k E W M f).comp g := by
  ext x
  simp only [TensorProduct.algebraTensorHomEquiv_apply, LinearMap.comp_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply]

end TensorProduct.AlgebraTensorModule
