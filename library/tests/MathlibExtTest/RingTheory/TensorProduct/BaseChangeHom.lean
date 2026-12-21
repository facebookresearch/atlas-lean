/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.TensorProduct.BaseChangeHom

open scoped TensorProduct TensorProduct.BaseChange

-- The isomorphism on a pure tensor.
example {k K A V W : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [AddCommGroup W] [Module A W] [Module k W] [IsScalarTower k A W] (c c' : K)
    (f : V →ₗ[A] W) (v : V) :
    TensorProduct.BaseChange.homEquiv k K A (c ⊗ₜ f) (c' ⊗ₜ v) = (c * c') ⊗ₜ f v := by
  simp [TensorProduct.smul_tmul']

-- Every `K ⊗[k] A`-linear map comes from `K ⊗[k] (V →ₗ[A] W)`.
example {k K A V W : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [AddCommGroup W] [Module A W] [Module k W] [IsScalarTower k A W]
    (g : K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W) :
    ∃ x : K ⊗[k] (V →ₗ[A] W), TensorProduct.BaseChange.homEquiv k K A x = g :=
  (TensorProduct.BaseChange.homEquiv k K A).surjective g
