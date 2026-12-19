/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.SelfAdjointKernels
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open LinearMap

/-- Consumer over `ℂ`: kernel and range of a self-adjoint operator are complements. -/
private theorem isCompl_complex {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : ∀ x, B x x = 0 → x = 0)
    {A : Module.End ℂ V} (hA : IsAdjointPair B B A A) : IsCompl (ker A) (range A) :=
  isCompl_ker_range_of_anisotropic_of_isAdjointPair hB hA

/-- For an idempotent the complement statement is Mathlib's, with no form needed;
the self-adjoint version applies to non-idempotent operators such as `p * (1 - q) * p`. -/
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A : Module.End K V}
    (hA : IsIdempotentElem A) : IsCompl (ker A) (range A) :=
  (LinearMap.IsIdempotentElem.isCompl hA).symm

/-- The compressed operator of two self-adjoint idempotents has kernel meeting `range p`
exactly in `range p ⊓ range q`. -/
example {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ⋆[K] K} (hB : ∀ x, B x x = 0 → x = 0) {p q : Module.End K V}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpB : IsAdjointPair B B p p)
    (hqB : IsAdjointPair B B q q) :
    ker (p * (1 - q) * p) ⊓ range p = range p ⊓ range q :=
  ker_mul_one_sub_mul_inf_range_eq_of_anisotropic_of_isIdempotentElem_of_isAdjointPair hB hp hq
    hpB hqB

/-- Boundary example: for the empty list the kernel of the product is `⊥`. -/
example {K V ι : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : V →ₗ[K] V →ₗ⋆[K] K} (hB : ∀ x, B x x = 0 → x = 0)
    (A : ι → Module.End K V) (hA : ∀ i, IsAdjointPair B B (A i) (A i))
    (hc : ∀ i j, Commute (A i) (A j)) :
    ker (([] : List ι).map A).prod ≤ ⊥ := by
  simpa using ker_list_prod_le_iSup_ker_of_anisotropic_of_isAdjointPair_of_commute hB [] A hA hc
