/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedTensorSource

/-!
# Tests for the actual bounded tensor source

Corollary of `actual_bounded_tensor_source`: the native total of two bounded
Ind complexes vanishes one degree below its lower bound and one above its
upper bound, exercising both cases of literal boundedness. The second test
instantiates the tensor data at the actual compact-Yoneda Ind tensor.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedTensorSource

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

/-- There are integers a and b such that the native total vanishes in degrees a - 1 and b + 1. -/
theorem total_vanishes_outside_bounds (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) (D : IndTensorSource k X S)
    [TensorCochainSource k X S D] (K L : BoundedIndComplex k X) :
    ∃ a b : ℤ, IsZero ((((cochainTensor k X S D).obj K.obj).obj L.obj).X (a - 1)) ∧
      IsZero ((((cochainTensor k X S D).obj K.obj).obj L.obj).X (b + 1)) := by
  obtain ⟨a, b, h⟩ := (actual_bounded_tensor_source k X S D).bounded K L
  exact ⟨a, b, h (a - 1) (Or.inl (by omega)), h (b + 1) (Or.inr (by omega))⟩

/-- The same vanishing, at the actual compact-Yoneda Ind tensor. -/
example (k : Type) [Field k] (X : TopCat.{0})
    [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X)
    [TensorCochainSource k X S (actual_ind_tensor_source k X S)]
    (K L : BoundedIndComplex k X) :
    ∃ a b : ℤ, IsZero
        ((((cochainTensor k X S (actual_ind_tensor_source k X S)).obj K.obj).obj
          L.obj).X (a - 1)) ∧
      IsZero ((((cochainTensor k X S (actual_ind_tensor_source k X S)).obj K.obj).obj
        L.obj).X (b + 1)) :=
  total_vanishes_outside_bounds k X S (actual_ind_tensor_source k X S) K L

end MathlibExtTest.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedTensorSource
