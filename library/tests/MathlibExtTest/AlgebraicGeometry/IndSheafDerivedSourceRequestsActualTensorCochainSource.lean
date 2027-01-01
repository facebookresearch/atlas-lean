/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualTensorCochainSource

/-!
# Tests for the actual tensor cochain source

Corollaries of `actual_tensor_cochain_source`, one for each of its three fields: the actual
compact-Yoneda Ind tensor sends sums and negations of maps in its first variable, and sums and
zero maps in its second variable, to sums, negations and zero maps, and the signed total of any two cochain complexes of
ind-sheaves exists. The last tests drop the standing `TensorCochainSource` hypothesis from
the bounded tensor source, at the Ind tensor given by `actual_ind_tensor_source`.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualTensorCochainSource

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

variable (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X]
  [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
  (S : CompactTensorSource k X) (D : IndTensorSource k X S)

/-- First variable: the tensor of a sum of maps with a fixed ind-sheaf is the sum. -/
example {A A' : IndSheaf k X} (a b : A ⟶ A') (N : IndSheaf k X) :
    ((tensorCurried k X S D).map (a + b)).app N =
      ((tensorCurried k X S D).map a).app N + ((tensorCurried k X S D).map b).app N := by
  have := actual_tensor_cochain_source k X S D
  rw [Functor.map_add, NatTrans.app_add]

/-- First variable: the tensor of a negated map with a fixed ind-sheaf is the negation. -/
example {A A' : IndSheaf k X} (a : A ⟶ A') (N : IndSheaf k X) :
    ((tensorCurried k X S D).map (-a)).app N = -((tensorCurried k X S D).map a).app N := by
  have := actual_tensor_cochain_source k X S D
  rw [Functor.map_neg, NatTrans.app_neg]

/-- Second variable: a fixed ind-sheaf tensored with a sum of maps gives the sum. -/
example (N : IndSheaf k X) {A A' : IndSheaf k X} (a b : A ⟶ A') :
    ((tensorCurried k X S D).obj N).map (a + b) =
      ((tensorCurried k X S D).obj N).map a + ((tensorCurried k X S D).obj N).map b := by
  have := actual_tensor_cochain_source k X S D
  exact Functor.map_add _

/-- Second variable: a fixed ind-sheaf tensored with a zero map gives zero. -/
example (N A A' : IndSheaf k X) :
    ((tensorCurried k X S D).obj N).map (0 : A ⟶ A') = 0 := by
  have := actual_tensor_cochain_source k X S D
  exact Functor.map_zero _ _ _

/-- Totals: every pair of cochain complexes of ind-sheaves has its signed total. -/
example (K L : CochainComplex (IndSheaf k X) ℤ) :
    letI := actual_tensor_cochain_source k X S D
    HomologicalComplex.HasMapBifunctor K L (tensorCurried k X S D) (.up ℤ) :=
  (actual_tensor_cochain_source k X S D).total K L

/-- The signed total tensor of two bounded Ind complexes vanishes one degree outside its
bounds, now without assuming the tensor cochain source. -/
theorem total_vanishes_outside_bounds
    (K L : BoundedIndComplex k X) :
    letI := actual_tensor_cochain_source k X S D
    ∃ a b : ℤ, IsZero ((((cochainTensor k X S D).obj K.obj).obj L.obj).X (a - 1)) ∧
      IsZero ((((cochainTensor k X S D).obj K.obj).obj L.obj).X (b + 1)) := by
  let := actual_tensor_cochain_source k X S D
  obtain ⟨a, b, h⟩ := (actual_bounded_tensor_source k X S D).bounded K L
  exact ⟨a, b, h (a - 1) (Or.inl (by omega)), h (b + 1) (Or.inr (by omega))⟩

/-- The tensor cochain source at the Ind tensor given by `actual_ind_tensor_source`. -/
example : TensorCochainSource k X S (actual_ind_tensor_source k X S) :=
  actual_tensor_cochain_source k X S (actual_ind_tensor_source k X S)

end MathlibExtTest.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualTensorCochainSource
