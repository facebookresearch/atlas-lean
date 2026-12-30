/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.FiniteProducts

open MathlibExt.GroupTheory.LinearGroupFreePair

example {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
    {n : ℕ} (D : Submonoid (Mat n K)) (h : Submodule.span K (D : Set (Mat n K)) = ⊤)
    (hr : ∀ A ∈ D, ∀ x ∈ A.charpoly.roots, IsOfFinOrder x)
    {X Y : Mat n K} (hx : X ∈ D) (hy : Y ∈ D) :
    Finite (Submonoid.closure ({X, Y} : Set (Mat n K))) :=
  finite_products h hr (Set.toFinite _)
    (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
