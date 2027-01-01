/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Avoidance

open MathlibExt.GroupTheory.LinearGroupFreePair

example (G : Type) [Group G] (K : Type) [Field K] (χ : G →* K) :
    ∃ H : Subgroup G, H.FiniteIndex ∧
      IndecomposableOn K (fun x : H ↦ χ x) Set.univ :=
  exists_indecomposable (f := χ) (τ := fun g ↦ χ g • LinearMap.id) (map_mul χ)

example {K : Type} [Field K] (s : Set K) (h : IndecomposableOn K id s) :
    IndecomposableOn K (fun x ↦ (x, x)) s :=
  h.comp (LinearMap.id.prod LinearMap.id)
