/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WiseIndependentSeedSpace

open BooleanCube Finset
open scoped BigOperators

-- Pairwise independence covers every frequency of size at most one in the lower bound.
example {n : ℕ} {I : Type*} [Fintype I] [Nonempty I] (G : I → BoolCube n)
    (h : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 → (𝔼 i, cubeChi n S (G i)) = 0) :
    (univ.filter (fun S : Finset (Fin n) => S.card ≤ 1)).card ≤ Fintype.card I :=
  (wise_independent_seed_space G h).2
