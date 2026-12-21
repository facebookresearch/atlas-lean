/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LegendreConeWeightedNormIdentity

open MetaMathlibExt Finset Real

example {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) (hs : ∀ i, Squarefree (a i))
    (hc : Pairwise (fun i j ↦ (a i).Coprime (a j))) (x : Fin (n + 1) → ℝ)
    (H : ∑ i ∈ univ.erase 0, (a i : ℝ) * x i ^ 2 = (a 0 : ℝ) * x 0 ^ 2) :
    √(∑ i, (a i : ℝ) * x i ^ 2) = √(2 * ∏ i, (a i : ℝ)) *
      univ.sup' univ_nonempty (fun i ↦ |x i| / √(∏ k ∈ univ.erase i, (a k : ℝ))) :=
  legendre_cone_weighted_norm_identity a ha hs hc x 0 H
