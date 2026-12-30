/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GeometricPools

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset
open scoped BigOperators

/- Two colours in the same layer get disjoint pools. -/
example : ∃ N : ℕ, N ≤ 128 ∧ ∃ B : Fin 2 → Finset (Fin N),
    Disjoint (B 0) (B 1) ∧ (∑ v, charge B v) ≤ 4 / 8 := by
  let l : Fin 2 → Fin 2 := fun _ => 1
  have hs : ∀ i, (univ.filter fun v => l v = i).card ≤ 4 ^ i.val := by decide
  obtain ⟨N, _, hN, B, _, h, hc⟩ := pools (B := 8) (d := 1) (by decide) hs id
  exact ⟨N, hN, B, h 0 1 (by decide), by simpa using hc⟩
