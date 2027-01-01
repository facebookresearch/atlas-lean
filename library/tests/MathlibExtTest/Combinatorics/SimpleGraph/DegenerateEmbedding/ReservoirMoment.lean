/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.ReservoirMoment

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset
open scoped BigOperators
open Equiv

example {X : Type*} (B : Finset X) : deficit B ∅ = B.card := by
  simp [deficit]

/- Excluding the value at a fixed outside position gives a permutation-dependent supply. -/
example {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X) (p : X) (hp : p ∉ B)
    (s : ℕ) :
    (𝔼 σ : Perm X, (((univ.erase (σ p)).card / (Fintype.card X : ℝ)) *
      deficit B (available B σ (univ.erase (σ p)))) ^ s) ≤ ((2 : ℝ) ^ s) ^ s := by
  let : Nonempty X := ⟨p⟩
  refine reservoir_moment (G := fun σ => univ.erase (σ p)) ?_ s
  intro σ i hi j hj
  have hpi : p ≠ i := by rintro rfl; contradiction
  have hpj : p ≠ j := by rintro rfl; exact (mem_erase.mp hj).1 rfl
  simp [swap_apply_of_ne_of_ne hpi hpj]
