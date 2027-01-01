/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.SlotReference

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset
open scoped BigOperators
open Equiv

/- Two unassigned parents can use the same reference position. -/
example {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    (B : Finset X) (hb : B.Nonempty) (p : X) (hp : p ∉ B) :
    (𝔼 z : Bool → Fin 4 → X, 𝔼 σ : Perm X, seedWeight G z *
      cost G z true (univ : Finset Bool) B σ (fun _ => p) ^ 4) ≤
      ((2 : ℝ) ^ 4) ^ 4 := by
  let : Nonempty X := ⟨p⟩
  exact reference_bound hb (fun _ _ => hp) (by decide) le_rfl G true

example {X : Type*} [Fintype X] (G : SimpleGraph X) (x : Bool → X) (z : Fin 2 → Fin 3 → X) :
    x false ∉ supply G z 0 univ x :=
  fun h => ((mem_supply.mp h).2 false (mem_univ false)).ne rfl
