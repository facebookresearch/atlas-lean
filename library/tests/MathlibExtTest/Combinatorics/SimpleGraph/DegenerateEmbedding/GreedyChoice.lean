/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GreedyChoice

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset

/- An empty candidate set in a nonempty pool must block the batch. -/
example {V X : Type*} [DecidableEq V]
    (pool : V → Finset X) (hp : ∀ v, (pool v).Nonempty) (j : V) (f : V → X) :
    Blocked pool (fun _ => ∅) (charge pool) (fun v _ => deficit (pool v) ∅) {j} f := by
  refine blocked_batch (A := {j}) (C := fun _ => ∅) hp (Subset.refl _) (by simp)
    (by simp) (by simp) ?_
  intro g _ hg
  exact (notMem_empty _ (hg j (mem_singleton_self j))).elim
