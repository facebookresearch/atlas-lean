/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.DegenerateLayers

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset

/- The smallest layer admits no earlier neighbour when the vertex type is a singleton. -/
example (H : SimpleGraph (Fin 1)) (h : H.IsDegenerate 1) :
    ∃ (l : Fin 1 → Fin 1) (a : Fin 1 → Fin 2),
      (∀ v u, H.Adj v u → a v ≠ a u) ∧
      ∀ v, earlier H (fun u => toLex (l u, a u)) v = ∅ := by
  obtain ⟨l, a, _, ha, _⟩ := layers (T := 0) le_rfl h (by simp)
  refine ⟨l, a, ha, fun v => ?_⟩
  exact eq_empty_iff_forall_notMem.mpr fun u hu =>
    (mem_earlier.mp hu).1.ne (Subsingleton.elim _ _)
