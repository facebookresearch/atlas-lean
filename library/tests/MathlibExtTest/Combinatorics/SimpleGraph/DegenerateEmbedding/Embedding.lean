/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.Embedding
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset

/- A single isolated vertex in an arbitrary seventeen-vertex host. -/
example (G : SimpleGraph (Fin 17)) : (⊥ : SimpleGraph (Fin 1)).IsContained G := by
  refine embed_of_density (r := fun _ => (0 : ℕ)) (a := fun _ => ())
    (pool := fun _ => univ) (D := 0) (by simp) (by simp)
    (fun _ => univ_nonempty) (by simp) ?_ ?_
  · intro v
    have he : earlier (⊥ : SimpleGraph (Fin 1)) (fun _ => (0 : ℕ)) v = ∅ := by
      ext
      simp [mem_earlier]
    simp [he]
  · have h (z : Unit → Fin (2 ^ 0) → Fin 17) : seedWeight G z = 1 := by
      have hc : Cross G z := fun i j h => (h (Subsingleton.elim i j)).elim
      simp [seedWeight, hc]
    simp_rw [h]
    norm_num [multiplier, charge, expect_const univ_nonempty]
