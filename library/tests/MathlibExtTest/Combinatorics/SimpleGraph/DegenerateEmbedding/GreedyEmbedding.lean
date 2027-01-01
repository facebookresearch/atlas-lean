/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GreedyEmbedding

open MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
open Finset

example {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    earlier H (fun _ => (0 : ℕ)) v = ∅ := by
  ext u
  simp [mem_earlier]

/- The two ends of one edge receive disjoint singleton pools in an edgeless host. -/
example (z : Fin 2 → Fin 2 → Fin 2) :
    Blocked (fun v => {v}) (earlier (⊤ : SimpleGraph (Fin 2)) id)
      (charge (fun v => {v})) (fun v =>
        cost ⊥ z v (earlier ⊤ id v) {v} 1) univ id := by
  have h : ¬(⊤ : SimpleGraph (Fin 2)).IsContained (⊥ : SimpleGraph (Fin 2)) := by
    rintro ⟨g⟩
    exact g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)
  exact blocked_of_not_contained (a := id) (fun _ _ e => e.ne) (fun _ _ e => e.ne)
    (fun _ => singleton_nonempty _) (fun _ _ h' => disjoint_singleton.mpr h') h z 1 id
