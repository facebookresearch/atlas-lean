/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.ConnectivityIntersectionCover

/-!
# A cover separating two parallel edges
-/

open MathlibExt.Combinatorics

-- Without edges, only equal vertices are connected.
private theorem eq_of_conn_empty {S F : Type} {σ τ : F → S} (G : FiniteGraphCover σ τ) {u v : G.V}
    (h : G.conn ∅ u v) : u = v := by
  induction h with
  | rel u v h => exact absurd h.choose_spec.1 (Set.notMem_empty _)
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

-- The graph with two vertices and two parallel edges has a finite cover in which no two distinct
-- vertices are joined both over the first edge and over the second.
example : ∃ G : FiniteGraphCover (S := Bool) (F := Bool) (fun _ => false) (fun _ => true),
    ∀ u v, G.conn {false} u v → G.conn {true} u v → u = v := by
  obtain ⟨G, hG⟩ := FiniteGraphCover.exists_conn_inter (S := Bool) (F := Bool)
    (fun _ => false) (fun _ => true)
  refine ⟨G, fun u v h k => eq_of_conn_empty G ?_⟩
  have := hG {false} {true}
  rw [show ({false} ∩ {true} : Set Bool) = ∅ by simp] at this
  rw [this]
  exact ⟨h, k⟩
