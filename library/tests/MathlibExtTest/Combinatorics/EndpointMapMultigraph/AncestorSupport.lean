/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EndpointMapMultigraph.AncestorSupport
import Mathlib.Data.Fin.VecNotation

/-! # Tests for supports of edge vectors along ancestor sets -/

open EndpointMapMultigraph Finset

namespace MathlibExtTest.Combinatorics.EndpointMapMultigraph.AncestorSupport

-- For the tree rooted at `0` with `1` below it, the edge `0 — 1` lies below both vertices.
example : ∑ u : Fin 2, (subtreeEdges (fun _ : Unit => (0 : Fin 2)) (fun _ => 1)
    ![{0}, {1, 0}] u).card = 2 := by
  decide

-- If every `anc x` is empty, no edge lies in any `subtreeEdges u`.
example : ∑ u : Fin 2, (subtreeEdges (fun _ : Unit => (0 : Fin 2)) (fun _ => 1)
    (fun _ => ∅) u).card = 0 := by
  simpa using sum_card_subtreeEdges_le (fun _ : Unit => (0 : Fin 2)) (fun _ => 1)
    (fun _ => (∅ : Finset (Fin 2))) (r := 0) (fun _ => by simp)

-- The edge touches both vertices of the tree, within the bound `4 r |M| = 8`.
example : (touchedBy (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) ![{0}, {1, 0}]
    (fun _ => ∅) univ).card = 2 ∧
    (touchedBy (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) ![{0}, {1, 0}]
      (fun _ => ∅) univ).card ≤ 4 * 2 * 1 := by
  refine ⟨by decide, ?_⟩
  simpa using card_touchedBy_le (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) ![{0}, {1, 0}]
    (r := 2) (by decide) (path := fun _ => ∅) (M := univ) (by simp)

-- The indicator vectors of the `subtreeEdges u` have total support at most `4 r |E| = 8`.
example : ∑ u : Fin 2, (edgeSupport (fun e => if e ∈ subtreeEdges (fun _ : Unit => (0 : Fin 2))
    (fun _ => 1) ![{0}, {1, 0}] u then 1 else 0 : Unit → ℕ)).card ≤ 4 * 2 * 1 := by
  refine sum_card_edgeSupport_le (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) ![{0}, {1, 0}]
    (by decide) ∅ (by simp) _ fun u _ e he => ?_
  simp only [edgeSupport, mem_filter, mem_univ, true_and, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not] at he
  exact he

-- The zero vector has empty support.
example : edgeSupport (fun _ : Unit => (0 : ℕ)) = ∅ := by
  simp [edgeSupport]

end MathlibExtTest.Combinatorics.EndpointMapMultigraph.AncestorSupport
