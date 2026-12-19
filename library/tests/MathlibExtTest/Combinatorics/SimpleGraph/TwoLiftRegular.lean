/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.TwoLiftRegular

open SimpleGraph

private abbrev edge := (⊤ : SimpleGraph (Fin 2))

-- Local finiteness of the base alone makes the lift locally finite, and the theorem needs nothing
-- more about the lift.
example {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (s : G.EdgeLabeling Bool) :
    s.twoLift.LocallyFinite :=
  inferInstance

example {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (s : G.EdgeLabeling Bool) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    s.twoLift.IsRegularOfDegree d ∧ s.twoLift.IsBipartite ∧
      Nat.card (V × Bool) = 2 * Nat.card V :=
  s.twoLift_isRegularOfDegree_isBipartite hreg hbip

-- A single edge is `1`-regular and bipartite, so each of its two-lifts is too, on four vertices.
example (s : edge.EdgeLabeling Bool) :
    s.twoLift.IsRegularOfDegree 1 ∧ s.twoLift.IsBipartite ∧
      Nat.card (Fin 2 × Bool) = 2 * Nat.card (Fin 2) :=
  s.twoLift_isRegularOfDegree_isBipartite IsRegularOfDegree.top
    (edge.colorable_of_fintype.mono (by simp))

-- The empty vertex type is the degenerate case: every degree claim is vacuous.
example (s : (⊥ : SimpleGraph (Fin 0)).EdgeLabeling Bool) :
    s.twoLift.IsRegularOfDegree 0 ∧ s.twoLift.IsBipartite ∧
      Nat.card (Fin 0 × Bool) = 2 * Nat.card (Fin 0) :=
  s.twoLift_isRegularOfDegree_isBipartite (fun v => v.elim0)
    ((⊥ : SimpleGraph (Fin 0)).colorable_of_fintype.mono (by simp))

/--
info: 'SimpleGraph.EdgeLabeling.twoLift_isRegularOfDegree_isBipartite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SimpleGraph.EdgeLabeling.twoLift_isRegularOfDegree_isBipartite
