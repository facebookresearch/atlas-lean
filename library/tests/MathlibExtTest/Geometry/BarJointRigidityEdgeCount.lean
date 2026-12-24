/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.BarJointRigidityEdgeCount

/-!
# Tests for the edge count of generically globally rigid graphs
-/

open MathlibExt.Geometry.Rigidity MathlibExt.Geometry.BarJointRigidityWanted

-- At the minimum allowed order in dimension two, the bound forces all six edges.
example (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (hG : IsGenericallyGloballyRigid 2 G) :
    G.edgeFinset.card = 6 := by
  have lo := le_card_edgeFinset_add_choose_of_isGenericallyGloballyRigid G (by decide : 1 ≤ 2)
    (by decide) hG
  have hi := G.card_edgeFinset_le_card_choose_two
  norm_num [Nat.choose] at lo hi ⊢
  omega

-- Removing even one edge from the planar tetrahedron graph violates the strict bound.
example : ¬ IsGenericallyGloballyRigid 2
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) := by
  let G := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}
  have hE : G.edgeFinset.card = 5 := by decide
  intro hG
  have h := le_card_edgeFinset_add_choose_of_isGenericallyGloballyRigid G (by decide : 1 ≤ 2)
    (by decide) hG
  norm_num [hE, Nat.choose] at h

-- Seven bars on five planar vertices meet the non-strict count but cannot suffice.
example (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hE : G.edgeFinset.card = 7) :
    ¬ IsGenericallyGloballyRigid 2 G := by
  intro hG
  have h := le_card_edgeFinset_add_choose_of_isGenericallyGloballyRigid G (by decide : 1 ≤ 2)
    (by decide) hG
  norm_num [hE, Nat.choose] at h

-- On the line the bound simplifies to at least as many edges as vertices.
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hv : 3 ≤ Fintype.card V) (hg : IsGenericallyGloballyRigid 1 G) :
    Fintype.card V ≤ G.edgeFinset.card := by
  have h := le_card_edgeFinset_add_choose_of_isGenericallyGloballyRigid G (by decide : 1 ≤ 1) hv hg
  simpa [Nat.choose] using h
