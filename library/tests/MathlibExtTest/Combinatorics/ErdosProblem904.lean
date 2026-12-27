/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem904

open MathlibExt.Combinatorics.ErdosProblem904Wanted

-- A graph on six vertices with twelve edges has a triangle of degree sum at least twelve.
example (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hm : G.edgeFinset.card = 12) :
    ∃ s, G.IsNClique 3 s ∧ 12 ≤ ∑ v ∈ s, G.degree v := by
  have hn : n (Fin 6) = 6 := Fintype.card_fin _
  obtain ⟨s, hs, h⟩ := conjecture_holds _ G 3 (by rw [hn]; decide) (by
    rw [hn, hm]
    change SimpleGraph.turanNumber 6 3 ≤ 12
    rw [SimpleGraph.turanNumber_three]
    decide)
  rw [hm, hn] at h
  exact ⟨s, hs, by omega⟩

-- Above the Turán threshold on five vertices, an edge has degree sum at least six.
example (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hm : 7 ≤ G.edgeFinset.card) :
    ∃ s, G.IsNClique 2 s ∧ 6 ≤ ∑ v ∈ s, G.degree v := by
  have hn : n (Fin 5) = 5 := Fintype.card_fin _
  obtain ⟨s, hs, h⟩ := conjecture_holds _ G 2 (by rw [hn]; decide) (by
    rw [hn]
    change SimpleGraph.turanNumber 5 2 ≤ _
    rw [SimpleGraph.turanNumber_two]
    omega)
  rw [hn] at h
  exact ⟨s, hs, by omega⟩
