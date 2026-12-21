/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.IncidenceTotalUnimodularity
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Instances of the total unimodularity of directed and undirected incidence matrices. -/

open MathlibExt.Combinatorics.Graph SimpleGraph

namespace IncidenceTotalUnimodularityTest

-- Two parallel arcs from `0` to `1` and a loop at `1`, whose column is zero.
example :
    (ArcNetwork.incidenceMatrix (![0, 0, 1] : Fin 3 → Fin 2) ![1, 1, 1]).IsTotallyUnimodular :=
  (isTotallyUnimodular_incidenceMatrix_and_incMatrix_iff_isBipartite
    (![0, 0, 1] : Fin 3 → Fin 2) ![1, 1, 1] (⊥ : SimpleGraph (Fin 1))).1

-- The path on four vertices is bipartite, so its incidence matrix is totally unimodular.
example : (((pathGraph 4).incMatrix ℝ).submatrix id
    ((↑) : (pathGraph 4).edgeSet → Sym2 (Fin 4))).IsTotallyUnimodular :=
  (isTotallyUnimodular_incidenceMatrix_and_incMatrix_iff_isBipartite
    (id : Fin 1 → Fin 1) id (pathGraph 4)).2.mpr (IsBipartite.pathGraph 4)

-- The triangle has a closed walk of length three, so it is not bipartite, and its incidence
-- matrix is not totally unimodular.
example : ¬(((⊤ : SimpleGraph (Fin 3)).incMatrix ℝ).submatrix id
    ((↑) : (⊤ : SimpleGraph (Fin 3)).edgeSet → Sym2 (Fin 3))).IsTotallyUnimodular := by
  rw [(isTotallyUnimodular_incidenceMatrix_and_incMatrix_iff_isBipartite
    (id : Fin 1 → Fin 1) id (⊤ : SimpleGraph (Fin 3))).2]
  intro h
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  have h3 := isBipartite_iff_forall_walk_even_length.mp h 0
    (.cons h01 (.cons h12 (.cons h20 .nil)))
  have h3' : Even 3 := by simpa using h3
  exact absurd h3' (by decide)

end IncidenceTotalUnimodularityTest
