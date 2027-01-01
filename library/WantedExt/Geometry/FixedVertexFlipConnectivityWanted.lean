/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Analysis.Convex.SimplicialComplex.RegularTriangulationFlips

@[expose] public section

namespace WantedExt.Geometry.FixedVertexFlipConnectivityWanted

open Geometry.SimplicialComplex

variable {d : ℕ}

/-- **Fixed-vertex flip connectivity for regular triangulations.** For a finite
configuration $A\subseteq\mathbb R^d$, the graph of regular triangulations with
vertex set exactly $A$, joined by geometric bistellar flips, is connected. Thus
any two such triangulations can be joined by flips through regular triangulations
without inserting or deleting a vertex.

Lionel Pournin and Thomas M. Liebling, “Constrained paths in the flip-graph of
regular triangulations”, *Computational Geometry* 37 (2007), 134–140; locations in the
accepted manuscript, §§2–3, Theorem 8 and Corollary 9. -/
theorem_wanted fixedVertexFlipGraph_connected (A : Finset (Fin d → ℝ)) :
    (SimpleGraph.fromRel
      (fun T U : {K : Geometry.SimplicialComplex ℝ (Fin d → ℝ) //
          IsRegularWithVertices A K} =>
        IsGeometricBistellarFlip A T.val U.val)).Connected

end WantedExt.Geometry.FixedVertexFlipConnectivityWanted
