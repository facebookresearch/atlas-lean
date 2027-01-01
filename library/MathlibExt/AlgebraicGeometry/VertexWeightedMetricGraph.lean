/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.StarMetric
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Models
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Legs
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Topology
public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Euler

/-!
# Realizing a vertex-weighted metric graph

The finite core is the endpoint quotient with its path metric. Its local arms determine
valence; inserting and suppressing vertices realizes any prescribed finite model. Attaching
rays preserves distances on the core and does not change the genus contribution of the edges.

## References

* [M. Baker, *Specialization of linear systems from curves to graphs*
  (§1, pp. 616–618)][baker2008specialization] (not read; unverified).
* [M. Baker, S. Payne and J. Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics
  on curves* (§§5.1–5.2)][bakerpaynerabinoff2016metrics], for the surrounding skeletal and
  tropical metric setting. Section 3.1 treats admissible formal schemes, not the abstract
  metric graph construction proved here.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph

open scoped NNReal

/-- Construct the abstract vertex-weighted metric graph of a finite nonempty connected
multigraph with positive real edge lengths: its compact connected interval quotient with
shortest-path metric, every finite nonempty model, subdivision-independent first Betti
number, and any finite family of infinite legs, with noncompactness for a positive leg
count. On each leg realization, every natural-valued weighting of finite support in the
core has total genus equal to this same core's first Betti number plus its finite weight
sum (`MetricGraphConstruction.weighted_total_genus`). The Betti number is computed from
the bounded edges and vertices of any presentation of that core; legs do not enter either
formula. Models are required to be nonempty, including for a circle; loops, parallel
edges, and a singleton core are allowed.

Sources: Matthew Baker, *Specialization of linear systems from curves to graphs*,
Algebra & Number Theory 2 (2008), §1, pp. 616–618, doi:10.2140/ant.2008.2.613;
Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization,
and metrics on curves*, Algebraic Geometry 3 (2016), §3.1, pp. 72–73,
doi:10.14231/AG-2016-004. -/
public def vertexWeightedMetricGraph (G : WeightedMultigraph) : MetricGraphConstruction G where
  Point := Realization G
  metric := Realization.metric
  presentation := Realization.presentation G
  compact := (Realization.presentation G).compactSpace
  connected := by
    let pathConnected := (Realization.presentation G).pathConnectedSpace
    infer_instance
  valence_exists := (Realization.presentation G).has_valence
  vertices_model := (Realization.presentation G).isModel_vertices
  model_exists := (Realization.presentation G).presents_model
  model_independent _ Q := (Realization.presentation G).betti_eq Q
  euler_characteristic := G.betti_int
  legs _ a := RaySpace.realization a
    ⟨G, Realization G, Realization.metric, ⟨Realization.presentation G⟩,
      ⟨IsometryEquiv.refl (Realization G)⟩⟩
  weighted_total_genus _ _ _ := rfl

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph
