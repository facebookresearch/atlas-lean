/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import WantedExt.GraphTheory.HillConjectureForCompleteGraphCrossingNumbersWanted

/-! # Graph embeddings in the Euclidean and real projective planes -/

@[expose] public section

namespace WantedExt.Geometry.GraphEmbeddingsInTwoPlanes

open MathlibExt.GraphTheory.HillConjectureForCompleteGraphCrossingNumbersWanted

universe u

/-- **Graph embeddings in the plane and projective plane.** For a finite simple graph `G`,
`GraphEmbeddingInTwoPlanes G false` is the type of embeddings in the Euclidean plane,
and `GraphEmbeddingInTwoPlanes G true` is the type of embeddings in the real projective plane.
Each consists of an injective assignment of vertex points and one simple arc for each unordered
edge. The two arc endpoints are the two assigned vertex points, in either order. No other
vertex point lies on the arc, and the traces of distinct edges intersect only at assigned
points of shared vertices. There is no requirement that the complementary regions be discs.

The Euclidean case uses `PlaneArc` and its `trace`; the projective case uses continuous
injective maps of the same closed interval into `Projectivization ℝ (Fin 3 → ℝ)` with
its quotient topology. Finiteness is retained as in the graph setting; the incidence
conditions themselves also make sense without it.

Source: R. Fulek and J. Pach, *Thrackles: An Improved Upper Bound*, GD 2017 proceedings,
LNCS 10692 (2018), §§1–2, pp. 160–161, <https://doi.org/10.1007/978-3-319-73915-1_14>. -/
def GraphEmbeddingInTwoPlanes {V : Type u} [_hfinite : Finite V] (G : SimpleGraph V)
    (projective : Bool) : Type u :=
  let embeddingData {S A : Type} (pointAt : A → EdgeParameter → S) (trace : A → Set S) :=
    {D : (V ↪ S) × (G.edgeSet → A) //
      (∀ e : G.edgeSet, s(pointAt (D.2 e) parameterZero, pointAt (D.2 e) parameterOne) =
        Sym2.map D.1 e.val) ∧
      (∀ (e : G.edgeSet) (v : V), D.1 v ∈ trace (D.2 e) → v ∈ e.val) ∧
      ∀ e f : G.edgeSet, e ≠ f → trace (D.2 e) ∩ trace (D.2 f) ⊆
        {p | ∃ v : V, v ∈ e.val ∧ v ∈ f.val ∧ D.1 v = p}}
  match projective with
  | false => embeddingData (fun a : PlaneArc => a.path) PlaneArc.trace
  | true =>
    embeddingData (A := {p : C(EdgeParameter, Projectivization ℝ (Fin 3 → ℝ)) //
      Function.Injective p}) (fun a => a.val) (fun a => Set.range a.val)

end WantedExt.Geometry.GraphEmbeddingsInTwoPlanes
