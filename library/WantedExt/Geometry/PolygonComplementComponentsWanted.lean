/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Geometry.PolygonComplementComponents
public import MathlibExt.Geometry.SegmentVisibilitySharedDefs

/-!
# The upper component bound for a simple polygon

For cyclically indexed vertices in the real plane, the polygon boundary is the union of the
closed segments joining each vertex to its successor.
-/

public section

namespace EuclideanGeometry

open MathlibExt.Geometry.SegmentVisibilityShared

/-- **The complement of a simple polygon has at most two connected components.** Let
$v_0,\ldots,v_{n-1}$ be vertices in $\mathbb R^2$, indexed modulo $n$, and write
$E_i=[v_i,v_{i+1}]$ for the closed edge to the next vertex. Suppose $n\ge3$ and
$v_i\ne v_{i+1}$ for every $i$. For distinct $i,j$, suppose that $E_i\cap E_j=\{v_j\}$
if $j=i+1$, that $E_i\cap E_j=\{v_i\}$ if $i=j+1$, and that $E_i\cap E_j=\varnothing$
otherwise. Then the subspace $\mathbb R^2\setminus\bigcup_{i=0}^{n-1}E_i$ has at most two
connected components.

Source: J. Erickson, *Simple Polygons* (2023), §1.2, Lemma ≤2, p. 3. -/
public theorem_wanted simplePolygon_complement_components_le_two {n : ℕ}
    {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    ENat.card (ConnectedComponents ↥(⋃ i, edge v i)ᶜ) ≤ 2

end EuclideanGeometry
