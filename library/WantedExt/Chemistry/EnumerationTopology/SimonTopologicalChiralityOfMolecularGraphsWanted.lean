/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.SpatialGraphModels

/-! # Simon's topological chirality of labelled $K_5$ and $K_{3,3}$ -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Simon's topological chirality theorem.** No polygonal embedding in $\mathbb{R}^3$ of the
complete graph $K_5$, or of the complete bipartite graph $K_{3,3}$, is topologically achiral
with labelled vertices: no homeomorphism of $\mathbb{R}^3$ isotopic to a reflection maps the
image of the embedding onto itself while fixing the point of every vertex.

Source: E. Flapan, W. R. Fletcher and R. Nikkuni, *Reduced Wu and generalized Simon invariants for
spatial graphs*, arXiv:1309.2886v2 (2014) (Introduction, p. 1), which states that for every
embedding of a non-planar graph, such as $K_5$ or $K_{3,3}$, in the three-sphere no
orientation-reversing homeomorphism of the three-sphere maps the graph onto itself while fixing
every vertex, crediting R. Nikkuni, *Completely distinguishable projections of spatial graphs*, J.
Knot Theory Ramifications 15 (2006), 11–19. The cited source does not state the form for
homeomorphisms of $\mathbb{R}^3$ isotopic to a reflection; it is part of the target statement to
prove here. -/
public theorem_wanted simon_topological_chirality :
    (∀ f : SpatialGraph (⊤ : SimpleGraph (Fin 5)), ¬ f.IsAchiralLabeled) ∧
    ∀ f : SpatialGraph (completeBipartiteGraph (Fin 3) (Fin 3)), ¬ f.IsAchiralLabeled

end WantedExt.Chemistry.EnumerationTopology
