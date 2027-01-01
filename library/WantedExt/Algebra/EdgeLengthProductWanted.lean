/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

public section

open scoped BigOperators

namespace WantedExt.Algebra.EdgeLengthProductWanted

open Classical in
/-- **Product of the edge lengths on polynomial roots.** Let $P$ be a nonconstant
complex polynomial and $G=(V,E)$ a simple undirected graph on a subset of its
distinct roots. Its edge-length product is $L(G)=\prod_{\{u,v\}\in E}|u-v|$,
where $|u-v|$ is the complex modulus of the difference. Each unordered edge
contributes once, regardless of the multiplicities of its endpoints. The empty
product is $1$.

Source: P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*,
arXiv:1606.06572v1, Theorem 3 and the preceding paragraph, p. 2. -/
def_wanted edgeLengthProduct (P : Polynomial ℂ) (_hP : 0 < P.natDegree)
    (V : Finset ℂ) (_hV : V ⊆ P.roots.toFinset) (G : SimpleGraph ↥V) :
    { L : ℝ // L = ∏ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : ↥V → ↥V → ℝ), dist_comm⟩ e }

end WantedExt.Algebra.EdgeLengthProductWanted
