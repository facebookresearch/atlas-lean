/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.ComputerScience.EdgeStretchWanted

open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree)
open scoped BigOperators

/-- Edge stretch is one plus the length of the unique tree path divided by the edge length.
Lengths on graph edges are represented by a function on unordered vertex pairs. The input may
be any unordered vertex pair `e`; its stretch is `1` when its assigned length `ℓ e` is zero,
since real division by zero gives zero. -/
noncomputable def edgeStretch {V : Type*} {G : SimpleGraph V} (T : G.Subgraph)
    (hT : IsSpanningTree T) (ℓ : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  let htree : T.spanningCoe.IsTree :=
    (SimpleGraph.Iso.isTree_iff (T.spanningCoeEquivCoeOfSpanning hT.1)).mpr hT.2
  let p := Classical.choose (htree.existsUnique_path e.out.1 e.out.2).exists
  1 + (p.edges.map ℓ).sum / ℓ e

open Classical in
/-- A low-stretch spanning tree has positive edge lengths and weights, factor at least one,
and weighted stretch sum over all graph edges at most that factor times the sum of the weights
over all graph edges. -/
noncomputable def IsLowStretch {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : G.Subgraph) (hT : IsSpanningTree T) (ℓ w : Sym2 V → ℝ) (γ : ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 < ℓ e) ∧
  (∀ e ∈ G.edgeFinset, 0 < w e) ∧ 1 ≤ γ ∧
  (∑ e ∈ G.edgeFinset, w e * edgeStretch T hT ℓ e) ≤
    γ * ∑ e ∈ G.edgeFinset, w e

end MathlibExt.ComputerScience.EdgeStretchWanted
