/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Defs.Unbundled

/-!
# Comparability graphs: definition

A comparability graph (a transitively orientable graph) is a simple graph whose edges are the
comparable pairs of some strict partial order on its vertex set.

The declaration name
`MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich.IsComparabilityGraph` is
preserved for existing callers.

Source:
M. C. Golumbic, H. Kaplan and R. Shamir, "Graph sandwich problems", Journal of Algorithms 19(3)
(1995), 449-473, doi:10.1006/jagm.1995.1047 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich

/-- `H` is a comparability graph: some strict partial order `r` on the vertices makes two
vertices adjacent exactly when they are comparable (`r` orients each edge transitively). -/
def IsComparabilityGraph {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ r : V → V → Prop, IsStrictOrder V r ∧ ∀ u v, H.Adj u v ↔ r u v ∨ r v u

end MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich
