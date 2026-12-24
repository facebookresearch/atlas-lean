/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KColorableInducedSubgraph

/-!
# Tests for fixed-color induced subgraphs
-/

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.KColorableInducedSubgraph

-- A verifier for the induced bipartite subgraph problem.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ x, kColorableInducedSubgraphDec 2 x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) :=
  (kColorableInducedSubgraph_npComplete 2 (by decide)).1

-- The three-color variant reduces to the independent set case.
example : Cslib.CookLevin.PolyManyOneRed
    (kColorableInducedSubgraphDec 3) (kColorableInducedSubgraphDec 1) :=
  (kColorableInducedSubgraph_npComplete 1 (by decide)).2 _
    (kColorableInducedSubgraph_npComplete 3 (by decide)).1
