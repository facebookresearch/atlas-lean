/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity

/-! # Segment representations of PURE-`k`-DIR graphs -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PureKDirGraphRecognition

/-- `H` is a PURE-`k`-DIR graph: there are slopes `s j` (`j : Fin k`) and, for each vertex `v`, a
non-degenerate closed segment from `a v` to `b v` whose slope is `s (c v)`, such that segments of
distinct vertices with the same slope are disjoint, and two distinct vertices are adjacent in `H`
exactly when their segments intersect. -/
def IsPureKDirGraph (k : ℕ) {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (s : Fin k → ℝ) (a b : Fin n → ℝ × ℝ) (c : Fin n → Fin k),
    (∀ v, (a v).1 < (b v).1 ∧ (b v).2 - (a v).2 = s (c v) * ((b v).1 - (a v).1)) ∧
      (∀ u v, u ≠ v → s (c u) = s (c v) →
        SimpleGraph.Segment (a u) (b u) ∩ SimpleGraph.Segment (a v) (b v) = ∅) ∧
      ∀ u v, u ≠ v →
        (H.Adj u v ↔
          (SimpleGraph.Segment (a u) (b u) ∩ SimpleGraph.Segment (a v) (b v)).Nonempty)

end MetaMathlibExt.Complexity.NPComplete.PureKDirGraphRecognition
