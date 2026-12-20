/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.DirectedUnion
import Mathlib.Topology.MetricSpace.Bounded

/-! # Tests of the comparison for directed subspaces -/

open CategoryTheory Limits AlgebraicTopology

-- Closed balls exhaust the real line. The stages need not be open.
private def balls : ℝ →o Set (TopCat.of ℝ) where
  toFun r := Metric.closedBall (0 : ℝ) r
  monotone' _ _ h := Metric.closedBall_subset_closedBall h

example (G : AddCommGrpCat.{0}) (n : ℕ) :
    IsIso (colimit.desc _ (((singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj G).mapCocone
      (TopCat.subspaceCocone balls))) :=
  isIso_singularHomology_directedUnion balls (fun _ hK => hK.isBounded.subset_closedBall 0) G n

-- On each stage the comparison is the homology map of the actual inclusion.
example (G : AddCommGrpCat.{0}) (n : ℕ) (r : ℝ) :
    let F := (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj G
    colimit.ι (TopCat.subspaceDiagram balls ⋙ F) r ≫
      colimit.desc _ (F.mapCocone (TopCat.subspaceCocone balls)) =
        F.map (TopCat.subspaceIncl (balls r)) :=
  colimit.ι_desc ..
