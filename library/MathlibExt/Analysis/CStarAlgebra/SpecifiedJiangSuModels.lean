/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`lean/OAI/Analysis/JiangSu/Model.lean` and
`lean/OAI/Analysis/TracialSplitting/FaithfulRepresentations.lean`
(openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels.Choices
public import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels.Limit
public import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels.Spatial

/-! # The specified Jiang–Su limit and spatial products -/

noncomputable section

namespace SpecifiedJiangSuModelsWanted

universe u v

/-- Construct the specified Jiang–Su inductive limit and the spatial tensor models.
The stages are the endpoint-restricted prime dimension-drop algebras, starting at `(2,3)`.
`SourceChoices` records only existence proofs: admissible multiplicities and unitary paths are
fixed by classical choice. `step_apply` prescribes the lower, upper and middle eigenpaths, the
source's endpoint reindexings and permutation-unitary conjugation. `norm_mk`, `stage_apply` and
`limit_carrier` prescribe the bounded-family quotient, eventual tails and norm-closed limit.
The spatial carriers are the closed tensor-action ranges on the actual state-GNS Hilbert sums;
the nonunital carriers are the closed coefficient ideals in the unitized spatial product.
The unital factors carry partial orders making them star-ordered rings, as in the source.
The complex unitization and the Jiang–Su limit use their spectral orders.
`UnitalAbsorbs` and `NonunitalAbsorbs` define absorption by complex star-algebra equivalence onto
these whole carriers. No assertion of absorption for arbitrary algebras is made.

Primary mathematical source: X. Jiang and H. Su, “On a simple unital projectionless
C*-algebra”, American Journal of Mathematics 121 (1999), 359–413, for the inductive-limit
construction from prime dimension-drop algebras. The start at `(2,3)`, the prime multiplier
bounds `k ≥ 4q` and `l ≥ 4p`, and the explicit reindexings specify the formalization below;
this statement does not identify those particular choices with choices in the paper.
The state-GNS spatial tensor models are credited separately to the formalization references.

Formalization references: `OAI.OriginalJiangSu` and `OAI.ActualSpatial` in
openai/math at commit 3344da59991ed94f9ba711217b29c1d760badfa6,
`lean/OAI/Analysis/JiangSu/Model.lean`,
lines 2628–2726, 2788–3005, 3270–3316, 3409–3756 and 3768–4057;
the state-GNS index and representation are in `TracialSplitting/FaithfulRepresentations.lean`
at the same revision. The assembly parameters record missing construction data, rather than an
alternative presentation; every algebra, norm, embedding and tensor carrier is prescribed. -/
public def specifiedJiangSuModels : SpecifiedModels.{u, v} where
  choices := sourceChoices
  system := inductiveModel sourceChoices
  spatial A D := ActualSpatial.unitalModel A D
  nonunital A D := ActualSpatial.nonunitalModel (ActualSpatial.unitalModel (Unitization ℂ A) D)

end SpecifiedJiangSuModelsWanted
