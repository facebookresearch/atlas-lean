/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomRestrictionInfluence

open BooleanCube Finset
open scoped BigOperators

-- In dimension zero the restriction has no coordinates and its total influence stays zero.
open Convexity in
example (f : BoolCube 0 → ℝ) (μ : StdSimplex ℝ (Finset (Fin 0))) :
    (∑ J, μ.weights J * 𝔼 z : BoolCube 0,
      boolTotalInfluence (fun x => f (fun i => if i ∈ J then x i else z i))) = 0 := by
  simpa using (random_restriction_influence f μ 0 (fun i => i.elim0)).2
