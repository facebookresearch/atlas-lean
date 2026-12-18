/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PivotalityForcesQuery

open StatMech.OSSS Finset
open scoped BigOperators

open StatMech Convexity

-- At p = 1/2 the sign normalization factor is exactly one.
example {E : Type*} [Fintype E] [DecidableEq E] (f : ConfigSpace E → Bool)
    (D : StdSimplex ℝ (DecisionTree E)) (ok : ∀ T ∈ D.weights.support, T.Computes f) (i : E) :
    infl (bernoulliWeight (1 / 2)) (fun x => if f x then (1 : ℝ) else 0) i ≤
      D.weights.sum fun T w => w * reveal (bernoulliWeight (1 / 2)) T i :=
  (pivotality_le_query_probability ⟨1 / 2,by constructor <;> norm_num⟩ f D ok i).1
