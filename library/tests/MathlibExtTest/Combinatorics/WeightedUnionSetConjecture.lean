/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedUnionSetConjecture

namespace MathlibExt.Combinatorics.WeightedUnionSet

/-- The weighted union-set conjecture is proved false and available under its name. -/
example : ¬ WeightedUnionSetConjecture := weightedUnionSetConjecture_refuted

/-- For every `ε > 0` there is an admissible weight in which every element carries less than an
`ε`-fraction of the total weight. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (w : Finset V → ℝ),
      Admissible w ∧
        ∀ x : V, ∑ A ∈ Finset.univ.filter (fun A : Finset V => x ∈ A), w A < ε * ∑ A, w A :=
  weighted_union_set_false ε hε

end MathlibExt.Combinatorics.WeightedUnionSet
