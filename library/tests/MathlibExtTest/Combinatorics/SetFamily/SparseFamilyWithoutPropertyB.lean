/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.SparseFamilyWithoutPropertyB

namespace MathlibExt.GraphTheory.ErdosProblem1022Wanted

example : constantBelowTwo := constantBelowTwo_holds

example : ¬ mainPositive := mainPositive_refuted

example : disprovedMain := mainPositive_refuted

/-- The constant `2` does not force property B, also for sets with at least `100` elements. -/
example : ¬ SparseImpliesPropertyB 100 2 := fun h ↦ (constantBelowTwo_holds 100 2 h).false

end MathlibExt.GraphTheory.ErdosProblem1022Wanted
