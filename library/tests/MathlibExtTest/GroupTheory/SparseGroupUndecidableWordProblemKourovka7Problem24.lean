/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseGroupUndecidableWordProblemKourovka7Problem24

open MathlibExt.GroupTheory.SparseGroupUndecidableWordProblemKourovka7Problem24Wanted
open MathlibExt.GroupTheory.WordProblemSolvableShared
open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted

example : ∃ (G : Type) (_ : Group G) (n : ℕ) (φ : FreeGroup (Fin n) →* G),
    Function.Surjective φ ∧
      {V : Subgroup (FreeGroup ℕ) | IsFullyInvariant V ∧
        (⨅ f : FreeGroup ℕ →* G, f.ker) ≤ V}.Countable ∧
      ¬ WordProblemSolvable φ :=
  sparseGroupUndecidableWordProblem_holds
