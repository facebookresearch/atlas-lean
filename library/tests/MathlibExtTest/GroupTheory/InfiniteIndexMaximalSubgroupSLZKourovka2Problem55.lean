/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InfiniteIndexMaximalSubgroupSLZKourovka2Problem55

/-!
# Tests for infinite-index maximal subgroups of the integral special linear group

Check the statement at its lower endpoint and, in arbitrary rank, rule out a finite-index
witness for the same maximal subgroup.
-/

open MathlibExt.GroupTheory.InfiniteIndexMaximalSubgroupSLZKourovka2Problem55Wanted

example : ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), IsCoatom M ∧ M.index = 0 :=
  specialLinearIntegersHasInfiniteIndexMaximalSubgroup_holds 2 le_rfl

example (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ), IsCoatom M ∧ ¬ M.FiniteIndex := by
  obtain ⟨M, hM, hi⟩ := specialLinearIntegersHasInfiniteIndexMaximalSubgroup_holds n hn
  exact ⟨M, hM, fun hfin => hfin.index_ne_zero hi⟩
