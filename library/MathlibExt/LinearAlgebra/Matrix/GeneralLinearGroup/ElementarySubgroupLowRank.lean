/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup

/-!
# Triviality of the finite elementary subgroup

There are no elementary generators when the index type has at most one element.
Over a nontrivial ring, two distinct indices give a nonidentity elementary generator.
-/

public section

namespace Matrix.GeneralLinearGroup

variable (n R : Type*) [DecidableEq n] [Fintype n] [Ring R]

/-- With at most one index there are no off-diagonal elementary generators. -/
lemma elementarySubgroup_eq_bot_of_subsingleton [Subsingleton n] :
    elementarySubgroup n R = ⊥ := by
  apply le_antisymm _ bot_le
  rw [elementarySubgroup, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, _, _⟩
  exact (hij (Subsingleton.elim i j)).elim

/-- Over a nontrivial ring the elementary subgroup is trivial exactly when there are no
pairs of distinct indices. -/
lemma elementarySubgroup_eq_bot_iff [Nontrivial R] :
    elementarySubgroup n R = ⊥ ↔ Subsingleton n := by
  constructor
  · intro h
    constructor
    intro i j
    by_contra hij
    have hmem := elementary_mem_elementarySubgroup i j hij (1 : R)
    rw [h, Subgroup.mem_bot] at hmem
    have hentry := congrArg (fun g : GL n R => (g : Matrix n n R) i j) hmem
    simp [Matrix.one_apply_ne hij] at hentry
  · intro hn
    let _ : Subsingleton n := hn
    exact elementarySubgroup_eq_bot_of_subsingleton n R

end Matrix.GeneralLinearGroup
