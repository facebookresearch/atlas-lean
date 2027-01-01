/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.BDD.Renaming

/-!
# Tests for variable renaming of binary decision diagrams

The renamed assignment reads each renamed variable from its new name and leaves the other
variables alone, for one and for two renamed variables. The diagram testing $x_1$ is a renaming
of the diagram testing $x_0$ along $x_0 \mapsto x_1$, and two renamings of the same diagram are
equal, by Bryant's canonicity theorem.
-/

open Cslib.Logic.LegacyPL

namespace CSLibExtTest.Logics.Propositional.BDDRenamingTests

-- A renamed variable is read from its new name.
example (σ : ℕ → Bool) : BDD.renameAssignment [0] [1] rfl (by decide) σ 0 = σ 1 := rfl

-- A variable that is not renamed keeps its value.
example (σ : ℕ → Bool) : BDD.renameAssignment [0] [1] rfl (by decide) σ 2 = σ 2 := rfl

-- Two variables are renamed at once: `0 ↦ 2` and `1 ↦ 3`.
example (σ : ℕ → Bool) :
    BDD.renameAssignment [0, 1] [2, 3] rfl (by decide) σ 0 = σ 2 ∧
      BDD.renameAssignment [0, 1] [2, 3] rfl (by decide) σ 1 = σ 3 :=
  ⟨rfl, rfl⟩

-- The diagram testing `x₀` depends only on `x₀`.
private theorem dependsOnly_zero (σ τ : ℕ → Bool) (h : ∀ x ∈ [0], σ x = τ x) :
    (BDD.node 0 (.leaf false) (.leaf true)).eval σ =
      (BDD.node 0 (.leaf false) (.leaf true)).eval τ := by
  simp [BDD.eval, h 0 (by simp)]

-- The diagram testing `x₁` is a renaming of the diagram testing `x₀` along `x₀ ↦ x₁`.
example : BDD.IsRenaming [0] [1] rfl (by decide) (.node 0 (.leaf false) (.leaf true))
    dependsOnly_zero (.node 1 (.leaf false) (.leaf true)) := by
  refine ⟨by simp [BDD.IsROBDD, BDD.OrderedFrom, BDD.Reduced], fun σ ↦ ?_⟩
  rfl

-- Two renamings of the same diagram along the same lists are equal.
example {v w : List ℕ} {hlen : v.length = w.length} {hnodup : (v ++ w).Nodup} {t r₁ r₂ : BDD}
    {ht : ∀ σ τ : ℕ → Bool, (∀ x ∈ v, σ x = τ x) → t.eval σ = t.eval τ}
    (h₁ : BDD.IsRenaming v w hlen hnodup t ht r₁) (h₂ : BDD.IsRenaming v w hlen hnodup t ht r₂) :
    r₁ = r₂ :=
  (BDD.eq_iff_eval_eq h₁.1 h₂.1).2 fun σ ↦ (h₁.2 σ).trans (h₂.2 σ).symm

end CSLibExtTest.Logics.Propositional.BDDRenamingTests
