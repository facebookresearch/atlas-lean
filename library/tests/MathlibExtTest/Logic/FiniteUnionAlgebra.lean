/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.FiniteUnionAlgebra
import Mathlib.Tactic

/-!
# Tests for the algebra of sets of finite sets of natural numbers under union

The product of `{{0}}` and `{{1}}` is `{{0, 1}}`; `{1}` lies in the residual of `{{0}}` into
`{{0, 1}}` and `{2}` does not; `{∅}` is a two-sided unit for the multiplication; the residual is
the residual of the multiplication; and the implication is the Boolean implication of the powerset.
-/

namespace MathlibExtTest.Logic.FiniteUnionAlgebra

open MathlibExt.Logic.BunchedImplications

-- Pointwise union of `{{0}}` and `{{1}}`.
example : finiteUnionAlgebra.mul {{0}} {{1}} = {{0, 1}} := by
  simp only [finiteUnionAlgebra, Set.image2_singleton]
  rfl

-- `{1} ∪ {0} = {0, 1}`, so `{1}` lies in the residual of `{{0}}` into `{{0, 1}}`.
example : ({1} : Finset ℕ) ∈ finiteUnionAlgebra.residual {{0}} {{0, 1}} := by
  simp only [finiteUnionAlgebra, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  decide

-- `{2} ∪ {0} ≠ {0, 1}`, so `{2}` does not lie in that residual.
example : ({2} : Finset ℕ) ∉ finiteUnionAlgebra.residual {{0}} {{0, 1}} := by
  simp only [finiteUnionAlgebra, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  decide

-- `{∅}` is a right unit.
example (X : Set (Finset ℕ)) : finiteUnionAlgebra.mul X finiteUnionAlgebra.unit = X := by
  simp [finiteUnionAlgebra]

-- `{∅}` is a left unit.
example (X : Set (Finset ℕ)) : finiteUnionAlgebra.mul finiteUnionAlgebra.unit X = X := by
  simp [finiteUnionAlgebra]

-- The residual is the residual of the multiplication.
example (X Y Z : Set (Finset ℕ)) :
    finiteUnionAlgebra.mul X Y ⊆ Z ↔ X ⊆ finiteUnionAlgebra.residual Y Z := by
  simp only [finiteUnionAlgebra, Set.image2_subset_iff]
  rfl

-- The implication is the Boolean implication of the powerset of `Finset ℕ`.
example (X Y : Set (Finset ℕ)) : finiteUnionAlgebra.imp X Y = X ⇨ Y := by
  simp [finiteUnionAlgebra, himp_eq, Set.union_comm]

end MathlibExtTest.Logic.FiniteUnionAlgebra
