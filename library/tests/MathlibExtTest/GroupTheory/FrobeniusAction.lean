/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FrobeniusAction
import MathlibExt.GroupTheory.Frobenius
import Mathlib.Algebra.Module.PUnit
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for Frobenius permutation actions

* The symmetric group $S_3$ acting on three points is a Frobenius action.
* A group acting on itself by left multiplication is not, since its stabilizers are trivial.
* An action on a single point is not.
* The symmetric group $S_4$ acting on four points is not, since a transposition fixes two points.
* For finite $G$ and $X$, a Frobenius action supplies the hypotheses of Frobenius's theorem
  `MathlibExt.GroupTheory.FrobeniusWanted.GroupTheory.frobenius_kernel_isNormal`, so its kernel
  is a normal subgroup.
-/

namespace MathlibExtTest.GroupTheory.FrobeniusAction

open MulAction

/-- The symmetric group on three points: each point is fixed by the transposition of the other two,
and a permutation fixing two of the three points is the identity. -/
example : IsFrobenius (Equiv.Perm (Fin 3)) (Fin 3) := by
  refine ⟨inferInstance, inferInstance, fun x hb => ?_, by decide⟩
  have key : ∀ y : Fin 3, ∃ g : Equiv.Perm (Fin 3), g ≠ 1 ∧ g • y = y := by decide
  obtain ⟨g, hg, hgx⟩ := key x
  exact hg (Subgroup.mem_bot.1 (hb ▸ mem_stabilizer_iff.2 hgx))

/-- Left multiplication of a group on itself is not a Frobenius action: the stabilizer of the
identity is trivial. -/
example (G : Type*) [Group G] : ¬ IsFrobenius G G := by
  rintro ⟨-, -, hstab, -⟩
  refine hstab 1 ((Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_)
  simpa using mem_stabilizer_iff.1 hg

/-- An action on a single point is not a Frobenius action. -/
example (G : Type*) [Group G] : ¬ IsFrobenius G PUnit := by
  rintro ⟨h, -⟩
  exact not_nontrivial PUnit h

/-- The symmetric group on four points is not a Frobenius action: the transposition of `0` and `1`
fixes both `2` and `3`. -/
example : ¬ IsFrobenius (Equiv.Perm (Fin 4)) (Fin 4) := by
  rintro ⟨-, -, -, h⟩
  exact absurd (h (Equiv.swap 0 1) (by decide) 2 3 (by decide) (by decide)) (by decide)

/-- A Frobenius action is faithful. -/
example (G X : Type*) [Group G] [MulAction G X] (h : IsFrobenius G X) : FaithfulSMul G X :=
  h.faithfulSMul

/-- For finite `G` and `X`, a Frobenius action has a normal Frobenius kernel, by Frobenius's
theorem. -/
example (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (h : IsFrobenius G X) :
    ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = {1} ∪ {g : G | ∀ x : X, g • x ≠ x} := by
  have := h.faithfulSMul
  obtain ⟨hX, hT, hstab, hfix⟩ := h
  exact MathlibExt.GroupTheory.FrobeniusWanted.GroupTheory.frobenius_kernel_isNormal G X
    (Fintype.one_lt_card_iff_nontrivial.2 hX) hT.exists_smul_eq hstab hfix

end MathlibExtTest.GroupTheory.FrobeniusAction
