/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeMetabelianSameDistribution

/-!
# Tests for word distributions

The empty basis has only the identity word. The refutation, in contrast, implies
that the proposed equivalence fails for some positive rank.
-/

open MathlibExt.GroupTheory.FreeMetabelianSameDistributionKourovka19Problem94Wanted

example : ∃ n > 0, ∃ w v : FreeGroup (Fin n),
    ¬ (SameDistribution w v ↔
      ∃ e : MulAut (FreeMetabelian n), e (QuotientGroup.mk w) = QuotientGroup.mk v) := by
  classical
  by_contra! h
  apply sameDistributionIffAutomorphic_refuted
  intro n w v
  cases n with
  | zero =>
    rw [Subsingleton.elim w 1, Subsingleton.elim v 1]
    exact iff_of_true (fun _ _ _ _ _ => rfl) ⟨MulEquiv.refl _, rfl⟩
  | succ n => exact h _ (Nat.succ_pos _) w v
