/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.CommutingOpposite

/-!
# Centrality of the commuting opposite action
-/

@[expose] public section

universe u v

namespace Module

variable (A : Type u) [Semiring A] (M : Type v) [AddCommMonoid M]
  [Module A M] [SMulCommClass A A M]

/-- The opposite action built from commuting scalar operators agrees with the original action. -/
theorem oppositeOfCommutingAction_isCentralScalar :
    letI := oppositeOfCommutingAction A M
    IsCentralScalar A M := by
  letI := oppositeOfCommutingAction A M
  exact ⟨fun a m => oppositeOfCommutingAction_smul A M (MulOpposite.op a) m⟩

end Module
