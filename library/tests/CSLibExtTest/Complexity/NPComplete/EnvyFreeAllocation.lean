/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnvyFreeAllocation
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # SAT reduces to envy-free allocation: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.EnvyFreeAllocation

-- The reduction, in the form stated for the problem.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec envyFreeAllocationDec :=
  satDec_polyManyOneRed_envyFreeAllocation

-- With the Cook-Levin theorem, every NP language reduces to the problem.
example (L : Cslib.Complexity.DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L envyFreeAllocationDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL)
    satDec_polyManyOneRed_envyFreeAllocation

-- The instance the reduction builds from the PARTITION instance `[1, 1]`: giving one good to each
-- player is envy-free.
example : EnvyFreeAllocationFeasible ((2, [[1, 1], [1, 1]]) : EnvyFreeAllocationInstance) :=
  ⟨fun g => ⟨g.1, g.2⟩, by unfold bundleUtility utility; decide⟩

-- The instance it builds from the PARTITION instance `[1, 2]`, which has no equal split: the
-- total value `3` is odd, so the two bundles have different values, and the player with the
-- lower one envies the other.
example : ¬ EnvyFreeAllocationFeasible ((2, [[1, 2], [1, 2]]) : EnvyFreeAllocationInstance) := by
  unfold EnvyFreeAllocationFeasible bundleUtility utility; decide

#print axioms satDec_polyManyOneRed_envyFreeAllocation

end
