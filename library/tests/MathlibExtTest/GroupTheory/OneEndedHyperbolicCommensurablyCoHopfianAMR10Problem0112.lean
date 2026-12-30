/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OneEndedHyperbolicCommensurablyCoHopfianAMR10Problem0112

namespace MathlibExtTest.GroupTheory.OneEndedHyperbolicCommensurablyCoHopfianAMR10Problem0112

open MathlibExt.GroupTheory.OneEndedHyperbolicCommensurablyCoHopfianAMR10Problem0112Wanted

example :
    ∃ (Γ : Type) (_ : Group Γ), Group.IsHyperbolic Γ ∧ IsOneEnded Γ ∧
      ∃ H K : Subgroup Γ, H ≠ K ∧ Nonempty (H ≃* K) := by
  obtain ⟨Γ, grp, hyp, ends, H, K, hH, hK, equiv⟩ :=
    oneEndedHyperbolicFiniteIndexIsoInfiniteIndex_holds
  exact ⟨Γ, grp, hyp, ends, H, K, fun eq => hH.index_ne_zero (eq ▸ hK), equiv⟩

end MathlibExtTest.GroupTheory.OneEndedHyperbolicCommensurablyCoHopfianAMR10Problem0112
