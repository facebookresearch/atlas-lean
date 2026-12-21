/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.BordaCondorcetLoser

open MathlibExt.GameTheory.SocialChoice ArrowWanted CondorcetCycle

-- With two alternatives only the other alternative needs to beat the loser.
example {I : Type*} [Fintype I] (P : Profile (Fin 2) I) (h : MajorityPrefers P 1 0) :
    0 ∉ winners (fun x ↦ (bordaScore P x : ℤ)) := by
  apply notMem_bordaWinners_of_condorcetLoser
  intro b hb
  have : b = 1 := by omega
  exact this ▸ h
