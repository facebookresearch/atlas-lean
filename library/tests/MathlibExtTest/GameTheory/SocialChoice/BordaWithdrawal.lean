/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BordaWithdrawal

open MathlibExt.GameTheory.SocialChoice
open ArrowWanted (Profile)

-- Candidate zero beats two before withdrawal, but loses their comparison afterwards.
example : ∃ P : Profile (Fin 4) (Fin 9), bordaScore P 2 < bordaScore P 0 ∧
    let R := restrictProfile P ({0, 1, 2} : Finset (Fin 4))
    bordaScore R ⟨0, by decide⟩ < bordaScore R ⟨2, by decide⟩ := by
  obtain ⟨P, h, k⟩ := BordaWithdrawal.exists_reversal_after_last_withdraws
  exact ⟨P, h (by decide : (0 : Fin 4) < 2), k (a := ⟨0, by decide⟩) (b := ⟨2, by decide⟩)
    (by decide)⟩
