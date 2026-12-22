/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.InstantRunoff

open MathlibExt.GameTheory.SocialChoice ArrowWanted InstantRunoff CondorcetCycle

-- A head-to-head tie permits either candidate, not neither.
example {P : Profile (Fin 2) (Fin 0)} : Wins P {0, 1} 0 := by
  apply Wins.final _ _ (by decide)
  simp [MajorityPrefers, supporters]

example {P : Profile (Fin 2) (Fin 0)} : Wins P {0, 1} 1 := by
  rw [Finset.pair_comm]; apply Wins.final _ _ (by decide)
  simp [MajorityPrefers, supporters]
