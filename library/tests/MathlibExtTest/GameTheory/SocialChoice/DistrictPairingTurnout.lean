/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DistrictPairingTurnout
import Mathlib.Tactic

open MathlibExt.GameTheory.DistrictPairingTurnout

example : fits (Equiv.refl (Fin 1)) (fun _ => false) 1 (fun _ => 0) (fun _ => 1) := by
  intro i; norm_num
