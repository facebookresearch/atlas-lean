/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RunnerPairingBarriers
import Mathlib.Tactic

open MathlibExt.GameTheory.RunnerPairingBarriers

example : legal 1 (fun _ => 3) (fun i => i) id := by
  exact ⟨fun _ _ _ _ eq => eq, fun i hi => ⟨hi, by change i≤3; omega⟩⟩
