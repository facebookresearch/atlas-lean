/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DeterministicAverageChannelCode

open InformationTheory

-- Applies to randomized decisions even when distinct messages use the same input law.
example (p : PMF Bool) (W : Bool → PMF Bool) (D : Bool → PMF (Fin 2)) :=
  deterministic_average_channel_code (by decide : 0 < 2) W (fun _ => p) D
