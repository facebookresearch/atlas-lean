/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErasedClockPhaseObstruction
import Mathlib.Tactic

/-! # Clock parity hidden by a missing read

Source: The window observation is defined here and the obstruction is proved here. -/

namespace ErasedClockPhaseObstructionTest
open MathlibExt.Combinatorics.ErasedClockPhaseObstruction

example (x : ℕ → Bool) : window x 3 4 (2 : Fin 3) = x 6 := rfl

end ErasedClockPhaseObstructionTest
