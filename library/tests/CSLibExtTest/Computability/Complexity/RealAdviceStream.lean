/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.RealAdviceStream
meta import CSLibExt.Computability.Complexity.RealAdviceStream

open Cslib.Complexity.RealAdvice

-- The reader can be tested exactly on rationals: digits 6,3,0,6 and then zeros.
private def c : ℚ := 6/8 + 3/64 + 6/4096
#guard probe 0 c = (some true, 4)
#guard probe 1 c = (some false, 8)
#guard probe 2 c = (none, 10)
#guard probe 3 c = (some true, 14)
-- Row zero uses addresses 0,1,4; row one uses 2,3. An absent slot is not a false bit.
#guard recover c 0 3 = ([true, false], 28)
#guard recover c 1 2 = ([true], 24)
#guard recover c 8 0 = ([], 0)

-- The empty unary input needs neither a digit oracle nor a preloaded advice tape.
example : ∃ m : BSS.Machine 1 6, m.runFrom (BSS.Configuration.init []) 11 = .halted [1] := by
  obtain ⟨m,hm⟩ := unary_machine (fun i ↦ decide (i = 0))
  exact ⟨m, by simpa using hm 0⟩
