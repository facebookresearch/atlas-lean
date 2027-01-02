/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.PollardRhoFloyd

open Cslib.Crypto.PollardRho Polynomial

-- The first comparison is 6 versus 0. The negative difference gives a proper factor
-- even though the two iterates agree modulo both 3 and its cofactor 9 / 3.
example : factorOutput 9 (orbit (X + 3) 9 3) = (3, 3) := by
  obtain ⟨_, _, h⟩ := pollardRhoFloyd
  have hdet := (h 9 3 (by decide) (by decide) (by decide) (by decide) Unit
    (fun _ => X + 3) (fun _ => 3)).1 ()
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hj, hjt, _⟩ := hdet
  let x := orbit (X + 3) 9 3
  have ht : meetingIndex (fun i => x i % 3) ≤ 1 := by
    apply Nat.sInf_le
    refine ⟨by decide, ?_⟩
    norm_num [x, orbit, step, Function.iterate_succ_apply']
  have hj1 : factorIndex 9 x = 1 := le_antisymm (hjt.trans ht) hj
  change factorOutput 9 x = _
  rw [factorOutput, hj1]
  norm_num [difference, x, orbit, step, Function.iterate_succ_apply', Int.gcd]

-- A constant polynomial causes a simultaneous collision on the first comparison.
example : floydRun 0 15 7 1 = (0, 0, 15, 3, 1) := by
  norm_num [floydRun, step, Int.gcd]
