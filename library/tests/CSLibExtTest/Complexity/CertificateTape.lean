/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CertificateTape
meta import CSLibExt.Complexity.CertificateTape

/-! # Staying on a bit, exhaustion and padding -/

open Cslib.Complexity.CertificateTape
-- Require true on the first inspection and false on the second, without moving between them.
private def inconsistent : Reader Bool := fun s b => if s then .inl (b == some false)
  else if b == some true then .inr (true,false) else .inl false
private def nextBit : Reader Bool := fun s b => if s then .inl (b == none)
  else if b == some true then .inr (true,true) else .inl false
private def explore {C} (M : Branching C) : ℕ → C → Bool
  | 0,s => match M s with | .inl b => b | .inr _ => false
  | t+1,s => match M s with
    | .inl b => b
    | .inr f => (f false).any (explore M t) || (f true).any (explore M t)
#guard !(check inconsistent 2 false [true,false])
#guard !(explore (guess inconsistent 2 false) 4 none)
#guard check nextBit 1 false [true]
#guard !(explore (guess nextBit 0 false) 3 none)
#guard explore (guess nextBit 1 false) 2 none
#guard !(explore (guess nextBit 2 false) 3 none)
private def loop : Branching Bool := fun s => if s then .inl true else .inr (fun b => some b)
#guard check (asReader loop) 3 false [false,true,false]
#guard !(check (asReader loop) 1 false [false,true])
#guard !(check (asReader loop) 3 false [])
