/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.ExpQuery
meta import CSLibExt.Complexity.ExpQuery
meta import CSLibExt.Computability.Machines.Turing.Universal.Code

/-! # Timeouts, canonical query fields, two adaptive calls and a nondeterministic fork -/
open Cslib.Complexity.ExpQuery Cslib.Turing.Universal
private def emptyTable : Code := ⟨[]⟩
private def twoTicks : Code := ⟨[[some (1,2)],[some (2,4)]]⟩
private def spin : Code := ⟨[[some (0,2)]]⟩
#guard packet emptyTable [true] 0 == [false,true,true,false]
#guard (answer (packet emptyTable [true] 0)).1
#guard !(answer (packet emptyTable [true,true] 2)).1
#guard !(answer (packet twoTicks [] 0)).1
#guard (answer (packet twoTicks [] 1)).1
#guard !(answer (packet spin [] 3)).1
#guard !(answer ([false,true,true,false,false])).1
#guard !(answer ([true,true])).1
-- One child rejects immediately. The other copies an input packet backwards into the query
-- stack. Only a yes answer enters the four-step builder for a second query, whose data bit
-- is chosen by this fixed program (not supplied as an oracle answer).
private def adaptive (second : Bool) : Caller 10 where
  start := 0
  fetch q input _ _ := match q.val with
    | 0 => .fork 9 1
    | 1 => match input with
      | some b => .write true none (some (some b)) 1
      | none => .ask 9 2
    | 2 => .write false none (some (some false)) 3
    | 3 => .write false none (some (some second)) 4
    | 4 => .write false none (some (some true)) 5
    | 5 => .write false none (some (some false)) 6
    | 6 => .ask 9 7
    | 7 => .halt true
    | _ => .halt false
#guard (simulate (adaptive true) (packet emptyTable [true] 0).reverse 11).1
#guard !(simulate (adaptive true) (packet emptyTable [true] 0).reverse 10).1
#guard !(simulate (adaptive true) (packet emptyTable [false] 0).reverse 11).1
#guard !(simulate (adaptive false) (packet emptyTable [true] 0).reverse 11).1
#guard (simulate (adaptive true) (packet emptyTable [false] 0).reverse 11).2 <
  (simulate (adaptive true) (packet emptyTable [true] 0).reverse 11).2
