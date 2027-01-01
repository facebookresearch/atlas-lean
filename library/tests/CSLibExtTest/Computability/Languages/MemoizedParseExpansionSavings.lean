/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.MemoizedParseExpansionSavings
public meta import CSLibExt.Computability.Languages.MemoizedParseExpansionSavings

open MemoYield
private def rows : List (Bool × (Bool → Nat)) :=
  [(false,fun j => if j then 2 else 0),(true,fun _ => 0)]
private def want (j : Bool) := if j then 0 else 3
#guard bill (fun _ => 1) (journal ∅ rows want) == 9
#guard bill (fun _ => 1) (journal {false} rows want) == 3
#guard bill (fun _ => 1) (journal {false,true} rows want) == 2
