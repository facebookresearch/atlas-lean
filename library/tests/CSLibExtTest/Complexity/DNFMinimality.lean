/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DNFMinimality
meta import CSLibExt.Complexity.DNFMinimality

/-! # Equivalent smaller formulas, fresh names and inconsistent occurrence bits -/

open Cslib.Complexity.DNFMinimality
private def x : List Bool := [true]
private def y : List Bool := [false]
private def twice : Formula := [[(x,true),(x,true)]]
private def once : Formula := [[(x,true)]]
private def other : Formula := [[(y,true)]]
-- A duplicate literal cannot be rescued by assigning its two occurrences differently.
#guard !(challenge twice (encode once) [true,false,false]).1
#guard !(literalChallenge twice (encode once) [false,true,true])
-- A fresh name matters: the third reply position binds it independently of x.
#guard (challenge twice (encode other) [false,false,true]).1
#guard !(challenge twice (encode other) [false,true,false]).1
#guard challenge twice [true] [] == (true,0)
#guard challenge once (encode once) [true] == (true,0)
#guard (challenge [[]] (encode []) []).1
private def longName : Formula := [[(List.replicate 32 true,true)]]
-- This one-literal competitor is longer in bits, but shorter in literal count.
#guard challenge twice (encode longName) [] == (true,0)
#guard !(literalChallenge twice (encode longName) [false,false,false])
#guard literalChallenge twice (encode longName) [false,false,true]
