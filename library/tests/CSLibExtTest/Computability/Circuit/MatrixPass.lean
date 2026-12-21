/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Circuit.MatrixPass
meta import CSLibExt.Computability.Circuit.MatrixPass

/-! # Unsorted gate names and a directory machine which actually reads its query word -/
open Cslib.Circuit.MatrixPass
private def graph : Vector (Row 3 2) 3 := #v[
  ⟨false,true,true,#v[false,false,true],#v[false,false]⟩,
  ⟨false,false,false,#v[false,false,false],#v[true,false]⟩,
  ⟨true,false,false,#v[false,true,false],#v[false,true]⟩]
-- Input 0 is read by slot 1, slot 2 conjoins it with input 1, slot 0 negates slot 2.
#guard (passes graph #v[true,true]).1 == #v[false,true,true]
#guard (passes graph #v[true,false]).1 == #v[true,true,false]
#guard (passes graph #v[false,true]).1 == #v[true,false,false]
#guard (passes graph #v[true,true]).2 == 66
-- Skip the unary length field, count tag ones, and answer yes for marks and input edges only.
private def readTag : Machine 7 where
  start := 0
  step state sym work :=
    if state = 0 then .inr (if sym == some true then 0 else 1,work,some true,none)
    else if sym == some true then .inr (⟨min (state.val+1) 6,by omega⟩,work,some true,none)
    else .inl (state == 3 || state == 5)
#guard (query readTag [true,false,true,true,false] 0).1
#guard !(query readTag [false,true,true,true,false] 0).1
#guard (evaluate readTag 0 2 #v[false,true]).1
#guard !(evaluate readTag 0 2 #v[false,false]).1
#guard !(evaluate readTag 0 0 #v[false,true]).1
-- A never-halting query on one input-head position and one work bit exhausts the clock.
private def spin : Machine 1 := ⟨0,fun _ _ b => .inr (0,!b,none,none)⟩
#guard query spin [] 0 == (false,3)
-- This machine marks every slot, connects every input, and returns all-ones SIZE bits.
private def sizedTag : Machine 7 where
  start := 0
  step st sym b := if st = 0 then .inr (if sym == some true then 0 else 1,b,some true,none)
    else if sym == some true then .inr (⟨min (st.val+1) 6,by omega⟩,b,some true,none)
    else .inl (st == 3 || st == 5 || st == 6)
#guard !(decideOutput sizedTag 0 0 #v[true]).1
#guard (decideOutput sizedTag 0 2 #v[false,true]).1
#guard !(decideOutput sizedTag 0 2 #v[false,false]).1
#guard (evaluate sizedTag 0 3 #v[true]).2 < (decideOutput sizedTag 0 2 #v[true]).2
