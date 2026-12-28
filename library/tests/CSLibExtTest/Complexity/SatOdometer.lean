/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.SatOdometer
meta import CSLibExt.Complexity.SatOdometer

/-! # A carry changes two assignment bits, never two copies of one named variable -/
open Cslib.Complexity.SatOdometer
private def a := [false]
private def b := List.replicate 32 true
private def lastOnly : Formula := [[(a,true)],[(b,true),(b,true)]]
private def never : Formula := [[(a,true)],[(b,false)],[(a,false)]]
private def result (f : Formula) (i : ℕ) := (after f i).getLeft?
private def row (f : Formula) (i : ℕ) := (after f i).getRight?.getD []
#guard names lastOnly == [b,a]
#guard result never 3 == none
#guard result never 4 == some false
#guard result never 8 == some false
#guard row lastOnly 1 == [(b,true),(a,false)]
#guard row lastOnly 2 == [(b,false),(a,true)]
#guard rank (row lastOnly 3) == 3
#guard result lastOnly 4 == some true
#guard (sweep lastOnly (row lastOnly 1)).1.getRight? == some (row lastOnly 2)
#guard result [] 1 == some true
#guard result [[]] 1 == some false
#guard (workTape (after never 1)).length < (inputTape never).length
