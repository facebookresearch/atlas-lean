/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.StackCellSegments
public meta import CSLibExt.Computability.Machines.StackCellSegments

open StackCells
#guard encode [[1,2],[],[3]] == [some 1,some 2,none,none,some 3,none]
private def cmds : List (Cmd Nat) := [.push 4,.right,.pop,.push 2,.left,.push 5,.pop]
#guard cmds.foldl (fun x c => step c x) ([],[none]) == ([],[some 4,none,some 2,none])
#guard step (Cmd.left : Cmd Nat) ([],[none]) == ([],[none])
example := simulation cmds [] [] []
