/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GuessedTapeCellConsistency
public meta import CSLibExt.Computability.Machines.GuessedTapeCellConsistency

open CellAudit
#guard check (project 1 [(1,false,true),(2,true,false),(1,true,false)]) false == some false
#guard check (project 1 [(1,false,true),(1,false,false)]) false == none
#guard (play [(0,false,true),(1,false,true)] (fun _ : Nat => false)).map (· 1) == some true
