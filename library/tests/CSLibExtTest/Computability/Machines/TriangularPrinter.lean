/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TriangularPrinter
public meta import CSLibExt.Computability.Machines.TriangularPrinter

open TriangularPrinter
#guard batch Nat.succ (fun n => n == 4) id 2 == []
#guard batch Nat.succ (fun n => n == 4) id 3 == [1,2]
#guard batch Nat.succ (fun n => n == 4) id 5 == [0,1,2,3,4]
#guard ((List.range 7).flatMap (batch Nat.succ (fun n => n == 4) id)).count 1 == 4
#guard batch id (fun _ : Nat => true) id 0 == []
