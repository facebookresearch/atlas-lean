/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TapeReadReportRepairCost
public meta import CSLibExt.Computability.Machines.TapeReadReportRepairCost

open ReadRepair Event
private def ops : List (Event Bool) :=
  [report false true,report false false,write true true,report true false]
#guard loss (fun _ => true) ops == 2
#guard loss (fun _ => false) ops == 2
#guard (summary (fun _ => none) ops).1 == 1
#guard loss (fun _ => false) [report false true,report false true,report false false] == 2
#guard loss (fun _ => true) [report false true,report false true,report false false] == 1
