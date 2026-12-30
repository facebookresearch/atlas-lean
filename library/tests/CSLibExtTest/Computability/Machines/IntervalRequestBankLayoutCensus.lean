/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.IntervalRequestBankLayoutCensus
public meta import CSLibExt.Computability.Machines.IntervalRequestBankLayoutCensus

open WindowBank
example : Fits (fun j => min j 1) [false,true,false] := by simp [Fits]
example : ¬Fits (fun j => min j 2) [false,true,false] := by simp [Fits]
