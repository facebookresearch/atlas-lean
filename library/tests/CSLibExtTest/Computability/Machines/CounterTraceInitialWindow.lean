/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.CounterTraceInitialWindow
public meta import CSLibExt.Computability.Machines.CounterTraceInitialWindow

open CounterWindow Op
#guard replay [dec,zero,inc] 1 == some 1
#guard replay [dec,zero,inc] 2 == none
#guard replay [zero,pos] 0 == none
#guard (form [dec,dec,inc]).2.1 == 2
