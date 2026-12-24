/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.MemoryTapeRecords
public meta import CSLibExt.Computability.Machines.MemoryTapeRecords

open MemoryRecords
private def ops : List (List Bool × Option (List Bool)) :=
  [([true],none),([true],some [false]),([false,true],some []),([true],some [true]),
   ([true],none),([false,true],none)]
#guard (execute [false,false] ops []).1 == [[false,false],[true],[]]
#guard (execute [] ops []).2.1.length == 3
#guard (execute [] ops []).2.2 == 36
#guard lookup [true] [false,true] [([false,true],[false])] == [false,true]
