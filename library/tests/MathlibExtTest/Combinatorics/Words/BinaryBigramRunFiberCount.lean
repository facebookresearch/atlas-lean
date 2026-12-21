/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryBigramRunFiberCount
public meta import MathlibExt.Combinatorics.Words.BinaryBigramRunFiberCount

open BigramRun
#guard profile true [true,false,false,true] == (2,1,1)
#guard skeleton true 2 == [false,true]
#guard (runs 2).1.multichoose 1*(runs 2).2.multichoose 1 == 2
#guard (edges true [true,false,false,true]).count (true,false) == 1
#guard (edges true [true,false,false,true]).count (false,true) == 1
#guard (edges false []).length == 0
