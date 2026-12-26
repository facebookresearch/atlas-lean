/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BinaryArchMissingSubsequence
public meta import MathlibExt.Combinatorics.Words.BinaryArchMissingSubsequence

open ArchWitness
example : ¬([true,true,false] : List Bool).Sublist [false,true,false,true,true] := by decide
#guard [(true,0),(true,0)].flatMap block ++ [true] == [false,true,false,true,true]
