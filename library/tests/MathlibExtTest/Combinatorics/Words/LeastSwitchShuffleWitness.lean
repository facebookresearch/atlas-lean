/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.LeastSwitchShuffleWitness
public meta import MathlibExt.Combinatorics.Words.LeastSwitchShuffleWitness

open ShuffleTurns
#guard best none ([0,0],[0,0]) [0,0,0,0] == some (1,[false,false,true,true])
#guard best none ([0,1],[2]) [1,0,2] == none
