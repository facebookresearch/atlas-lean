/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.AdjacentLeafForkCode
public meta import CSLibExt.Computability.Languages.AdjacentLeafForkCode
public meta import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands

open ForkGaps RegisterIslands.Tree
#guard gaps 0 (fork (fork leaf leaf) (fork leaf leaf)) == [1,0,1]
#guard decode 4 0 [1,0,1] == some (fork (fork leaf leaf) (fork leaf leaf))
#guard decode 5 0 [0,0] == none
private def t := fork (fork leaf leaf) (fork leaf leaf)
#guard forkAt 0 t 0 3 == 0
#guard forkAt 0 t 2 3 == 1
example : ∀ u,gaps 0 u=gaps 0 t → u=t := (lookup t 0).2.1
