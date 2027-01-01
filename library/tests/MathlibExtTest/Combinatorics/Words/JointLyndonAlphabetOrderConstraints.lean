/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.JointLyndonAlphabetOrderConstraints
public meta import MathlibExt.Combinatorics.Words.JointLyndonAlphabetOrderConstraints

open LyndonAlphabet
#guard mismatch [1,2,1] [1,1,2] == some (2,1)
#guard mismatch [1,2,1,2] ([1,2,1,2].rotate 2) == none
