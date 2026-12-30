/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.LeftmostParsePendingArea
public meta import CSLibExt.Computability.Languages.LeftmostParsePendingArea

open PendingArea Cslib.Language CGTree
#guard scan 1 (events (node (node leaf leaf) leaf)) == ([1,2,3,2,1],0)
#guard scan 1 (events (node leaf (node leaf leaf))) == ([1,2,1,2,1],0)
