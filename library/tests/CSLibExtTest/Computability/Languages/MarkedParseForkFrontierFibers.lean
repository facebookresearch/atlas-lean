/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.MarkedParseForkFrontierFibers
public meta import CSLibExt.Computability.Languages.MarkedParseForkFrontierFibers

open ForkDemand
private def split := BinaryTree.node true .nil .nil
#guard frontier (.node false split split) == none
#guard frontier (.node true (.node false .nil .nil) split) == some [2,1,1]
