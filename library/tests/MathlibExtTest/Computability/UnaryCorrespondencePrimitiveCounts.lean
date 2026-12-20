/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.UnaryCorrespondencePrimitiveCounts
public meta import MathlibExt.Computability.UnaryCorrespondencePrimitiveCounts

open UnaryDomino
#guard (schedules 3 2).length == 10
#guard (render 2 3 4 1 [false,true,false,true,false]).1 ==
  (render 2 3 4 1 [false,true,false,true,false]).2
#guard (render 2 3 4 1 [false,true]).1 != (render 2 3 4 1 [false,true]).2
