/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PaddedPathStutterFibers
public meta import MathlibExt.Complexity.PaddedPathStutterFibers

open StutterFibers
#guard (pads 4 false [true,false]).card == 6
#guard (pads 1 false [true,false]).card == 0
#guard erase false [false,true,true,false] == [true,false]
