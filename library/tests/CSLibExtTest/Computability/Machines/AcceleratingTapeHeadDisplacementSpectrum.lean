/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.AcceleratingTapeHeadDisplacementSpectrum
public meta import CSLibExt.Computability.Machines.AcceleratingTapeHeadDisplacementSpectrum

open AccelTape
#guard move 0 [false,true] == (0,-1)
#guard move 0 [true,false] == (0,1)
