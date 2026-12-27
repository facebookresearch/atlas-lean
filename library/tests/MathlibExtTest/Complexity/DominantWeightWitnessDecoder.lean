/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.DominantWeightWitnessDecoder
public meta import MathlibExt.Complexity.DominantWeightWitnessDecoder

open DominantWeights
#guard decode [10,4,1] 11 == some [true,false,true]
#guard decode [10,4,1] 6 == none
#guard amount [10,4] [true] == none
