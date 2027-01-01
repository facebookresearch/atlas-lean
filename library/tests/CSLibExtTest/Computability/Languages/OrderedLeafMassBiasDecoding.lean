/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedLeafMassBiasDecoding
public meta import CSLibExt.Computability.Languages.OrderedLeafMassBiasDecoding

open BiasParse
#guard candidates [1/4,1/4,1/2] == {1/2}
#guard candidates [2/3,1/4,1/12] == ∅
#guard candidates [1/3,2/3] == {1/3}
