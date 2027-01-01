/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.LeafRefinementFeeRankObservability
public meta import CSLibExt.Computability.Languages.LeafRefinementFeeRankObservability

open RefineRank
#guard fees (.fork (.leaf 3) (.leaf 4)) false == {0,3,4}
#guard fees (.fork (.leaf 3) (.leaf 4)) true == {7}
#guard fees (.leaf 0) true == fees (.leaf 0) false
