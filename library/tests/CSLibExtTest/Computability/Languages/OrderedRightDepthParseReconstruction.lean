/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedRightDepthParseReconstruction
public meta import CSLibExt.Computability.Languages.OrderedRightDepthParseReconstruction

open RightProfile
#guard trace (.fork (.fork .tip .tip) .tip) == [1,1,0]
#guard trace (.fork .tip (.fork .tip .tip)) == [2,1,0]
