/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OneErasureInorderForkSpanCode
public meta import CSLibExt.Computability.Languages.OneErasureInorderForkSpanCode

open ForkErasure TreeFrontier.Shape
#guard span (fork (fork leaf leaf) leaf) 0 == 1
#guard span (fork (fork leaf leaf) leaf) 1 == 2
