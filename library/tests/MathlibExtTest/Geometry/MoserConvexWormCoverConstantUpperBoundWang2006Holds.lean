/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundWang2006Holds

/-!
# The 0.270911861 bound also applies to unrestricted worm covers
-/

open MoserConvexWormCoverConstant

example : nonconvexWormCoverConstant ≤ 270911861 / 1000000000 :=
  nonconvex_le_convex.trans upperBoundWang2006_holds
