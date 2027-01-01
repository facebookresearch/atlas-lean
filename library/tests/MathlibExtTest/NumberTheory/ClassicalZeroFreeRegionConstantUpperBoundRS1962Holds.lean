/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundRS1962Holds

open MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

example : classicalZeroFreeRegionConstant ≤ 19 := upperBound_RS1962_holds
