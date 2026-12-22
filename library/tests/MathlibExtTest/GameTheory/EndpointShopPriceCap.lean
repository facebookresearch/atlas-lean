/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EndpointShopPriceCap
import Mathlib.Tactic

open MathlibExt.GameTheory.EndpointShopPriceCap

example : revenue 2 3 1 = 1 := by norm_num [revenue]
