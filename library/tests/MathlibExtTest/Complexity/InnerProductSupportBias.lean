/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InnerProductSupportBias
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (inner_product_support_bias (m := 3) (by decide) (-1) (Or.inr rfl)).2.2
