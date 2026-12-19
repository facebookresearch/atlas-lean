/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeBitErasureAgreement
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := (three_bit_erasure_agreement (1/3) (by constructor <;> norm_num)).2.2.2
  (by norm_num) (by norm_num)
