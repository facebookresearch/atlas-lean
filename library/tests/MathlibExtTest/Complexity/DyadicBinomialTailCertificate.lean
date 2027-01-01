/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.DyadicBinomialTailCertificate
public meta import MathlibExt.Complexity.DyadicBinomialTailCertificate

import Mathlib.Tactic
open DyadicTail
example : partialSum 4 2 = 5/16 := by norm_num [partialSum,Finset.sum_range_succ,Nat.choose]
example : rest 4 2 = 11/16 := by norm_num [rest,Finset.sum_range_succ,Nat.choose]
example := certificate 7 3 [(2,5),(1,-3)]
