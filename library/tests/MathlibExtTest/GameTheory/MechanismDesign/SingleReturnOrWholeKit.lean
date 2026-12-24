/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleReturnOrWholeKit
import Mathlib.Tactic

open MathlibExt.GameTheory.SingleReturnOrWholeKit

example : gain true (3 / 4) (3 / 4) (1 / 4) 1=1 / 4 := by norm_num [gain]
