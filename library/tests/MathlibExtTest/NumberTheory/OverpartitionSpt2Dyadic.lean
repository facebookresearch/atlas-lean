/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OverpartitionSpt2Dyadic

open MetaMathlibExt

example : overpartitionSpt2 14 % 4 = 0 := by
  simpa only [show 2 ^ (0 + 4) * 0 + 7 * 2 ^ (0 + 1) = 14 by decide] using
    (overpartitionSpt2_dyadic_congruences 0 0).1

example : overpartitionSpt2 584 % 4 = 0 := by
  simpa only [show 2 ^ (2 + 4) * 5 * 1 + 33 * 2 ^ (2 + 1) = 584 by decide] using
    (overpartitionSpt2_dyadic_congruences 2 1).2.2.2.2.2
