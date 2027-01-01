/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LocalSplit.Full

open LocalSplit

example : ∃ p q r s : R, p * (plus + minus) * q + r * (plus + minus) * s = alt := by
  rw [plus_add_minus]
  exact factor_alt
