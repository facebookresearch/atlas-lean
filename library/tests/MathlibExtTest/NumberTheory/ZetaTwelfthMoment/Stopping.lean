/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Stopping

open MetaMathlibExt.ZetaTwelfthMoment

-- The five top cells span precisely the enlarged interval.
example (T : ℝ) : edge T (T / 2) 0 = T / 2 ∧ edge T (T / 2) 5 = 3 * T := by
  unfold edge
  push_cast
  constructor <;> ring
