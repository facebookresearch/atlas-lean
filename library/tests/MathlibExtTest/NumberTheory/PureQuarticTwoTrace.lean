/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PureQuarticTwoTrace

open MetaMathlibExt

example (x : PureQuarticTwo) : x^2 ≠ 3 := fun h ↦
  no_sqrt_three_in_pure_quartic_two ⟨x,by simpa [sq] using h.symm⟩

-- The constant basis element has trace four (the extension degree).
example : Algebra.trace ℚ PureQuarticTwo 1 = 4 := by
  have h := (pure_quartic_two_trace.2.2.2 1).2
  change Algebra.trace ℚ PureQuarticTwo 1 = 4 * 1 at h
  simpa using h
