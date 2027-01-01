/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Chain

open MathlibExt.GraphTheory.CayleyReturn

-- At the terminal level it is enough to test the unit point mass.
example (q : ℝ) (h : ℕ) : allowance q h h = 1 := by simp [allowance]
