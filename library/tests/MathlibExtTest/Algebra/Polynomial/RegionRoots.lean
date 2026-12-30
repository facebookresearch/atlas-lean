/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.RegionRoots

open Polynomial RegionRoots

-- The two occurrences of zero stay together for an arbitrary region.
open Classical in
example (U : Set ℂ) : (inside (X ^ 2) U).count 0 = if 0 ∈ U then 2 else 0 := by
  have h := (rules (X ^ 2) (by simp) (by norm_num) (by simp) U).1 0
  simpa [← count_roots, roots_X_pow, Multiset.count_nsmul] using h

-- A singleton region keeps both copies, so none remain in the complement.
example : inside (X ^ 2) ({0} : Set ℂ)ᶜ = 0 := by
  simp [inside, Multiset.filter_nsmul]
