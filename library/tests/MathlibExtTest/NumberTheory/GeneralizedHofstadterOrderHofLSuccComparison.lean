/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLSuccComparison

/-!
# Tests for consecutive Hofstadter image lengths

Apply `hofL_succ_comparison` to positive prefixes for `k = 1` and `k = 2`, covering
zero, interior and maximal allowed iteration counts. Independently check the image
lengths, top-letter counts and the strict comparison at `k = 1`, `j = 1`.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 20 (`jis-2026-26.3.3-thm-20`).
-/

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofLSuccComparison

open MetaMathlibExt

example : hofL 2 3 ≤ hofL 1 3 ∧ hofCount 2 (· = 2) 3 ≤ hofCount 1 (· = 1) 3 ∧
    (hofL 1)^[0] 3 < (hofL 2)^[1] 3 :=
  hofL_succ_comparison (by decide) (by decide) (by decide)

example : (hofL 1)^[1] 3 < (hofL 2)^[2] 3 :=
  (hofL_succ_comparison (k := 1) (n := 3) (j := 1) (by decide) (by decide) (by decide)).2.2

example : hofL 3 3 ≤ hofL 2 3 ∧ hofCount 3 (· = 3) 3 ≤ hofCount 2 (· = 2) 3 ∧
    (hofL 2)^[0] 3 < (hofL 3)^[1] 3 :=
  hofL_succ_comparison (by decide) (by decide) (by decide)

example : (hofL 2)^[1] 3 < (hofL 3)^[2] 3 :=
  (hofL_succ_comparison (k := 2) (n := 3) (j := 1) (by decide) (by decide) (by decide)).2.2

example : (hofL 2)^[2] 3 < (hofL 3)^[3] 3 :=
  (hofL_succ_comparison (k := 2) (n := 3) (j := 2) (by decide) (by decide) (by decide)).2.2

example : hofL 2 3 = 5 ∧ hofL 3 3 = 4 := by decide

example : hofCount 2 (· = 2) 3 = 2 ∧ hofCount 3 (· = 3) 3 = 1 := by decide

example : hofL 1 3 = 6 ∧ (hofL 2)^[2] 3 = 8 := by decide

end MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofLSuccComparison
