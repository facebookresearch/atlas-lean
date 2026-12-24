/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.EgyptianHarmonicCutoff

open MathlibExt.NumberTheory Finset

example : ∃ S : Finset ℕ, (∀ n ∈ S, 100 < n) ∧ (∑ n ∈ S, (1 : ℚ) / n) = 7 / 2 :=
  exists_egyptian_above (7 / 2) (by norm_num) 100

#print axioms exists_egyptian_above
