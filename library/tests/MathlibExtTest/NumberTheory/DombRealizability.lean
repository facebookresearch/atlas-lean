/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DombRealizability
import MathlibExt.Combinatorics.Enumerative.DombNumber

/-!
# Specialisations of Domb-type realizability
-/

open MetaMathlibExt

example : doldRealizable fun n => (2 : ℤ) ^ n := by
  simpa [dombTypeSum, Nat.sum_range_choose] using doldRealizable_dombTypeSum 1 0 0 le_rfl

example : doldRealizable fun n => (zagierNumber n : ℤ) :=
  doldRealizable_dombTypeSum 1 1 1 le_rfl

example : doldRealizable fun n => (dombNumber n : ℤ) :=
  doldRealizable_dombTypeSum 2 1 1 (by decide)

example (n : ℕ) (hn : 0 < n) :
    (n : ℤ) ∣ ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (dombTypeSum (n / d) 1 0 2 : ℤ) :=
  (doldRealizable_dombTypeSum 1 0 2 le_rfl n hn).1
