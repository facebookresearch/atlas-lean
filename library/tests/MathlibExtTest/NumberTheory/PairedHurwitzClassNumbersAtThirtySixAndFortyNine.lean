/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairedHurwitzClassNumbersAtThirtySixAndFortyNine

import Mathlib

example : MetaMathlibExt.gaussClassNumber (-143) = 10 := by
  have h := MetaMathlibExt.paired_hurwitz_class_numbers_at_thirty_six_and_forty_nine.2.2.2.2.2.1
  exact congrArg (fun z : ℕ × ℕ × ℕ × ℕ ↦ z.2.1) h
