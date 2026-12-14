/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DifferentMaximizingShiftsForTwoFiniteDivisorCorrelations

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset ℕ, s.card = 59 :=
  ⟨_, different_maximizing_shifts_for_two_finite_divisor_correlations.2.1.1⟩
