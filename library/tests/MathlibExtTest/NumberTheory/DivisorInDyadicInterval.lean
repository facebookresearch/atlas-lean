/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorInDyadicInterval
import MathlibExt.NumberTheory.DivisorInDyadicInterval.Profiles
import Mathlib.Tactic

open MathlibExt.NumberTheory.DivisorInDyadicInterval
open MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted

example : (withDivisorIn 0).HasDensity 0 := by
  have h : dyadicDensity 0 = 0 := by simp [dyadicDensity, dyadicPeriod, withDivisorIn]
  rw [← h]
  exact hasDensity_withDivisorIn 0

example : withDivisorIn 1 = ∅ := by
  simp [withDivisorIn, show Finset.Ioo 1 (2 * 1 : ℕ) = ∅ by decide]

example (m : ℕ) : m ∈ withDivisorIn 2 ↔ 3 ∣ m := by
  simp [withDivisorIn, show Finset.Ioo 2 (2 * 2 : ℕ) = {3} by decide]

example : dyadicPeriod 3 = 20 := by decide

example : primorialBelow 5 = 6 := by decide

example : fordSet 1 = Set.Ico (-Real.log 2) 0 := by simp [fordSet]

example : sizeCost [2, 0, 1] = 9 / 4 := by
  norm_num [sizeCost_cons, show sizeCost [] = 0 by simp [sizeCost]]

example : parcel (fun i => {i+2}) [1, 0] = {{3}} := by decide

example : parcel (fun i => {i+2}) [2] = ∅ := by decide

#print axioms dyadicDivisorDensityGrowth_holds
