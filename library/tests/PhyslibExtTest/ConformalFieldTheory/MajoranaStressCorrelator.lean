/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.MajoranaStressCorrelator
import Mathlib.Tactic.NormNum

/-! Diagnostics for the Majorana kernel and stress point splitting. -/

open ConformalFieldTheory.Majorana

-- Four separated insertions detect the minus sign of the crossing pairing.
example : moment insertionContraction [.field 0, .field 1, .field 2, .field 3] =
    (13 / 12 : ℂ) := by
  rw [moment_four]
  norm_num [insertionContraction, fermionContraction]

-- The first derivatives have opposite signs in the two insertion coordinates.
example : deriv (fun z => fermionContraction z 0) 2 = (-1 / 4 : ℂ) := by
  have h := (hasDerivAt_fermionContraction_left (z := 2) (w := 0) (by norm_num)).deriv
  norm_num [insertionContraction] at h
  simpa only [neg_div] using h

example : deriv (fermionContraction 2) 0 = (1 / 4 : ℂ) := by
  have h := (hasDerivAt_fermionContraction_right (z := 2) (w := 0) (by norm_num)).deriv
  norm_num [insertionContraction] at h
  exact h

-- The mixed derivative fixes the factor of two in the double contraction.
example : deriv (fun z => deriv (fermionContraction z) 0) 2 = (-1 / 4 : ℂ) := by
  have h := (hasDerivAt_fermionContraction_mixed (z := 2) (w := 0) (by norm_num)).deriv
  norm_num [insertionContraction] at h
  simpa only [neg_div] using h

-- At separation two the positive TT coefficient is 1/64.
example : splitStressCorrelator 2 0 (0, 0) = (1 / 64 : ℂ) := by
  rw [splitStressCorrelator_zero]
  norm_num

#print axioms ConformalFieldTheory.Majorana.insertionContraction_skew
#print axioms ConformalFieldTheory.Majorana.hasDerivAt_fermionContraction_left
#print axioms ConformalFieldTheory.Majorana.hasDerivAt_fermionContraction_right
#print axioms ConformalFieldTheory.Majorana.hasDerivAt_fermionContraction_mixed
#print axioms ConformalFieldTheory.Majorana.moment_four
#print axioms ConformalFieldTheory.Majorana.vacuum_stress_mul_stress
#print axioms ConformalFieldTheory.Majorana.majoranaStressCorrelator_limit
