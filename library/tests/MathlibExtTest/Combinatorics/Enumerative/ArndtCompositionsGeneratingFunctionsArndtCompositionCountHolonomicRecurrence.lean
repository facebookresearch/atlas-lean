/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtCompositionsGeneratingFunctionsArndtCompositionCountHolonomicRecurrence

open MetaMathlibExt

-- Even length, with all three weights above the minimum weight.
example :
    -5 * (arndtCompositionCount (fun _ => True) 8 2 : ℤ) +
      arndtCompositionCount (fun _ => True) 7 2 +
      6 * arndtCompositionCount (fun _ => True) 6 2 = 0 := by
  simpa using arndtCompositionCount_holonomic_recurrence 6 2

-- Odd length, with all three weights above the minimum weight.
example :
    -3 * (arndtCompositionCount (fun _ => True) 7 3 : ℤ) +
      2 * arndtCompositionCount (fun _ => True) 6 3 +
      5 * arndtCompositionCount (fun _ => True) 5 3 = 0 := by
  simpa using arndtCompositionCount_holonomic_recurrence 5 3

-- The recurrence propagates the first nonzero four-part count to the next weight.
example : arndtCompositionCount (fun _ => True) 7 4 = 2 := by
  have hzero : arndtCompositionCount (fun _ => True) 5 4 = 0 := by
    have h := arndtCompositionCount_eq_positive_sum 5 4 (by decide)
    simpa using h
  have h := arndtCompositionCount_holonomic_recurrence 5 4
  norm_num [hzero, arndtCompositionCount_six_four] at h
  omega

-- The weight-zero recurrence at length zero forces the count at weight two to vanish.
example : arndtCompositionCount (fun _ => True) 2 0 = 0 := by
  have h := arndtCompositionCount_holonomic_recurrence 0 0
  norm_num at h
  omega

-- At length one the weight-zero instance propagates the count at weight one.
example : arndtCompositionCount (fun _ => True) 2 1 = 1 := by
  have hseed : arndtCompositionCount (fun _ => True) 1 1 = 1 := by decide
  have h := arndtCompositionCount_holonomic_recurrence 0 1
  norm_num [hseed] at h
  omega
