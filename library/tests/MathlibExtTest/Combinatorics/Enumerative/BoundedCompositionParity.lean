/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.BoundedCompositionParity
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

private abbrev linear (N q n : ℕ) : ℕ := compositionCountMod (setMultiplicity (Set.Icc 1 N)) 2 q n

private abbrev circular (N q n : ℕ) : ℕ :=
  circularCompositionCountMod (setMultiplicity (Set.Icc 1 N)) 2 q n

-- Minimum bound and positive size; the linear correction is negative at residue one.
example : linear 2 0 1 = 0 ∧ linear 2 1 1 = 1 ∧ circular 2 0 1 = 0 ∧ circular 2 1 1 = 1 := by
  decide

-- Last Lucas initial term; the linear correction is zero, but the circular correction is not.
example : linear 2 0 2 = 1 ∧ linear 2 1 2 = 1 ∧ circular 2 0 2 = 1 ∧ circular 2 1 2 = 2 := by
  decide

-- First Lucas recurrence term and first positive multiple of the period.
example : linear 2 0 3 = 2 ∧ linear 2 1 3 = 1 ∧ circular 2 0 3 = 3 ∧ circular 2 1 3 = 1 := by
  decide

-- Residue one again after wrapping, with both circular parities nonzero.
example : linear 2 0 4 = 2 ∧ linear 2 1 4 = 3 ∧ circular 2 0 4 = 3 ∧ circular 2 1 4 = 4 := by
  decide

-- Exercise the proved formula at every correction class, including a repeated period.
example : (linear 2 0 6 : ℚ) = 7 ∧ (linear 2 1 6 : ℚ) = 6 ∧
    (circular 2 0 6 : ℚ) = 10 ∧ (circular 2 1 6 : ℚ) = 8 := by
  have h := compositionCountMod_Icc_two (N := 2) (n := 6) (by decide) (by decide)
  norm_num [nStepFibonacci_add_two, Fin.sum_univ_succ, nStepLucas, nStepLucasList] at h
  exact h

example : (linear 2 0 4 : ℚ) = 2 ∧ (linear 2 1 4 : ℚ) = 3 ∧
    (circular 2 0 4 : ℚ) = 3 ∧ (circular 2 1 4 : ℚ) = 4 := by
  have h := compositionCountMod_Icc_two (N := 2) (n := 4) (by decide) (by decide)
  norm_num [nStepFibonacci_add_two, Fin.sum_univ_succ, nStepLucas, nStepLucasList] at h
  exact h

example : (linear 2 0 2 : ℚ) = 1 ∧ (linear 2 1 2 : ℚ) = 1 ∧
    (circular 2 0 2 : ℚ) = 1 ∧ (circular 2 1 2 : ℚ) = 2 := by
  have h := compositionCountMod_Icc_two (N := 2) (n := 2) (by decide) (by decide)
  norm_num [nStepFibonacci_add_two, Fin.sum_univ_succ, nStepLucas, nStepLucasList] at h ⊢
  exact h

-- Bowman Figure 4; changing the bound changes the size of the signed circular correction.
example : (circular 3 0 4 : ℚ) = 7 ∧ (circular 3 1 4 : ℚ) = 4 := by
  have h := (compositionCountMod_Icc_two (N := 3) (n := 4) (by decide) (by decide)).2.2
  norm_num [nStepLucas, nStepLucasList] at h
  exact h

end MetaMathlibExt
