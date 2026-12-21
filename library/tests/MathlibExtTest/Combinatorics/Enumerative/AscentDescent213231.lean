/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentDescent213231
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

open PowerSeries MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private abbrev R := MvPolynomial (Fin 2) ℚ
private noncomputable abbrev p : R := MvPolynomial.X 0
private noncomputable abbrev q : R := MvPolynomial.X 1
private noncomputable abbrev g := ascDesGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0])

private theorem series_identity : g - C p * (X * g) - C q * (X * g) =
    1 + X - C p * X - C q * X := by
  have h : (1 - C p * X - C q * X) * g = 1 + X - C p * X - C q * X := ascDesGF_213_231
  rwa [sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc] at h

-- The empty and singleton permutations have weight one.
private theorem coeff_zero_g : coeff 0 g = 1 := by
  simpa using congrArg (coeff (R := R) 0) series_identity

private theorem coeff_one_g : coeff 1 g = 1 := by
  have hzero : constantCoeff g = 1 := (coeff_zero_eq_constantCoeff_apply g).symm ▸ coeff_zero_g
  have hc := congrArg (coeff (R := R) 1) series_identity
  simp [coeff_C_mul, hzero] at hc
  linear_combination hc

private theorem coeff_step (n : ℕ) : coeff (n + 2) g = (p + q) * coeff (n + 1) g := by
  have he := congrArg (coeff (R := R) (n + 2)) series_identity
  simp [coeff_C_mul, coeff_X] at he
  linear_combination he

-- At length two the increasing and decreasing permutations contribute p and q.
example : coeff 2 g = p + q := by
  rw [coeff_step 0, coeff_one_g, mul_one]

-- At length three both mixed weights occur, while 213 and 231 themselves do not.
example : coeff 3 g = p ^ 2 + 2 * p * q + q ^ 2 := by
  rw [coeff_step 1, coeff_step 0, coeff_one_g]
  ring

-- The identity of length three avoids both patterns, and so does `201`, whose first entry is the
-- largest value.
example : Avoids213And231 (1 : Equiv.Perm (Fin 3)) := by decide

example : (pattern3 ![2, 0, 1]) 0 = 0 ∨ (pattern3 ![2, 0, 1]) 0 = Fin.last 2 :=
  Avoids213And231.apply_zero_eq_zero_or_last (by decide)

-- `213` itself has an entry between the two later ones, while the identity contains neither
-- pattern.
example : ¬ Avoids213And231 (pattern3 ![1, 0, 2]) := by decide

example : ¬ HasPattern (1 : Equiv.Perm (Fin 3)) (pattern3 ![1, 0, 2]) ∧
    ¬ HasPattern (1 : Equiv.Perm (Fin 3)) (pattern3 ![1, 2, 0]) :=
  (avoids213And231_iff 1).1 (by decide)

-- Putting `0` in front of the identity of length two gives the identity of length three.
example : Avoids213And231 (Equiv.Perm.decomposeFin'Symm 0 (1 : Equiv.Perm (Fin 2))) :=
  (avoids213And231_decomposeFin'Symm 0 1).2 ⟨by decide, Or.inl rfl⟩

-- Counting the avoiders of length two from those of length one.
example : ∑ _σ ∈ Finset.univ.filter (Avoids213And231 (n := 2)), (1 : ℕ) =
    ∑ _σ ∈ Finset.univ.filter (Avoids213And231 (n := 1)), (1 + 1) :=
  sum_avoids213And231_eq_sum_add fun _ => 1

-- Putting the smallest value in front adds an ascent; the largest adds a descent.
example : permAscents (Equiv.Perm.decomposeFin'Symm 0 (1 : Equiv.Perm (Fin 2))) =
    permAscents (1 : Equiv.Perm (Fin 2)) + 1 := by
  rw [permAscents_decomposeFin'Symm]
  decide

example : permDescents (Equiv.Perm.decomposeFin'Symm (Fin.last 2) (1 : Equiv.Perm (Fin 2))) =
    permDescents (1 : Equiv.Perm (Fin 2)) + 1 := by
  rw [permDescents_decomposeFin'Symm]
  decide

end MetaMathlibExt
