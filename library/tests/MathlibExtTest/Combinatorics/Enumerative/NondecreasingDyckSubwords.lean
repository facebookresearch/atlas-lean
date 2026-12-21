/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwords
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Tests for subwords in non-decreasing Dyck paths

The tests cover overlapping triples, valley-free paths, and peak and valley totals by semilength.
-/

open MetaMathlibExt DyckStep

example : PowerSeries.coeff 0 (nondecreasingDyckSubwordBivariateGF [U, U, U]) = 0 := by
  simp [nondecreasingDyckSubwordBivariateGF]

example : nondecreasingDyckSubwordTotal [U, U, U] 0 = 0 := by decide +kernel

example : dyckSubwordCount [U, U, U] [U, U, U, U, D, D, D, D] = 2 := by decide

example : nondecreasingDyckSubwordTotal [U, U, U] 4 = 6 := by decide +kernel

example : nondecreasingDyckSubwordTotal [D, U] 1 = 0 := by decide +kernel

-- The alternating path contributes two valleys at semilength three.
example : ((nondecreasingDyckWords 3).filter fun p =>
    dyckSubwordCount [D, U] p.val.toList = 2).card = 1 := by decide +kernel

-- Semilength four is the first at which the non-decreasing restriction removes a path.
example : nondecreasingDyckSubwordTotal [D, U] 4 = 19 := by decide +kernel

example : PowerSeries.coeff 0 (nondecreasingDyckSubwordBivariateGF [U, D]) = 0 := by
  simp [nondecreasingDyckSubwordBivariateGF]

example : nondecreasingDyckSubwordTotal [U, D] 0 = 0 := by decide +kernel

example : nondecreasingDyckSubwordTotal [U, D] 1 = 1 := by decide +kernel

-- Check the last initial value and the first value governed by the homogeneous recurrence.
example : nondecreasingDyckSubwordTotal [U, D] 4 = 32 := by decide +kernel

example : nondecreasingDyckSubwordTotal [U, D] 5 = 99 := by decide +kernel

-- Only UDUDUD contributes two overlapping copies of UDU at semilength three.
example : ((nondecreasingDyckWords 3).filter fun p =>
    dyckSubwordCount [U, D, U] p.val.toList = 2).card = 1 := by decide +kernel

-- Semilength five is the first term determined by the homogeneous recurrence.
example : nondecreasingDyckSubwordTotal [U, D, U] 5 = 46 := by decide +kernel

-- No path of this semilength can contain a run of four up steps.
example : nondecreasingDyckSubwordTotal (List.replicate 4 U) 3 = 0 := by
  decide +kernel

-- Only the pyramid contributes at the threshold.
example : nondecreasingDyckSubwordTotal (List.replicate 4 U) 4 = 1 := by
  decide +kernel

-- At m = 1 and n = 2, the Fibonacci sum is empty and the n - 2 term is at zero.
example : nondecreasingDyckSubwordTotal (List.replicate 1 U) 2 = 4 := by
  have h := (nondecreasingDyck_subword_U_pow 1 (by decide)).1 2 (by decide)
  have h₀ : nondecreasingDyckSubwordTotal (List.replicate 1 U) 0 = 0 := by decide +kernel
  have h₁ : nondecreasingDyckSubwordTotal (List.replicate 1 U) 1 = 1 := by decide +kernel
  rw [show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) - 2 = 0 by decide, h₀, h₁] at h
  norm_num [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 1 - 2)] at h
  exact_mod_cast h

-- Both terms in the correction sum can contribute at this interior point.
example : nondecreasingDyckSubwordTotal (List.replicate 4 U) 6 = 30 := by
  have h := (nondecreasingDyck_subword_U_pow 4 (by decide)).1 6 (by decide)
  have h₄ : nondecreasingDyckSubwordTotal (List.replicate 4 U) 4 = 1 := by decide +kernel
  have h₅ : nondecreasingDyckSubwordTotal (List.replicate 4 U) 5 = 7 := by decide +kernel
  have hi : Finset.Icc 1 (4 - 2 : ℕ) = {1, 2} := by decide
  rw [show (6 : ℕ) - 1 = 5 by decide, show (6 : ℕ) - 2 = 4 by decide, h₄, h₅, hi] at h
  norm_num [Finset.sum_insert, Nat.fib] at h
  exact_mod_cast h

-- The excluded `(m, n) = (1, 2)` really has three peaks, not four.
example : nondecreasingDyckSubwordTotal [U, D] 2 = 3 := by decide +kernel

-- At semilength four the rightmost peaks of height one give a nonzero correction.
example : nondecreasingDyckSubwordTotal [U, D, D] 4 = 14 := by decide +kernel

example : nondecreasingDyckLastPeakCount 3 1 = 2 := by decide +kernel

example : nondecreasingDyckLastPeakCount 2 1 = 1 := by decide +kernel

-- Check the exported recurrence at its first allowed index for an actual down run.
example : (nondecreasingDyckSubwordTotal [U, D, D] 3 : ℤ) =
    3 * (nondecreasingDyckSubwordTotal [U, D, D] 2 : ℤ) -
      nondecreasingDyckSubwordTotal [U, D, D] 1 + 1 := by
  have h := (nondecreasingDyck_subword_U_D_pow 2 (by decide)).1 3 (by decide) (by decide)
  have hl₂ : nondecreasingDyckLastPeakCount 2 1 = 1 := by decide +kernel
  have hl₁ : nondecreasingDyckLastPeakCount 1 1 = 1 := by decide +kernel
  change (nondecreasingDyckSubwordTotal [U, D, D] 3 : ℤ) =
    3 * (nondecreasingDyckSubwordTotal [U, D, D] 2 : ℤ) -
      nondecreasingDyckSubwordTotal [U, D, D] 1 + 1 +
      nondecreasingDyckLastPeakCount 2 1 - nondecreasingDyckLastPeakCount 1 1 at h
  simpa only [hl₂, hl₁, Nat.cast_one, add_sub_cancel_right] using h

-- The first two down steps do not mark; the third and fourth mark overlapping triples.
example : dyckSubwordCount [D, D, D] [U, D] = 0 ∧
    dyckSubwordCount [D, D, D] [U, U, D, D] = 0 ∧
    dyckSubwordCount [D, D, D] [U, U, U, D, D, D] = 1 ∧
    dyckSubwordCount [D, D, D] [U, U, U, U, D, D, D, D] = 2 := by decide

-- An intervening up step keeps the two descents separate.
example : dyckSubwordCount [D, D, D] [U, U, U, D, D, D, U, U, D, D] = 1 := by decide

private theorem markedCoeff (w : List DyckStep) (n k : ℕ) (hn : n ≠ 0) :
    (PowerSeries.coeff n (nondecreasingDyckSubwordBivariateGF w)).coeff k =
      (((nondecreasingDyckWords n).filter fun p =>
        k = dyckSubwordCount w p.val.toList).card : ℤ) := by
  simp [nondecreasingDyckSubwordBivariateGF, hn, Polynomial.coeff_X_pow]

-- The semilength-four marking polynomial is 8 + 4y + y², not just a count of paths.
example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, D, D])).coeff 0 = 8 := by
  rw [markedCoeff [D, D, D] 4 0 (by decide)]
  decide +kernel

example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, D, D])).coeff 1 = 4 := by
  rw [markedCoeff [D, D, D] 4 1 (by decide)]
  decide +kernel

example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, D, D])).coeff 2 = 1 := by
  rw [markedCoeff [D, D, D] 4 2 (by decide)]
  decide +kernel

-- Check the last inhomogeneous coefficient and the first homogeneous term.
example : nondecreasingDyckSubwordTotal [D, D, D] 6 = 97 := by decide +kernel

example : nondecreasingDyckSubwordTotal [D, D, D] 7 = 333 := by
  have h := nondecreasingDyck_subword_DDD.2.2 7 (by decide)
  norm_num [Nat.fib, lucasNumber] at h
  omega

/-! ### DUD: marks at a split valley -/

-- A taller suffix peak starts UU, so the join contributes nothing. A unit peak after a
-- taller pyramid does contribute, and a string of unit peaks gives overlapping copies.
example : dyckSubwordCount [D, U, D] [U, D, U, U, D, D] = 0 ∧
    dyckSubwordCount [D, U, D] [U, U, D, D, U, D] = 1 ∧
    dyckSubwordCount [D, U, D] [U, D, U, D, U, D] = 2 := by decide

-- The semilength-four distribution is 4 + 6y + 2y² + y³.
example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, U, D])).coeff 0 = 4 := by
  rw [markedCoeff [D, U, D] 4 0 (by decide)]
  decide +kernel

example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, U, D])).coeff 1 = 6 := by
  rw [markedCoeff [D, U, D] 4 1 (by decide)]
  decide +kernel

example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, U, D])).coeff 2 = 2 := by
  rw [markedCoeff [D, U, D] 4 2 (by decide)]
  decide +kernel

example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, U, D])).coeff 3 = 1 := by
  rw [markedCoeff [D, U, D] 4 3 (by decide)]
  decide +kernel

-- At y = 0 the marked series counts only paths that avoid DUD. Check its x⁴ coefficient
-- from the bivariate identity against the directly counted earlier coefficients.
example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [D, U, D])).coeff 0 = 4 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let evalZero := PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
  let t := evalZero (nondecreasingDyckSubwordBivariateGF [D, U, D])
  have h₀ : (1 - x ^ 2 + x ^ 3 - x * 2) * t = x * (1 - x - x ^ 2) := by
    simpa [evalZero, t, x, PowerSeries.map_X, PowerSeries.map_C, map_ofNat] using
      congrArg evalZero nondecreasingDyck_subword_DUD.1
  have h : t - x * (x * t) + x * (x * (x * t)) - x * (2 * t) = x - x ^ 2 - x ^ 3 := by
    linear_combination h₀
  have c (n : ℕ) : PowerSeries.coeff n t =
      (PowerSeries.coeff n (nondecreasingDyckSubwordBivariateGF [D, U, D])).coeff 0 := by
    change PowerSeries.coeff n
      (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
        (nondecreasingDyckSubwordBivariateGF [D, U, D])) = _
    rw [PowerSeries.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
    rfl
  have c₁ : PowerSeries.coeff 1 t = 1 := by
    rw [c, markedCoeff [D, U, D] 1 0 (by decide)]
    decide +kernel
  have c₂ : PowerSeries.coeff 2 t = 1 := by
    rw [c, markedCoeff [D, U, D] 2 0 (by decide)]
    decide +kernel
  have c₃ : PowerSeries.coeff 3 t = 2 := by
    rw [c, markedCoeff [D, U, D] 3 0 (by decide)]
    decide +kernel
  have e := congrArg (PowerSeries.coeff 4) h
  norm_num [x, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, c₁, c₂, c₃] at e
  rw [← c]
  omega

-- Check the inhomogeneous term at x³ against direct counting, then use the total GF at x⁴.
example : nondecreasingDyckSubwordTotal [D, U, D] 3 = 4 := by decide +kernel

example : nondecreasingDyckSubwordTotal [D, U, D] 4 = 13 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let t := nondecreasingDyckSubwordTotalGF [D, U, D]
  have h : t - x * (6 * t) + x * (x * (11 * t)) - x * (x * (x * (6 * t))) +
      x * (x * (x * (x * t))) = x ^ 2 - 2 * x ^ 3 := by
    linear_combination nondecreasingDyck_subword_DUD.2.1
  have e := congrArg (PowerSeries.coeff 4) h
  have h₀ : nondecreasingDyckSubwordTotal [D, U, D] 0 = 0 := by decide +kernel
  have h₁ : nondecreasingDyckSubwordTotal [D, U, D] 1 = 0 := by decide +kernel
  have h₂ : nondecreasingDyckSubwordTotal [D, U, D] 2 = 1 := by decide +kernel
  have h₃ : nondecreasingDyckSubwordTotal [D, U, D] 3 = 4 := by decide +kernel
  norm_num [x, t, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow, nondecreasingDyckSubwordTotalGF, h₀, h₁, h₂, h₃] at e
  omega

-- Both even-index terms contribute at n = 5. Compare with a direct word count.
example : nondecreasingDyckSubwordTotal [D, U, D] 5 = 40 := by decide +kernel

example : nondecreasingDyckSubwordTotal [D, U, D] 5 = 40 := by
  have h := nondecreasingDyck_subword_DUD.2.2 5 (by decide)
  norm_num [Nat.fib, lucasNumber] at h
  omega

/-! ### DUU: marks when the suffix starts with two up steps -/

-- A taller suffix peak contributes at the join, a unit peak does not, and consecutive
-- eligible joins are counted separately.
example : dyckSubwordCount [D, U, U] [U, D, U, U, D, D] = 1 ∧
    dyckSubwordCount [D, U, U] [U, U, D, D, U, D] = 0 ∧
    dyckSubwordCount [D, U, U] [U, D, U, U, D, D, U, U, D, D] = 2 := by decide

-- At semilength five the marking polynomial is 11 + 21y + 2y².
example : (PowerSeries.coeff 5 (nondecreasingDyckSubwordBivariateGF [D, U, U])).coeff 0 = 11 ∧
    (PowerSeries.coeff 5 (nondecreasingDyckSubwordBivariateGF [D, U, U])).coeff 1 = 21 ∧
    (PowerSeries.coeff 5 (nondecreasingDyckSubwordBivariateGF [D, U, U])).coeff 2 = 2 := by
  rw [markedCoeff _ 5 0 (by decide), markedCoeff _ 5 1 (by decide), markedCoeff _ 5 2 (by decide)]
  decide +kernel

-- Evaluate the bivariate identity at y = 0 and predict the avoidance count at x⁵.
example : (PowerSeries.coeff 5 (nondecreasingDyckSubwordBivariateGF [D, U, U])).coeff 0 = 11 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let evalZero := PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
  let t := evalZero (nondecreasingDyckSubwordBivariateGF [D, U, U])
  have hn : (1 - 3 * x + x ^ 2 * 3 - x ^ 3) * t = x - x ^ 2 + x ^ 3 := by
    simpa [evalZero, t, x, PowerSeries.map_X, PowerSeries.map_C, map_ofNat] using
      congrArg evalZero nondecreasingDyck_subword_DUU.1
  have h : t - x * (3 * t) + x * (x * (3 * t)) - x * (x * (x * t)) = x - x ^ 2 + x ^ 3 := by
    linear_combination hn
  have c (n : ℕ) : PowerSeries.coeff n t =
      (PowerSeries.coeff n (nondecreasingDyckSubwordBivariateGF [D, U, U])).coeff 0 := by
    change PowerSeries.coeff n
      (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
        (nondecreasingDyckSubwordBivariateGF [D, U, U])) = _
    rw [PowerSeries.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
    rfl
  have c₂ : PowerSeries.coeff 2 t = 2 := by
    rw [c, markedCoeff _ 2 0 (by decide)]
    decide +kernel
  have c₃ : PowerSeries.coeff 3 t = 4 := by
    rw [c, markedCoeff _ 3 0 (by decide)]
    decide +kernel
  have c₄ : PowerSeries.coeff 4 t = 7 := by
    rw [c, markedCoeff _ 4 0 (by decide)]
    decide +kernel
  have e := congrArg (PowerSeries.coeff 5) h
  norm_num [x, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, c₂, c₃, c₄] at e
  rw [← c]
  omega

-- Check the sharp onset at three and the nontrivial total by direct counting.
example : nondecreasingDyckSubwordTotal [D, U, U] 2 = 0 ∧
    nondecreasingDyckSubwordTotal [D, U, U] 3 = 1 ∧
    nondecreasingDyckSubwordTotal [D, U, U] 5 = 25 := by decide +kernel

-- Obtain the same total from the univariate generating function.
example : nondecreasingDyckSubwordTotal [D, U, U] 5 = 25 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let t := nondecreasingDyckSubwordTotalGF [D, U, U]
  have h : t - x * (6 * t) + x * (x * (11 * t)) - x * (x * (x * (6 * t))) +
      x * (x * (x * (x * t))) = x ^ 3 := by
    linear_combination nondecreasingDyck_subword_DUU.2.1
  have e := congrArg (PowerSeries.coeff 5) h
  have h₁ : nondecreasingDyckSubwordTotal [D, U, U] 1 = 0 := by decide +kernel
  have h₂ : nondecreasingDyckSubwordTotal [D, U, U] 2 = 0 := by decide +kernel
  have h₃ : nondecreasingDyckSubwordTotal [D, U, U] 3 = 1 := by decide +kernel
  have h₄ : nondecreasingDyckSubwordTotal [D, U, U] 4 = 6 := by decide +kernel
  norm_num [x, t, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow, nondecreasingDyckSubwordTotalGF, h₁, h₂, h₃, h₄] at e
  omega

-- Both Fibonacci and Lucas terms contribute at semilength five.
example : nondecreasingDyckSubwordTotal [D, U, U] 5 = 25 := by
  have h := nondecreasingDyck_subword_DUU.2.2 5 (by decide)
  norm_num [Nat.fib, lucasNumber] at h
  omega

-- A longer up run still has exactly one factor UUUD, ending at its first down step.
example : dyckSubwordCount [U, U, U, D] [U, U, U, U, D, D, D, D] = 1 := by decide

-- At semilength three, the only path with one marked occurrence is the pyramid.
example : (PowerSeries.coeff 3 (nondecreasingDyckSubwordBivariateGF [U, U, U, D])).coeff 1 = 1 := by
  rw [markedCoeff _ _ _ (by decide)]
  exact_mod_cast (show (((nondecreasingDyckWords 3).filter fun p =>
    1 = dyckSubwordCount [U, U, U, D] p.val.toList).card) = 1 from by decide +kernel)

-- Check the first allowed index and a later index, beyond the numerator terms.
example : nondecreasingDyckSubwordTotal [U, U, U, D] 3 = 1 ∧
    nondecreasingDyckSubwordTotal [U, U, U, D] 7 = 191 := by
  have h₃ := nondecreasingDyck_subword_UUUD.2.2 3 (by decide)
  have h₇ := nondecreasingDyck_subword_UUUD.2.2 7 (by decide)
  norm_num [Nat.fib, lucasNumber] at h₃ h₇
  omega

-- A long ascent contributes at most one occurrence; a new ascent after a down step can add one.
example : dyckSubwordCount [U, U, D] [U, U, U, D, D, D] = 1 ∧
    dyckSubwordCount [U, U, D] [U, U, D, U, U, D, D, D] = 2 ∧
    dyckSubwordCount [U, U, D] [U, D, U, D, U, D] = 0 := by decide

-- Check the first nonzero total and a further coefficient directly from the path model.
example : nondecreasingDyckSubwordTotal [U, U, D] 2 = 1 ∧
    nondecreasingDyckSubwordTotal [U, U, D] 4 = 14 := by decide +kernel

/-! ### UDD: marking a terminal unit descent and counting disjoint occurrences -/

example : dyckSubwordCount [U, D, D] [U, U, D, U, D, D] = 1 ∧
    dyckSubwordCount [U, D, D] [U, U, D, D, U, U, D, D] = 2 := by decide

example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [U, D, D])).coeff 2 = 2 := by
  rw [markedCoeff _ 4 2 (by decide)]
  decide +kernel

-- The specialization at y = 0 has exactly one path at each positive semilength.
example : (PowerSeries.coeff 4 (nondecreasingDyckSubwordBivariateGF [U, D, D])).coeff 0 = 1 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let evalZero := PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
  let t := evalZero (nondecreasingDyckSubwordBivariateGF [U, D, D])
  have h : ((1 - 3 * x + x ^ 2 * 2) * (1 - 2 * x + x ^ 2)) * t =
      (1 - x) * (1 - 2 * x) * (1 - x) * x := by
    simpa [evalZero, t, x, PowerSeries.map_X, PowerSeries.map_C, map_ofNat] using
      congrArg evalZero nondecreasingDyck_subword_UDD.1
  have hne : (1 - x) ^ 2 * (1 - 2 * x) ≠ 0 := by
    intro e
    have c := congrArg PowerSeries.constantCoeff e
    simp [x] at c
  have h' : (1 - x) * t = x := by
    apply mul_left_cancel₀ hne
    linear_combination h
  have c (n : ℕ) : PowerSeries.coeff n t =
      (PowerSeries.coeff n (nondecreasingDyckSubwordBivariateGF [U, D, D])).coeff 0 := by
    change PowerSeries.coeff n (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
      (nondecreasingDyckSubwordBivariateGF [U, D, D])) = _
    rw [PowerSeries.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
    rfl
  have c₃ : PowerSeries.coeff 3 t = 1 := by
    rw [c, markedCoeff _ 3 0 (by decide)]
    decide +kernel
  have e : t - x * t = x := by linear_combination h'
  have f := congrArg (PowerSeries.coeff 4) e
  norm_num [x, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, c₃] at f
  rw [← c]
  omega

example : nondecreasingDyckSubwordTotal [U, D, D] 0 = 0 ∧
    nondecreasingDyckSubwordTotal [U, D, D] 1 = 0 ∧
    nondecreasingDyckSubwordTotal [U, D, D] 2 = 1 := by decide +kernel

-- The total-series numerator still contributes at semilength four.
example : nondecreasingDyckSubwordTotal [U, D, D] 4 = 14 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let t := nondecreasingDyckSubwordTotalGF [U, D, D]
  have h : t - x * (8 * t) + x * (x * (23 * t)) - x * (x * (x * (28 * t))) +
      x * (x * (x * (x * (13 * t)))) - x * (x * (x * (x * (x * (2 * t))))) =
      x ^ 2 - 4 * x ^ 3 + 5 * x ^ 4 - 3 * x ^ 5 + x ^ 6 := by
    linear_combination nondecreasingDyck_subword_UDD.2.1
  have c₀ : nondecreasingDyckSubwordTotal [U, D, D] 0 = 0 := by decide +kernel
  have c₁ : nondecreasingDyckSubwordTotal [U, D, D] 1 = 0 := by decide +kernel
  have c₂ : nondecreasingDyckSubwordTotal [U, D, D] 2 = 1 := by decide +kernel
  have c₃ : nondecreasingDyckSubwordTotal [U, D, D] 3 = 4 := by decide +kernel
  have e := congrArg (PowerSeries.coeff 4) h
  norm_num [x, t, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow, nondecreasingDyckSubwordTotalGF, c₀, c₁, c₂, c₃] at e
  omega

-- The endpoint and a later index test the geometric correction as well as both even-index terms.
example : nondecreasingDyckSubwordTotal [U, D, D] 2 = 1 ∧
    nondecreasingDyckSubwordTotal [U, D, D] 5 = 45 := by
  have h₂ := nondecreasingDyck_subword_UDD.2.2 2 (by decide)
  have h₅ := nondecreasingDyck_subword_UDD.2.2 5 (by decide)
  norm_num [Nat.fib, lucasNumber] at h₂ h₅
  omega

-- The empty path and semilength two contribute no DDU; UUDDUD gives the first occurrence.
example : nondecreasingDyckSubwordTotal [D, D, U] 0 = 0 := by decide +kernel

example : nondecreasingDyckSubwordTotal [D, D, U] 2 = 0 := by decide +kernel

example : nondecreasingDyckSubwordTotal [D, D, U] 3 = 1 := by decide +kernel

-- At semilength five, one path already has two occurrences (as counted by the marking series).
example : ((nondecreasingDyckWords 5).filter fun p =>
    dyckSubwordCount [D, D, U] p.val.toList = 2).card = 1 := by decide +kernel
