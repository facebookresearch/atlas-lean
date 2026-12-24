/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Formal renewal algebra for overlapping pattern counts -/

open PowerSeries

@[expose] public section

namespace MathlibExt.Combinatorics.Words.MarkovPatternCounts

/-- For a formal series with constant coefficient one, this is its power-series inverse.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (7)–(12). -/
noncomputable def invOne {S : Type*} [Ring S] (f : PowerSeries S) : PowerSeries S :=
  f.invOfUnit 1

/-- The formal geometric expansion in an independent variable, with coefficients `a^n`.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (7), (12) and (39). -/
noncomputable def geom {S : Type*} [Ring S] (a : S) : PowerSeries S := PowerSeries.mk (a ^ ·)

/-- A geometric series is the inverse of `1 - X*C a`, with no analytic convergence hypothesis.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (7), (12) and (39).

The coefficient identity is derived formally, including for matrix coefficients. -/
theorem one_sub_mul_geom {S : Type*} [Ring S] (a : S) :
    (1 - X * C a) * geom a = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, mul_assoc, map_sub]
  cases n with
  | zero => simp [geom, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_C_mul]
    simp [geom, pow_succ']

/-- The geometric expansion agrees with the constant-one inverse.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (7). -/
theorem geom_eq_inv {S : Type*} [Ring S] (a : S) :
    geom a = invOne (1 - X * C a) := by
  have h := invOfUnit_mul (1 - X * C a) 1 (by simp)
  calc
    geom a = (invOne (1 - X * C a) * (1 - X * C a)) * geom a := by
      rw [invOne, h, one_mul]
    _ = invOne (1 - X * C a) := by rw [mul_assoc, one_sub_mul_geom, mul_one]

/-- The denominator `D = (1-z)A + W (1 + (1-z)F)`, where `W = z^m p`.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (11). -/
noncomputable def denominator (A F W : PowerSeries ℝ) : PowerSeries ℝ :=
  (1 - X) * A + W * (1 + (1 - X) * F)

/-- The all-return series includes the immediate return, overlaps, and nonoverlapping returns.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (39). -/
noncomputable def allReturns (A F W : PowerSeries ℝ) : PowerSeries ℝ :=
  A + W * (geom 1 + F)

/-- Multiplying the all-return series by `1-z` removes the pole in its geometric part.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (11) and (39). -/
theorem denominator_eq_mul (A F W : PowerSeries ℝ) :
    denominator A F W = (1 - X) * allReturns A F W := by
  have h : (1 - X : PowerSeries ℝ) * geom 1 = 1 := by simpa using one_sub_mul_geom (1 : ℝ)
  unfold denominator allReturns
  calc
    _ = (1 - X) * A + W * ((1 - X) * geom 1 + (1 - X) * F) := by rw [h]
    _ = _ := by ring

/-- The denominator is normalized by the full overlap; `W` has positive degree.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (4) and (11). -/
theorem denominator_constant (A F W : PowerSeries ℝ)
    (hA : constantCoeff A = 1) (hW : constantCoeff W = 0) :
    constantCoeff (denominator A F W) = 1 := by
  simp [denominator, hA, hW]

private theorem solve_mul {D x y : PowerSeries ℝ} (hd : constantCoeff D = 1) (h : x * D = y) :
    x = y * invOne D := by
  have hi : D * invOne D = 1 := mul_invOfUnit D 1 (by simpa using hd)
  calc
    x = x * (D * invOne D) := by rw [hi, mul_one]
    _ = y * invOne D := by rw [← mul_assoc, h]

/-- The formal renewal equations imply the first-hit, next-gap and survival fractions.
The zero-count term is the separate survival series of the first hit.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (8)–(11), Lemma 3.1 and its zero-count discussion.

This is the algebraic step from the renewal identities, not their probabilistic justification. -/
theorem solve_renewal (A F W R M U Z : PowerSeries ℝ)
    (hA : constantCoeff A = 1) (hW : constantCoeff W = 0)
    (hR : R * allReturns A F W = W * geom 1)
    (hM : (1 - M) * allReturns A F W = 1)
    (hU : U * (1 - X) = 1 - M) (hZ : Z * (1 - X) = 1 - R) :
    R = W * invOne (denominator A F W) ∧
    M = 1 + (X - 1) * invOne (denominator A F W) ∧
    U = invOne (denominator A F W) ∧
    Z = (1 - R) * invOne (1 - X) := by
  let D := denominator A F W
  let K := allReturns A F W
  have hd : constantCoeff D = 1 := denominator_constant A F W hA hW
  have hDK : D = (1 - X) * K := denominator_eq_mul A F W
  have hg : (1 - X : PowerSeries ℝ) * geom 1 = 1 := by simpa using one_sub_mul_geom (1 : ℝ)
  have hRd : R * D = W := by
    rw [hDK, show R * ((1 - X) * K) = (R * K) * (1 - X) by ring, hR]
    rw [mul_assoc, mul_comm (geom 1), hg, mul_one]
  have hMd : (1 - M) * D = 1 - X := by
    rw [hDK, show (1 - M) * ((1 - X) * K) = ((1 - M) * K) * (1 - X) by ring, hM, one_mul]
  have hUd : U * D = 1 := by rw [hDK, ← mul_assoc, hU, hM]
  refine ⟨solve_mul hd hRd, ?_, ?_, solve_mul (by simp) hZ⟩
  · have hh := solve_mul hd hMd
    calc
      M = 1 - (1 - M) := by ring
      _ = _ := by rw [hh]; ring
  · simpa only [one_mul] using solve_mul hd hUd

/-- Mark positive counts by powers of a second variable. The zero-count coefficient is zero.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (5). -/
noncomputable def positiveCounts (T : ℕ → PowerSeries ℝ) : PowerSeries (PowerSeries ℝ) :=
  PowerSeries.mk fun n => if n = 0 then 0 else T n

/-- Mark all counts, including the constant-in-`u` term for no occurrences.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eq. (5) and the zero-count discussion after Lemma 3.1. -/
noncomputable def allCounts (T : ℕ → PowerSeries ℝ) : PowerSeries (PowerSeries ℝ) :=
  PowerSeries.mk T

/-- If exact positive counts factor as `R M^(r-1) U`, marking by `u` gives
`R U u/(1-u M)`. Adding the constant `T 0` gives the unrestricted marked series.

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Eqs. (5)–(7). -/
theorem marked_counts (T : ℕ → PowerSeries ℝ) (R M U : PowerSeries ℝ)
    (h : ∀ r : ℕ, 0 < r → T r = R * M ^ (r - 1) * U) :
    positiveCounts T = X * C (R * U) * invOne (1 - X * C M) ∧
    allCounts T = C (T 0) + X * C (R * U) * invOne (1 - X * C M) := by
  rw [← geom_eq_inv M, mul_assoc]
  constructor <;> apply PowerSeries.ext <;> intro n <;> cases n with
  | zero => simp [positiveCounts, allCounts, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [positiveCounts, allCounts, coeff_mk, coeff_succ_X_mul, coeff_C_mul,
      geom, map_add, coeff_C, Nat.succ_ne_zero, ite_false,
      h (n + 1) (Nat.succ_pos n), Nat.add_sub_cancel]
    ring

end MathlibExt.Combinatorics.Words.MarkovPatternCounts
