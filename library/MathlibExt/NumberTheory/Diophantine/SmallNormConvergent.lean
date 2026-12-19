/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Convergents from small values of the Pell form

## References

- Keith Conrad, [*Pell's Equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
  §5, Theorem 5.1, pp. 10–11.
-/

namespace Pell

open scoped Real

-- Integrality gives a lower bound for x/y even when the norm is negative.
private lemma abs_norm_mul_le {d x y N : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hN : x ^ 2 - d * y ^ 2 = N) (hm : |N| ^ 2 ≤ d) : |N| * y ≤ x := by
  by_contra! h
  have hgap : 1 ≤ |N| * y - x := by omega
  have hy1 : 1 ≤ y := by omega
  have hmy : |N| ≤ |N| * y := by simpa using mul_le_mul_of_nonneg_left hy1 (abs_nonneg N)
  have hprod := mul_le_mul_of_nonneg_right hgap (show 0 ≤ |N| * y + x by omega)
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg y), neg_le_abs N]

/-- **Small-norm Pell solutions give convergents.** For a positive nonsquare integer $d$,
if positive integers $x,y$ satisfy $x^2-dy^2=N$ with $|N|<\sqrt d$, then $x/y$ equals a
regular continued-fraction convergent of $\sqrt d$, as a rational value.

Source: Keith Conrad, *Pell's Equation, II*, §5, Theorem 5.1, pp. 10–11. -/
public theorem exists_convergent_of_small_norm {d : ℕ} (hd : ¬IsSquare d) {x y N : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hN : x ^ 2 - d * y ^ 2 = N) (hsmall : |(N : ℝ)| < √d) :
    ∃ k : ℕ, (GenContFract.of (√d : ℝ)).convs k = (x : ℝ) / y := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ ⟨0, rfl⟩))
  have hs := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
  have hspos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd0)
  have hm : |N| ^ 2 ≤ (d : ℤ) := by
    have hsq := sq_lt_sq' (show -√(d : ℝ) < |(N : ℝ)| by linarith [abs_nonneg (N : ℝ)]) hsmall
    rw [hs] at hsq
    exact_mod_cast hsq.le
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hnorm : (x : ℝ) ^ 2 - d * (y : ℝ) ^ 2 = N := by exact_mod_cast hN
  let q := Rat.divInt x y
  have hq : (q : ℝ) = (x : ℝ) / y := by simp [q, Rat.divInt_eq_div]
  have hlow : |(N : ℝ)| ≤ q := by
    rw [hq, le_div_iff₀ hy']
    exact_mod_cast abs_norm_mul_le hx hy hN hm
  have hsum : 2 * |(N : ℝ)| < q + √d := by linarith
  have hsum₀ : 0 < (q : ℝ) + √d := by linarith [abs_nonneg (N : ℝ)]
  have hprod : ((q : ℝ) - √d) * (q + √d) * y ^ 2 = N := by
    rw [hq]
    field_simp
    nlinarith [hs, hnorm, show (√(d : ℝ)) ^ 2 * y ^ 2 = d * (y : ℝ) ^ 2 by rw [hs]]
  have herr := congrArg abs hprod
  simp only [abs_mul, abs_of_pos hsum₀, abs_of_nonneg (sq_nonneg (y : ℝ))] at herr
  have hden : (q.den : ℝ) ≤ y := by exact_mod_cast Int.le_of_dvd hy (Rat.den_dvd x y)
  rw [← hq]
  apply Real.exists_convs_eq_rat
  calc
    |√d - q| < 1 / (2 * (y : ℝ) ^ 2) := by
      rw [abs_sub_comm, lt_div_iff₀ (by positivity)]
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right h hsum₀.le]
    _ ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by gcongr

end Pell
