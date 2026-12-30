/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.PeriodicCauchy
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The nonconstant part of the twisted Epstein sum

We sum complete horizontal rows of the principal form $x^2+xy+cy^2$. Subtracting the average
character contribution on each row leaves an absolutely convergent series.
-/

namespace MetaMathlibExt.StarkHeegner

open Real

/-- **A row of the twisted principal form.** For natural $c,k,y$, put
$Q(x,y)=x^2+xy+cy^2$. The row sum is $\sum_{x\in\mathbb Z}(Q(x,y)/k)/Q(x,y)$, where the
numerator is the Jacobi symbol. We use the totalized sum and quotient conventions; the bounds
below concern $k,y>0$ and $4c>1$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§3, (17.11))][openmaths2026classnumbersi]. -/
@[expose] public noncomputable def twistedRow (c k y : ℕ) : ℝ :=
  ∑' x : ℤ, let Q := x ^ 2 + x * y + c * (y : ℤ) ^ 2
    (jacobiSym Q k : ℝ) / Q

/-- **Complete character sum of a horizontal row.** For $Q(x,y)=x^2+xy+cy^2$, sum the Jacobi
symbols $(Q(j,y)/k)$ over the $k$ residues $0\le j<k$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§4, (17.12))][openmaths2026classnumbersi]. -/
@[expose] public def rowCharacterSum (c k y : ℕ) : ℤ :=
  ∑ j : Fin k, jacobiSym ((j.val : ℤ) ^ 2 + j.val * (y : ℤ) + c * (y : ℤ) ^ 2) k

private theorem row_remainder {c k y : ℕ} [NeZero k] {s : ℝ} (hs : 0 < s)
    (hd : s ^ 2 = 4 * c - 1) (hy : 0 < y) :
    let r := exp (-π * s / k)
    |twistedRow c k y - 2 * π * rowCharacterSum c k y / (k * s * y)| ≤
      (4 * π / s) * r ^ y / (1 - r) := by
  intro r
  let b := s * y / 2
  let a := (y : ℝ) / 2
  let Q (x : ℤ) := x ^ 2 + x * y + c * (y : ℤ) ^ 2
  let w (x : ℤ) := (jacobiSym (Q x) k : ℝ)
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hb : 0 < b := by dsimp [b]; positivity
  have hper (m j : ℤ) : w (m * k + j) = w j := by
    apply congrArg (fun v : ℤ ↦ (v : ℝ))
    apply jacobiSym.mod_left'
    exact Int.ModEq.add (Int.ModEq.add (by gcongr; simp [Int.ModEq])
      (Int.ModEq.mul_right _ (by simp [Int.ModEq]))) (Int.ModEq.refl _)
  have hw (j : ℤ) : |w j| ≤ 1 := by
    rcases jacobiSym.trichotomy (Q j) k with h | h | h <;> norm_num [w, h]
  have hmain := (periodic_cauchy_bound k a b hb w hper hw).2
  have hQ (x : ℤ) : (a + x) ^ 2 + b ^ 2 = (Q x : ℝ) := by
    dsimp [a, b, Q]
    push_cast
    linear_combination ((y : ℝ) ^ 2 / 4) * hd
  have hscaled : (∑' x : ℤ, w x * (b / ((a + x) ^ 2 + b ^ 2))) = b * twistedRow c k y := by
    delta twistedRow
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    rw [hQ]
    dsimp [w, Q]
    ring
  have hmean : (∑ j : Fin k, w j) = (rowCharacterSum c k y : ℝ) := by
    delta rowCharacterSum
    simp [w, Q]
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hs) hk)
  have hpwr : exp (-2 * π * (b / k)) = r ^ y := by
    rw [← exp_nat_mul]
    dsimp [b, r]
    congr 1
    ring
  rw [hscaled, hmean, hpwr] at hmain
  have hid : b * (twistedRow c k y - 2 * π * rowCharacterSum c k y / (k * s * y)) =
      b * twistedRow c k y - π / k * rowCharacterSum c k y := by
    dsimp [b]
    field_simp
  rw [← hid, abs_mul, abs_of_pos hb] at hmain
  have hpow : r ^ y ≤ r := pow_le_of_le_one hr.le hr1.le hy.ne'
  have hrat : 2 * π * r ^ y / (1 - r ^ y) ≤ 2 * π * r ^ y / (1 - r) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hb' : s / 2 ≤ b := by
    have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
    dsimp only [b]
    nlinarith only [mul_le_mul_of_nonneg_left hy' hs.le]
  calc
    _ ≤ (2 * π * r ^ y / (1 - r)) / b := (le_div_iff₀ hb).mpr (by
      rw [mul_comm]; exact hmain.trans hrat)
    _ ≤ (2 * π * r ^ y / (1 - r)) / (s / 2) := div_le_div_of_nonneg_left
      (by positivity) (by positivity) hb'
    _ = _ := by ring

/-- **Nonconstant part of the twisted Epstein sum.** Let $s=\sqrt{4c-1}>0$, $k>0$ and
$r=e^{-\pi s/k}$. For $y\ge1$, subtract $2\pi S_y/(ksy)$ from the twisted row sum, where $S_y$
is its complete character sum. The resulting errors are absolutely summable and their sum has
absolute value at most $4\pi r/(s(1-r)^2)$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§6, (17.29)–(17.31))][openmaths2026classnumbersi]. -/
public theorem epstein_nonconstant_bound (c k : ℕ) [NeZero k] {s : ℝ} (hs : 0 < s)
    (hd : s ^ 2 = 4 * c - 1) :
    let r := exp (-π * s / k)
    let err := fun m : ℕ ↦ twistedRow c k (m + 1) -
      2 * π * rowCharacterSum c k (m + 1) / (k * s * (m + 1))
    Summable err ∧ |∑' m, err m| ≤ (4 * π / s) * r / (1 - r) ^ 2 := by
  intro r err
  let C := (4 * π / s) * r / (1 - r)
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hs) hk)
  have hgeo := (hasSum_geometric_of_lt_one hr.le hr1).mul_left C
  have hbound (m : ℕ) : ‖err m‖ ≤ C * r ^ m := by
    have h := row_remainder (c := c) (k := k) hs hd (Nat.succ_pos m)
    dsimp only at h
    rw [Real.norm_eq_abs]
    dsimp only [err]
    push_cast at h
    convert h using 1
    dsimp only [C, r]
    rw [pow_succ]
    ring
  have he := hgeo.summable.of_norm_bounded hbound
  refine ⟨he, ?_⟩
  calc
    |∑' m, err m| ≤ ∑' m, ‖err m‖ := norm_tsum_le_tsum_norm he.norm
    _ ≤ ∑' m : ℕ, C * r ^ m := he.norm.tsum_le_tsum hbound hgeo.summable
    _ = _ := by rw [hgeo.tsum_eq]; dsimp only [C]; simp only [div_eq_mul_inv, ← inv_pow]; ring

end MetaMathlibExt.StarkHeegner
