/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CentralBinomProductEquationLeTen
public import MathlibExt.NumberTheory.CentralBinomProductEquationOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSmall
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubTwo
public import MathlibExt.NumberTheory.CentralBinomProductInequality
public import
  MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeCentralBinomMulChooseSubThree
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfLargeA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The central binomial product equation for large sums

`MetaMathlibExt.centralBinom_add_ne_of_two_le_of_large` excludes equality for positive
`a` and `b` when `x ≥ 2` and `a + b ≥ 150`. For `121 * a < 171 * x`, the shifted product
grows strictly faster than the central binomial coefficient as `b` increases.
-/

namespace MetaMathlibExt

@[expose] public section

private lemma shifted_product_step (x a b : ℕ) (hx : 2 ≤ x) (ha : 0 < a)
    (hax : 2 * a ≤ 3 * x)
    (h : (a + b).centralBinom ≤ a.centralBinom * (x + 2 * b).choose b) :
    (a + (b + 1)).centralBinom < a.centralBinom * (x + 2 * (b + 1)).choose (b + 1) := by
  let k := a + b
  let n := x + 2 * b
  have hc : (n + 1 + 1).choose (b + 1) * (b + 1) * (x + b + 1) =
      (n + 1 + 1) * (n.choose b * (n + 1)) := by
    rw [← Nat.add_one_mul_choose_eq, mul_assoc, Nat.choose_mul_succ_eq,
      show n + 1 - b = x + b + 1 by dsimp [n]; omega]
  -- After clearing denominators, the difference of the growth factors is
  -- (x * (x + 1) - 2 * a) * (b + 1) + a * x * (x - 1).
  have hg : 2 * (2 * k + 1) * (b + 1) * (x + b + 1) <
      (k + 1) * (n + 1 + 1) * (n + 1) := by
    have hquad : 2 * a ≤ x * (x + 1) :=
      hax.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left x (by omega))
    dsimp [k, n]
    linarith only [Nat.mul_le_mul_right (b + 1) hquad,
      Nat.mul_lt_mul_of_pos_left (show 1 < x by omega) (Nat.mul_pos ha (by omega : 0 < x))]
  change k.centralBinom ≤ a.centralBinom * n.choose b at h
  rw [← add_assoc, show x + 2 * (b + 1) = n + 1 + 1 by dsimp [n]; omega]
  apply Nat.lt_of_mul_lt_mul_left (a := (k + 1) * (b + 1) * (x + b + 1))
  calc
    _ = (k + 1) * (k + 1).centralBinom * (b + 1) * (x + b + 1) := by
      dsimp [k]
      ring
    _ = (2 * (2 * k + 1) * (b + 1) * (x + b + 1)) * k.centralBinom := by
      rw [Nat.succ_mul_centralBinom_succ]
      ring
    _ < (k + 1) * (n + 1 + 1) * (n + 1) * k.centralBinom :=
      Nat.mul_lt_mul_of_pos_right hg (Nat.centralBinom_pos k)
    _ ≤ (k + 1) * (n + 1 + 1) * (n + 1) * (a.centralBinom * n.choose b) :=
      Nat.mul_le_mul_left _ h
    _ = (k + 1) * a.centralBinom * ((n + 1 + 1) * (n.choose b * (n + 1))) := by ring
    _ = _ := by rw [← hc]; ring

/-- **No large solutions of the central binomial product equation with shift at least two.**
For natural numbers $a$, $b$, $x$ with $a \ge 1$, $b \ge 1$, $x \ge 2$ and $a + b \ge 150$, we have
$\binom{2(a+b)}{a+b} \ne \binom{2a}{a}\binom{x+2b}{b}$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Proposition 3 (`integers-2026-A26-prop-3`). -/
public theorem centralBinom_add_ne_of_two_le_of_large (x a b : ℕ) (hx : 2 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hk : 150 ≤ a + b) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  by_cases hax : 171 * x ≤ 121 * a
  · exact centralBinom_add_ne_of_large_a x a b hx hb hk hax
  have hbound : 2 * a ≤ 3 * x := by omega
  clear hk
  apply ne_of_lt
  induction b with
  | zero => omega
  | succ b ih =>
    apply shifted_product_step x a b hx ha hbound
    rcases b.eq_zero_or_pos with rfl | hb'
    · simp
    · exact (ih hb').le

end

end MetaMathlibExt
