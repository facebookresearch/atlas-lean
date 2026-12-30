/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
import MathlibExt.NumberTheory.PrimeCounting.ArithmeticLargeSieve
import Mathlib.Tactic.Abel

/-!
# Spacing of reduced fractions modulo one

Taking complements sends fractions in $(0,1]$ to fractions in $[0,1)$ without changing
any distance on the circle. This lets the spacing estimate include the endpoint $1$.
-/

namespace MathlibExt.NumberTheory

private theorem complement_div {a q : ℕ} (haq : a ≤ q) (hq : 0 < q) :
    ((q - a : ℕ) : ℝ) / q = 1 - (a : ℝ) / q := by
  rw [Nat.cast_sub haq, sub_div, div_self (Nat.cast_ne_zero.mpr hq.ne')]

/-- **Spacing of reduced fractions modulo one.** Let $Q$ be a positive integer and let
$a/q$ and $b/r$ be distinct reduced fractions with $1 \le a \le q \le Q$ and
$1 \le b \le r \le Q$. Writing $\|x\|=\min_{k\in\mathbb Z}|x-k|$, we have
$\|a/q-b/r\|\ge 1/(qr)\ge 1/Q^2$. The coprimality assumptions describe the reduced
fractions in the statement; distinctness alone suffices for the estimate in this range.

Source: [H. L. Montgomery and R. C. Vaughan, *The large sieve* (1973, §2, p. 123,
before (2.6))][montgomeryVaughan1973LargeSieve]. -/
public theorem fareyFractionSpacing {Q a b q r : ℕ} (hQ : 0 < Q)
    (ha : 1 ≤ a) (haq : a ≤ q) (hqQ : q ≤ Q) (hb : 1 ≤ b) (hbr : b ≤ r) (hrQ : r ≤ Q)
    (_haqCop : a.Coprime q) (_hbrCop : b.Coprime r) (hne : (a : ℝ) / q ≠ (b : ℝ) / r) :
    1 / ((q : ℝ) * r) ≤ MetaMathlibExt.distToNearestInt ((a : ℝ) / q - (b : ℝ) / r) ∧
      1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * r) := by
  have hq : 0 < q := ha.trans haq
  have hr : 0 < r := hb.trans hbr
  have hdiff : ((r - b : ℕ) : ℝ) / r - ((q - a : ℕ) : ℝ) / q = (a : ℝ) / q - (b : ℝ) / r := by
    rw [complement_div hbr hr, complement_div haq hq]
    abel
  have hcross : (r - b) * q ≠ (q - a) * r := by
    intro heq
    have hsame : ((r - b : ℕ) : ℝ) / r = ((q - a : ℕ) : ℝ) / q :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr hr.ne') (Nat.cast_ne_zero.mpr hq.ne')).2
        (by exact_mod_cast heq)
    exact hne (sub_eq_zero.mp (hdiff.symm.trans (sub_eq_zero.mpr hsame)))
  have hsep := PrimeCounting.btFareySpacing (r - b) (q - a) r q q hr hq
    (Nat.sub_lt hr hb) (Nat.sub_lt hq ha) le_rfl hcross
  rw [hdiff, UnitAddCircle.norm_eq, mul_comm (r : ℝ)] at hsep
  refine ⟨hsep, one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hr)) ?_⟩
  rw [sq]
  exact mul_le_mul (Nat.cast_le.mpr hqQ) (Nat.cast_le.mpr hrQ)
    (Nat.cast_nonneg r) (Nat.cast_pos.mpr hQ).le

end MathlibExt.NumberTheory
