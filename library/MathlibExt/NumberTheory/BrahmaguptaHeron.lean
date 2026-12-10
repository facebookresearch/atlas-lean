/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brahmagupta's rational parametrization of Heron triangles

Project the first side onto the line of the base. The signed projection is rational by the
cosine law, and the altitude equals twice the area divided by the base. Each resulting right
triangle gives one positive slope parameter; its signed projection need not be positive.

## References

* A. N. W. Hone, *Heron triangles and the hunt for unicorns*, §2, equations (2.1)–(2.2),
  p. 2, [arXiv:2401.05581v1](https://arxiv.org/abs/2401.05581v1).
-/

namespace MathlibExt.NumberTheory

/-- **Brahmagupta's parametrization of rational Heron triangles.** Positive rational sides
$a,b,c$ with positive rational area $K$ satisfy Heron's equation precisely when there are positive
rationals $p,q,r$ with $r^2\ne pq$ such that $a=(p^2+r^2)/p$, $b=(q^2+r^2)/q$,
$c=(p+q)|r^2-pq|/(pq)$ and $K=rc$. The base is $c$; the parametrization need not be unique.

Source: A. N. W. Hone, *Heron triangles and the hunt for unicorns*, §2, (2.1)–(2.2), p. 2,
[arXiv:2401.05581v1](https://arxiv.org/abs/2401.05581v1). -/
public theorem brahmagupta_heron_iff (a b c K : ℚ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < K ∧
      16 * K ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) ↔
    ∃ p q r : ℚ, 0 < p ∧ 0 < q ∧ 0 < r ∧ r ^ 2 ≠ p * q ∧
      a = (p ^ 2 + r ^ 2) / p ∧ b = (q ^ 2 + r ^ 2) / q ∧
      c = (p + q) * |r ^ 2 - p * q| / (p * q) ∧ K = r * c := by
  constructor
  · rintro ⟨ha, hb, hc, hK, he⟩
    let r := K / c
    let z := (a ^ 2 - b ^ 2 + c ^ 2) / (2 * c)
    have hr : 0 < r := div_pos hK hc
    have ha' : a ^ 2 = z ^ 2 + 4 * r ^ 2 := by
      dsimp [z, r]; field_simp; linear_combination -he
    have hb' : b ^ 2 = (c - z) ^ 2 + 4 * r ^ 2 := by
      dsimp [z, r]; field_simp; linear_combination -he
    let p := (a + z) / 2
    let q := (b + c - z) / 2
    have hp : 0 < p := by
      dsimp [p]; by_contra! H
      nlinarith [mul_nonneg (show 0 ≤ -z - a by linarith)
        (show 0 ≤ -z + a by linarith), sq_pos_of_pos hr]
    have hq : 0 < q := by
      dsimp [q]; by_contra! H
      nlinarith [mul_nonneg (show 0 ≤ z - c - b by linarith)
        (show 0 ≤ z - c + b by linarith), sq_pos_of_pos hr]
    have hA : p * a = p ^ 2 + r ^ 2 := by dsimp [p]; nlinarith only [ha']
    have hB : q * b = q ^ 2 + r ^ 2 := by dsimp [q]; nlinarith only [hb']
    have hC : c = 2 * p + 2 * q - a - b := by dsimp [p, q]; ring
    have hbase : (p + q) * (p * q - r ^ 2) = p * q * c := by
      rw [hC]; linear_combination q * hA + p * hB
    have hlt : r ^ 2 < p * q := by
      have H : 0 < (p + q) * (p * q - r ^ 2) := hbase ▸ by positivity
      exact sub_pos.mp (pos_of_mul_pos_right H (by positivity))
    refine ⟨p, q, r, hp, hq, hr, hlt.ne, (eq_div_iff hp.ne').mpr ?_,
      (eq_div_iff hq.ne').mpr ?_, ?_, ?_⟩
    · simpa [mul_comm] using hA
    · simpa [mul_comm] using hB
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, eq_div_iff (mul_pos hp hq).ne']
      simpa [mul_comm] using hbase.symm
    · dsimp [r]; field_simp
  · rintro ⟨p, q, r, hp, hq, hr, hne, rfl, rfl, rfl, rfl⟩
    have hc : 0 < (p + q)*|r ^ 2 - p * q|/(p * q) := div_pos (mul_pos (add_pos hp hq)
      (abs_pos.mpr (sub_ne_zero.mpr hne))) (mul_pos hp hq)
    refine ⟨by positivity, by positivity, hc, mul_pos hr hc, ?_⟩
    rcases le_total 0 (r ^ 2 - p * q) with H | H
    · rw [abs_of_nonneg H]; field_simp; ring
    · rw [abs_of_nonpos H]; field_simp; ring

end MathlibExt.NumberTheory
