/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An elementary bound for a quadratic inequality

If `α, β > 0`, `M ≥ 0` and `M - α √M ≤ β`, then `M` is at most the square of the positive root of
`X² - α X - β`: the "Fait" of §6.8 in É. Gaudron and G. Rémond, *Théorème des périodes et degrés
minimaux d'isogénies*, arXiv:1105.1230v1, p. 23, stated as `GaudronRemond.le_of_sub_mul_sqrt_le`.
-/

@[expose] public section

open Real

namespace GaudronRemond

/-- **An elementary bound for a quadratic inequality.** Let $\alpha$ be a real number, $\beta > 0$
a positive real number, and $M \ge 0$ a real number. If $M - \alpha \sqrt{M} \le \beta$, then

$$M \le \beta \Bigl(\frac{\alpha}{2 \sqrt{\beta}} + \sqrt{1 + \frac{\alpha^2}{4 \beta}}\Bigr)^2.$$

The right side is $\bigl(\frac{\alpha}{2} + \sqrt{\beta + \frac{\alpha^2}{4}}\bigr)^2$, the square
of the positive root of $X^2 - \alpha X - \beta$, and $\sqrt{M}$ is at most that root.

Gaudron and Rémond state this for $\alpha > 0$; the bound for arbitrary real $\alpha$ is derived
here.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, the "Fait" after inequality (16), §6.8,
p. 23. -/
theorem le_of_sub_mul_sqrt_le {α β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (h : M - α * √M ≤ β) :
    M ≤ β * (α / (2 * √β) + √(1 + α ^ 2 / (4 * β))) ^ 2 := by
  set q := √(1 + α ^ 2 / (4 * β)) with hq
  have hb0 : 0 < √β := sqrt_pos.2 hβ
  have hbsq : √β ^ 2 = β := sq_sqrt hβ.le
  have hq0 : 0 ≤ q := sqrt_nonneg _
  have hqsq : q ^ 2 = 1 + α ^ 2 / (4 * β) := sq_sqrt (by positivity)
  have hssq : √M ^ 2 = M := sq_sqrt hM
  -- `(√β q)² = β + α²/4`, the discriminant term.
  have hbq : (√β * q) ^ 2 = β + α ^ 2 / 4 := by
    rw [mul_pow, hbsq, hqsq]
    field_simp
  -- The right side is `(α/2 + √β q)²`.
  have hrhs : β * (α / (2 * √β) + q) ^ 2 = (α / 2 + √β * q) ^ 2 := by
    calc β * (α / (2 * √β) + q) ^ 2 = (√β * (α / (2 * √β) + q)) ^ 2 := by rw [mul_pow, hbsq]
      _ = (α / 2 + √β * q) ^ 2 := by
          congr 1
          field_simp
  -- `√M` is at most the positive root `α/2 + √β q`.
  have hs : √M ≤ α / 2 + √β * q := by
    by_contra hlt
    have h1 : √β * q < √M - α / 2 := by linarith [not_le.mp hlt]
    have h2 : (√β * q) ^ 2 < (√M - α / 2) ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    nlinarith
  rw [hrhs, ← hssq]
  exact pow_le_pow_left₀ (sqrt_nonneg _) hs 2

end GaudronRemond
