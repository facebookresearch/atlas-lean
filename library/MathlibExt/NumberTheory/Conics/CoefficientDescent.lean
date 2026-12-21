/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Reduce the coefficient of a quadratic norm conic

## References

* D. Simon, [*Rational points on conics and generalizations*](https://www.mathe2.uni-bayreuth.de/stoll/workshop2005/ConicsSimon.pdf), §3, pp. 1–2, steps (1)–(3).
-/

namespace Int

private theorem transfer {a b c r : ℚ} (hb : b ≠ 0) (hr : r ^ 2 - a = b * c)
    (h : ∃ x y : ℚ, x ^ 2 - a * y ^ 2 = b) : ∃ x y : ℚ, x ^ 2 - a * y ^ 2 = c := by
  obtain ⟨x, y, H⟩ := h
  refine ⟨(r*x - a*y)/b, (x-r*y)/b, ?_⟩
  field_simp
  linear_combination (r^2 - a) * H + b * hr

/-- **Legendre's coefficient-reducing step.** Suppose $2\le b$, $|a|\le b$, and the integer
$a$ is a square modulo $b$ but is not an integer square. There are integers $r,c$ with
$2|r|\le b$, $r^2-a=bc$ and $0<|c|<b$. The conics $X^2-aY^2=b$ and $X^2-aY^2=c$
are either both soluble over $\mathbb Q$ or both insoluble.

Source: D. Simon, [*Rational points on conics and generalizations*](https://www.mathe2.uni-bayreuth.de/stoll/workshop2005/ConicsSimon.pdf),
§3, steps (1)–(3), pp. 1–2; the version without squarefreeness, with $0<|c|<b$, is derived here. -/
public theorem exists_smaller_norm_coefficient {a b t : ℤ} (hb : 2 ≤ b) (ha : |a| ≤ b)
    (hn : ¬IsSquare a) (ht : t ^ 2 ≡ a [ZMOD b]) :
    ∃ r c : ℤ, 2 * |r| ≤ b ∧ r ^ 2 - a = b * c ∧ 0 < |c| ∧ |c| < b ∧
      ((∃ x y : ℚ, x ^ 2 - a * y ^ 2 = b) ↔ ∃ x y : ℚ, x ^ 2 - a * y ^ 2 = c) := by
  let u := t % b
  have hu : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have hul : u < b := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨r, hrt, hr⟩ : ∃ r : ℤ, r ≡ t [ZMOD b] ∧ 2 * |r| ≤ b := by
    by_cases h : 2 * u ≤ b
    · exact ⟨u, by simp [u, Int.ModEq], by rwa [abs_of_nonneg hu]⟩
    · refine ⟨u-b, by simp [u, Int.ModEq], ?_⟩
      rw [abs_of_neg (by omega : u - b < 0)]; omega
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp ((hrt.pow 2).trans ht)
  let c := -v
  have he : r ^ 2 - a = b*c := by dsimp [c]; linarith
  have hc : c ≠ 0 := by
    intro H; apply hn; refine ⟨r, ?_⟩; rw [H, mul_zero] at he; nlinarith
  have hr' : 4 * r^2 ≤ b^2 := by
    have H := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |r|) hr
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at H; nlinarith
    · rw [abs_of_nonpos h] at H; nlinarith
  have hsmall : |c| < b := by
    have ⟨h1,h2⟩ := abs_le.mp ha
    by_contra! H
    rcases le_total 0 c with hc' | hc'
    · rw [abs_of_nonneg hc'] at H
      nlinarith [mul_le_mul_of_nonneg_left H (by omega : 0 ≤ b),
        mul_nonneg (by omega : 0 ≤ b-2) (by omega : 0 ≤ b)]
    · rw [abs_of_nonpos hc'] at H
      nlinarith [mul_le_mul_of_nonneg_left H (by omega : 0 ≤ b), sq_nonneg r,
        mul_nonneg (by omega : 0 ≤ b-2) (by omega : 0 ≤ b)]
  have hq : (r : ℚ)^2 - a = b*c := by exact_mod_cast he
  refine ⟨r,c,hr,he,abs_pos.mpr hc,hsmall,transfer (by exact_mod_cast (by omega : b ≠ 0)) hq,?_⟩
  exact transfer (by exact_mod_cast hc) (by simpa [mul_comm] using hq)

end Int
