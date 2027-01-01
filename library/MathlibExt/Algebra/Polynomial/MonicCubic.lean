/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CubicDiscriminant
public import MathlibExt.Algebra.Polynomial.RealRooted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real roots and discriminant of a monic cubic

For `X³ + a X² + b X + c` with real roots, `a² - 3b` is half the sum of the squared differences
of the roots. If the roots are not all equal, this gives the side length of an equilateral triangle
whose vertices lie over the roots. When `a² > 3b`, the discriminant changes sign at two values of
`c`. Their midpoint is `ab/3 - 2a³/27`, and their distance from it is `2r³`, where `r` is one third
of the square root of `a² - 3b`.
-/

namespace Cubic

/- Compute one squared side length. Cycling the three coordinates gives the other two sides. -/
private theorem side_sq (x y z : ℝ) :
    dist (⟨x, (y - z) / Real.sqrt 3⟩ : ℂ) ⟨y, (z - x) / Real.sqrt 3⟩ ^ 2 =
      4 / 3 * ((x + y + z) ^ 2 - 3 * (x * y + x * z + y * z)) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  dsimp only
  rw [← sub_div, div_mul_div_comm, ← pow_two (Real.sqrt 3), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- **An equilateral triangle over the roots of a monic cubic.** Suppose the real roots of
$X^3+aX^2+bX+c$, with multiplicity, are $x,y,z$ and are not all equal. Put
$r=\sqrt{a^2-3b}/3$. In the complex plane take $P=(x,(y-z)/\sqrt3)$, $Q=(y,(z-x)/\sqrt3)$
and $R=(z,(x-y)/\sqrt3)$. These points project to $x,y,z$ on the real axis and form an
equilateral triangle of side $2\sqrt3\,r$ with centroid $(-a/3,0)$. The roots may be listed in
any order, in particular in decreasing order with ties allowed.

See also Emil M. Prodanov, The Siebeck–Marden–Northshield Theorem and the Real Roots of the
Symbolic Cubic Equation, Results in Mathematics 77 (2022), Article 126 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem equilateral_triangle_of_real_roots {a b c x y z : ℝ} (hne : ¬(x = y ∧ y = z))
    (h : (map Complex.ofRealHom ⟨1, a, b, c⟩).roots = {(x : ℂ), (y : ℂ), (z : ℂ)}) :
    let P : ℂ := ⟨x, (y - z) / Real.sqrt 3⟩
    let Q : ℂ := ⟨y, (z - x) / Real.sqrt 3⟩
    let R : ℂ := ⟨z, (x - y) / Real.sqrt 3⟩
    let r := Real.sqrt (a ^ 2 - 3 * b) / 3
    (map Complex.ofRealHom ⟨1, a, b, c⟩).toPoly.IsRealRooted ∧
      P.re = x ∧ Q.re = y ∧ R.re = z ∧ (P + Q + R) / 3 = ((-a / 3 : ℝ) : ℂ) ∧ 0 < r ∧
      dist P Q = 2 * Real.sqrt 3 * r ∧ dist Q R = 2 * Real.sqrt 3 * r ∧
      dist R P = 2 * Real.sqrt 3 * r := by
  have ha : a = -(x + y + z) := by
    simpa using congrArg Complex.re (b_eq_three_roots (by simp) h)
  have hb : b = x * y + x * z + y * z := by
    simpa using congrArg Complex.re (c_eq_three_roots (by simp) h)
  have hpos : 0 < a ^ 2 - 3 * b := by
    rw [ha, hb]
    rcases not_and_or.mp hne with hx | hy
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx), sq_nonneg (x-z), sq_nonneg (y-z)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hy), sq_nonneg (x-z), sq_nonneg (x-y)]
  intro P Q R r
  have hr : 0 < r := by unfold r; positivity
  refine ⟨?_, rfl, rfl, rfl, ?_, hr, ?_⟩
  · intro w hw
    change _ ∈ (map Complex.ofRealHom ⟨1, a, b, c⟩).roots at hw
    rw [h] at hw
    have he : w = x ∨ w = y ∨ w = z := by simpa using hw
    rcases he with rfl | rfl | rfl <;> simp
  · rw [ha, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    congr 1
    apply Complex.ext <;> simp [P, Q, R]
    ring
  have hs : (2 * Real.sqrt 3 * r) ^ 2 = 4 / 3 * (a ^ 2 - 3 * b) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    unfold r
    rw [div_pow, Real.sq_sqrt hpos.le]
    ring
  have hn : 0 ≤ 2 * Real.sqrt 3 * r := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> apply (sq_eq_sq₀ dist_nonneg hn).mp <;>
    rw [hs, ha, hb, side_sq] <;> ring

/-- **Sign thresholds for the discriminant of a monic cubic.** For real $a,b,c$ with $b<a^2/3$,
put $r=\sqrt{a^2-3b}/3$, $c_0=ab/3-2a^3/27$ and $c_2=c_0-2r^3$, $c_1=c_0+2r^3$.
The discriminant $-27c^2+(18ab-4a^3)c+a^2b^2-4b^3$ of $X^3+aX^2+bX+c$ is positive exactly
between $c_2$ and $c_1$, zero exactly at these endpoints and negative exactly outside them.

See also Emil M. Prodanov, The Siebeck–Marden–Northshield Theorem and the Real Roots of the
Symbolic Cubic Equation, Results in Mathematics 77 (2022), Article 126 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem discr_monic_sign_iff (a b c : ℝ) (hb : b < a ^ 2 / 3) :
    let Δ := (⟨1, a, b, c⟩ : Cubic ℝ).discr
    let r := Real.sqrt (a ^ 2 - 3 * b) / 3
    let c₀ := a * b / 3 - 2 * a ^ 3 / 27
    let c₂ := c₀ - 2 * r ^ 3
    let c₁ := c₀ + 2 * r ^ 3
    Δ = -27 * c ^ 2 + (18 * a * b - 4 * a ^ 3) * c + a ^ 2 * b ^ 2 - 4 * b ^ 3 ∧
    (0 < Δ ↔ c₂ < c ∧ c < c₁) ∧ (Δ = 0 ↔ c = c₂ ∨ c = c₁) ∧
    (Δ < 0 ↔ c < c₂ ∨ c₁ < c) := by
  intro Δ r c₀ c₂ c₁
  have h : 0 < a ^ 2 - 3 * b := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hlt : c₂ < c₁ := by unfold c₂ c₁; linarith [pow_pos hr 3]
  have hd : Δ = 27 * ((c - c₂) * (c₁ - c)) := by
    calc
      Δ = 108 * (r ^ 2) ^ 3 - 27 * (c - c₀) ^ 2 := by
        unfold Δ discr r c₀
        rw [div_pow, Real.sq_sqrt h.le]
        ring
      _ = _ := by unfold c₂ c₁; ring
  refine ⟨by unfold Δ discr; ring, ?_⟩
  have hn (x : ℝ) : 27 * x < 0 ↔ x < 0 := by constructor <;> intro <;> linarith
  rw [hd, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 27), hn, mul_pos_iff, mul_neg_iff]
  simp only [mul_eq_zero, sub_pos, sub_neg, sub_eq_zero, OfNat.ofNat_ne_zero, false_or]
  grind

end Cubic
