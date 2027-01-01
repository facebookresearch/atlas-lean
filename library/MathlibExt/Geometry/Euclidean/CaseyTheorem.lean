/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- For complex numbers $z, w$ of modulus one with $\operatorname{Re} z \operatorname{Im} w -
\operatorname{Im} z \operatorname{Re} w > 0$, both the real part and the imaginary part of
$1 - z \overline{w}$ are positive. -/
private lemma one_sub_mul_conj_pos {z w : ℂ} (hz : Complex.normSq z = 1)
    (hw : Complex.normSq w = 1) (h : 0 < z.re * w.im - z.im * w.re) :
    0 < (1 - z * (starRingEnd ℂ) w).re ∧ 0 < (1 - z * (starRingEnd ℂ) w).im := by
  rw [Complex.normSq_apply] at hz hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  constructor <;> nlinarith [mul_pos h h, sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

/-- Ptolemy's equality: if $z_1, z_2, z_3, z_4$ are complex numbers of modulus one with
$\operatorname{Re} z_i \operatorname{Im} z_j - \operatorname{Im} z_i \operatorname{Re} z_j > 0$ for
$(i, j) = (1, 2), (2, 3), (3, 4), (4, 1)$, then
$|z_1 - z_2| |z_3 - z_4| + |z_2 - z_3| |z_4 - z_1| = |z_1 - z_3| |z_2 - z_4|$.

Put $P = (z_1 - z_2)(z_3 - z_4)$ and $Q = (z_2 - z_3)(z_1 - z_4)$, so that
$P + Q = (z_1 - z_3)(z_2 - z_4)$. Then $\overline{P} Q = -UV$ is real, where
$U = (1 - z_1 \overline{z_2})(1 - z_2 \overline{z_3})$ and
$V = (1 - z_3 \overline{z_4})(1 - z_4 \overline{z_1})$ have positive imaginary parts. Hence
$\overline{P} Q > 0$, so $P$ and $Q$ lie on a common ray and $|P + Q| = |P| + |Q|$. -/
private lemma complex_ptolemy {z1 z2 z3 z4 : ℂ}
    (h1 : Complex.normSq z1 = 1) (h2 : Complex.normSq z2 = 1)
    (h3 : Complex.normSq z3 = 1) (h4 : Complex.normSq z4 = 1)
    (h12 : 0 < z1.re * z2.im - z1.im * z2.re) (h23 : 0 < z2.re * z3.im - z2.im * z3.re)
    (h34 : 0 < z3.re * z4.im - z3.im * z4.re) (h41 : 0 < z4.re * z1.im - z4.im * z1.re) :
    ‖z1 - z2‖ * ‖z3 - z4‖ + ‖z2 - z3‖ * ‖z4 - z1‖ = ‖z1 - z3‖ * ‖z2 - z4‖ := by
  have inv {z : ℂ} (h : Complex.normSq z = 1) : z ≠ 0 ∧ (starRingEnd ℂ) z = z⁻¹ :=
    ⟨fun h0 ↦ by simp [h0] at h, by simp [Complex.inv_def, h]⟩
  obtain ⟨n1, c1⟩ := inv h1
  obtain ⟨n2, c2⟩ := inv h2
  obtain ⟨n3, c3⟩ := inv h3
  obtain ⟨n4, c4⟩ := inv h4
  obtain ⟨a12, b12⟩ := one_sub_mul_conj_pos h1 h2 h12
  obtain ⟨a23, b23⟩ := one_sub_mul_conj_pos h2 h3 h23
  obtain ⟨a34, b34⟩ := one_sub_mul_conj_pos h3 h4 h34
  obtain ⟨a41, b41⟩ := one_sub_mul_conj_pos h4 h1 h41
  set P : ℂ := (z1 - z2) * (z3 - z4) with hP
  set Q : ℂ := (z2 - z3) * (z1 - z4) with hQ
  set U : ℂ := (1 - z1 * (starRingEnd ℂ) z2) * (1 - z2 * (starRingEnd ℂ) z3) with hU
  set V : ℂ := (1 - z3 * (starRingEnd ℂ) z4) * (1 - z4 * (starRingEnd ℂ) z1) with hV
  have hUim : 0 < U.im := by rw [hU, Complex.mul_im]; positivity
  have hVim : 0 < V.im := by rw [hV, Complex.mul_im]; positivity
  have hw : (starRingEnd ℂ) P * Q = -(U * V) := by
    simp only [hP, hQ, hU, hV, map_mul, map_sub, c1, c2, c3, c4]
    field_simp
    ring
  have him : (U * V).im = 0 := by
    rw [← Complex.conj_eq_iff_im]
    simp only [hU, hV, map_mul, map_sub, map_one, c1, c2, c3, c4, map_inv₀, inv_inv]
    field_simp
    ring
  have hre : (U * V).re < 0 := by
    rw [Complex.mul_im] at him
    have h : (U * V).re * U.im = -(V.im * (U.re ^ 2 + U.im ^ 2)) := by
      rw [Complex.mul_re]
      linear_combination U.re * him
    exact neg_of_mul_neg_left (h ▸ neg_neg_of_pos (by positivity)) hUim.le
  have hray : SameRay ℝ P Q := by
    have hP0 : P ≠ 0 := fun h ↦ by simp [← neg_eq_iff_eq_neg.2 hw, h] at hre
    refine .inr (.inr ⟨-(U * V).re, Complex.normSq P, neg_pos.2 hre, Complex.normSq_pos.2 hP0, ?_⟩)
    have hreal : U * V = ((U * V).re : ℂ) := Complex.ext rfl him
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_neg, ← hreal, ← hw,
      Complex.normSq_eq_conj_mul_self]
    ring
  rw [norm_sub_rev z4 z1, ← norm_mul, ← norm_mul, ← norm_mul, ← hray.norm_add, hP, hQ]
  ring_nf

/-- If a point $c$ of the Euclidean plane satisfies $|cO| + r = R$ with $r < R$, then
$c - O = (R - r)(\operatorname{Re} z, \operatorname{Im} z)$ for some complex number $z$ of modulus
one. -/
private lemma exists_unit_direction {O c : EuclideanSpace ℝ (Fin 2)} {R r : ℝ} (hlt : r < R)
    (h : dist c O + r = R) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ (c - O).ofLp 0 = (R - r) * z.re ∧
      (c - O).ofLp 1 = (R - r) * z.im := by
  have hd : R - r ≠ 0 := (sub_pos.2 hlt).ne'
  have hn := EuclideanSpace.real_norm_sq_eq (c - O)
  rw [← dist_eq_norm, eq_sub_of_add_eq h, Fin.sum_univ_two] at hn
  refine ⟨⟨(c - O).ofLp 0 / (R - r), (c - O).ofLp 1 / (R - r)⟩, ?_, ?_, ?_⟩
  · rw [Complex.normSq_mk]
    field_simp
    exact hn.symm
  · field_simp
  · field_simp

/-- Let $c - O = (R - r)(\operatorname{Re} z, \operatorname{Im} z)$ and
$c' - O = (R - r')(\operatorname{Re} z', \operatorname{Im} z')$ in the Euclidean plane, where
$z, z'$ are complex numbers of modulus one, $r < R$ and $r' < R$. If $t > 0$ satisfies
$t^2 = |c c'|^2 - (r - r')^2$, then $t = \sqrt{R - r} \sqrt{R - r'} |z - z'|$. -/
private lemma tangent_eq {O c c' : EuclideanSpace ℝ (Fin 2)} {R r r' t : ℝ} {z z' : ℂ}
    (hlt : r < R) (hlt' : r' < R) (hz : Complex.normSq z = 1) (hz' : Complex.normSq z' = 1)
    (hx : (c - O).ofLp 0 = (R - r) * z.re) (hy : (c - O).ofLp 1 = (R - r) * z.im)
    (hx' : (c' - O).ofLp 0 = (R - r') * z'.re) (hy' : (c' - O).ofLp 1 = (R - r') * z'.im)
    (ht : t ^ 2 = dist c c' ^ 2 - (r - r') ^ 2) (htpos : 0 < t) :
    t = √(R - r) * √(R - r') * ‖z - z'‖ := by
  refine (sq_eq_sq₀ htpos.le (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.2 hlt.le), Real.sq_sqrt (sub_nonneg.2 hlt'.le),
    ← Complex.normSq_eq_norm_sq, ht, dist_eq_norm, ← sub_sub_sub_cancel_right c c' O,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Pi.sub_apply,
    hx, hy, hx', hy', Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply] at hz hz'
  linear_combination (R - r) * (r' - r) * hz + (R - r') * (r - r') * hz'

set_option linter.unusedVariables false in
/-- **Casey's theorem.** In the Euclidean plane, let a circle have center $O$ and radius $R > 0$,
and let four circles have centers $c_1, c_2, c_3, c_4$ and radii $r_1, r_2, r_3, r_4$ with
$0 < r_i < R$ and $|c_i O| + r_i = R$ for each $i$, so that each is internally tangent to the
outer circle. Assume that the four circles lie outside each other, $r_i + r_j < |c_i c_j|$ for
all $i \ne j$, and that they appear counterclockwise around $O$ with every consecutive angular
gap less than $\pi$: writing $u \times v = u_1 v_2 - u_2 v_1$ for vectors $u = (u_1, u_2)$ and
$v = (v_1, v_2)$ of the plane, $(c_i - O) \times (c_j - O) > 0$ for
$(i, j) = (1, 2), (2, 3), (3, 4), (4, 1)$. For the pairs $ij = 12, 23, 34, 41, 13, 24$ let
$t_{ij} > 0$ satisfy $t_{ij}^2 = |c_i c_j|^2 - (r_i - r_j)^2$, the length of an exterior common
tangent of the circles $i$ and $j$. Then $t_{12} t_{34} + t_{23} t_{41} = t_{13} t_{24}$.

Configurations with a consecutive angular gap of at least $\pi$ are not covered here; they are
covered by the cyclic-order form of Casey's theorem.

Proves `Wanted` entry `casey_theorem`.

Source: https://en.wikipedia.org/wiki/Casey%27s_theorem.
-/
theorem casey_theorem {O c1 c2 c3 c4 : EuclideanSpace ℝ (Fin 2)}
    {R r1 r2 r3 r4 t12 t23 t34 t41 t13 t24 : ℝ}
    (hR : 0 < R)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hr4 : 0 < r4)
    (hlt1 : r1 < R) (hlt2 : r2 < R) (hlt3 : r3 < R) (hlt4 : r4 < R)
    (hinner1 : dist c1 O + r1 = R)
    (hinner2 : dist c2 O + r2 = R)
    (hinner3 : dist c3 O + r3 = R)
    (hinner4 : dist c4 O + r4 = R)
    (hdisj12 : r1 + r2 < dist c1 c2)
    (hdisj23 : r2 + r3 < dist c2 c3)
    (hdisj34 : r3 + r4 < dist c3 c4)
    (hdisj41 : r4 + r1 < dist c4 c1)
    (hdisj13 : r1 + r3 < dist c1 c3)
    (hdisj24 : r2 + r4 < dist c2 c4)
    (ht12 : t12 ^ 2 = dist c1 c2 ^ 2 - (r1 - r2) ^ 2)
    (ht23 : t23 ^ 2 = dist c2 c3 ^ 2 - (r2 - r3) ^ 2)
    (ht34 : t34 ^ 2 = dist c3 c4 ^ 2 - (r3 - r4) ^ 2)
    (ht41 : t41 ^ 2 = dist c4 c1 ^ 2 - (r4 - r1) ^ 2)
    (ht13 : t13 ^ 2 = dist c1 c3 ^ 2 - (r1 - r3) ^ 2)
    (ht24 : t24 ^ 2 = dist c2 c4 ^ 2 - (r2 - r4) ^ 2)
    (ht12pos : 0 < t12) (ht23pos : 0 < t23) (ht34pos : 0 < t34)
    (ht41pos : 0 < t41) (ht13pos : 0 < t13) (ht24pos : 0 < t24)
    (hcyc12 : 0 < ((c1 - O).ofLp 0 * (c2 - O).ofLp 1 - (c1 - O).ofLp 1 * (c2 - O).ofLp 0))
    (hcyc23 : 0 < ((c2 - O).ofLp 0 * (c3 - O).ofLp 1 - (c2 - O).ofLp 1 * (c3 - O).ofLp 0))
    (hcyc34 : 0 < ((c3 - O).ofLp 0 * (c4 - O).ofLp 1 - (c3 - O).ofLp 1 * (c4 - O).ofLp 0))
    (hcyc41 : 0 < ((c4 - O).ofLp 0 * (c1 - O).ofLp 1 - (c4 - O).ofLp 1 * (c1 - O).ofLp 0))
    : t12 * t34 + t23 * t41 = t13 * t24 := by
  obtain ⟨z1, n1, x1, y1⟩ := exists_unit_direction hlt1 hinner1
  obtain ⟨z2, n2, x2, y2⟩ := exists_unit_direction hlt2 hinner2
  obtain ⟨z3, n3, x3, y3⟩ := exists_unit_direction hlt3 hinner3
  obtain ⟨z4, n4, x4, y4⟩ := exists_unit_direction hlt4 hinner4
  have cross {a b x y x' y' : ℝ} (ha : a < R) (hb : b < R)
      (h : 0 < (R - a) * x * ((R - b) * y') - (R - a) * y * ((R - b) * x')) :
      0 < x * y' - y * x' := by
    refine pos_of_mul_pos_right (a := (R - a) * (R - b)) ?_
      (mul_pos (sub_pos.2 ha) (sub_pos.2 hb)).le
    linear_combination h
  rw [x1, y1, x2, y2] at hcyc12
  rw [x2, y2, x3, y3] at hcyc23
  rw [x3, y3, x4, y4] at hcyc34
  rw [x4, y4, x1, y1] at hcyc41
  rw [tangent_eq hlt1 hlt2 n1 n2 x1 y1 x2 y2 ht12 ht12pos,
    tangent_eq hlt2 hlt3 n2 n3 x2 y2 x3 y3 ht23 ht23pos,
    tangent_eq hlt3 hlt4 n3 n4 x3 y3 x4 y4 ht34 ht34pos,
    tangent_eq hlt4 hlt1 n4 n1 x4 y4 x1 y1 ht41 ht41pos,
    tangent_eq hlt1 hlt3 n1 n3 x1 y1 x3 y3 ht13 ht13pos,
    tangent_eq hlt2 hlt4 n2 n4 x2 y2 x4 y4 ht24 ht24pos]
  linear_combination √(R - r1) * √(R - r2) * √(R - r3) * √(R - r4) *
    complex_ptolemy n1 n2 n3 n4 (cross hlt1 hlt2 hcyc12) (cross hlt2 hlt3 hcyc23)
      (cross hlt3 hlt4 hcyc34) (cross hlt4 hlt1 hcyc41)

end MetaMathlibExt
