/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The best linear fit to a nonlinear directional derivative

The degree-one function $x^2 y/(x^2+y^2)$ has a directional derivative in every direction at
the origin, but those values do not form a linear map. We compute the least uniform error of
a linear map on a circle, identify the unique minimizer, and bound the coefficients of nearly
optimal maps.
-/

public section

open Set Real Polynomial.Chebyshev
open scoped ContDiff Topology

namespace DirectionalMinimax

local notation "F" => (fun p : ℝ × ℝ =>
  (Prod.fst p) ^ 2 * Prod.snd p / ((Prod.fst p) ^ 2 + (Prod.snd p) ^ 2))

private theorem scale (t : ℝ) (p : ℝ × ℝ) : F (t • p) = t * F p := by
  change (t * p.1)^2 * (t * p.2) / ((t * p.1)^2 + (t * p.2)^2) = _
  rw [show (t * p.1)^2 + (t * p.2)^2 = t^2 * (p.1^2 + p.2^2) by ring]
  by_cases ht : t = 0
  · simp [ht]
  by_cases hp : p.1^2 + p.2^2 = 0
  · simp [hp]
  dsimp; field_simp

private theorem at_origin (v : ℝ × ℝ) : HasLineDerivAt ℝ F (F v) 0 v := by
  change HasDerivAt (fun t : ℝ => F (0 + t • v)) _ 0
  simp only [zero_add, scale]; simpa using (hasDerivAt_id (0 : ℝ)).mul_const (F v)

/-- **Directional derivatives everywhere without a differential at the origin.**
Let $F(x,y)=x^2 y/(x^2+y^2)$ off the origin and $F(0,0)=0$. It is continuous everywhere and
smooth away from the origin. All directional derivatives exist at all points; at the origin
the derivative in direction $v$ is $F(v)$, but $F$ has no Fréchet derivative there.

Source: continuity at zero, existence of the partial and unit-direction derivatives, and
failure of differentiability at zero are posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.6(a–d), p. 44.
The formula for arbitrary direction vectors and smoothness off the origin are derived here. -/
theorem directional_data : Continuous F ∧ (∀ p : ℝ × ℝ, p ≠ 0 → ContDiffAt ℝ ∞ F p) ∧
    (∀ p v : ℝ × ℝ, LineDifferentiableAt ℝ F p v) ∧
    (∀ v : ℝ × ℝ, HasLineDerivAt ℝ F (F v) 0 v) ∧ ¬ DifferentiableAt ℝ F 0 := by
  have smooth (p : ℝ × ℝ) (hp : p ≠ 0) : ContDiffAt ℝ ∞ F p := by
    have h : p.1^2 + p.2^2 ≠ 0 := by
      intro hz; apply hp; apply Prod.ext <;> change _ = 0 <;>
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    fun_prop (disch := exact h)
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_, smooth, fun p v => ?_, at_origin, ?_⟩
  · by_cases hp : p = 0
    · subst p; unfold ContinuousAt; rw [show F 0 = 0 by simp]
      apply squeeze_zero_norm (a := fun p : ℝ × ℝ => |p.2|)
      · rintro ⟨x, y⟩; change |x^2*y/(x^2+y^2)| ≤ |y|
        rw [abs_div, abs_mul, abs_sq, abs_of_nonneg (by positivity : 0 ≤ x^2 + y^2)]
        by_cases h : x^2+y^2 = 0
        · simp [h]
        · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
          nlinarith [mul_nonneg (abs_nonneg y) (sq_nonneg y)]
      · simpa using (continuous_snd.abs.continuousAt (x := (0 : ℝ × ℝ))).tendsto
    · exact (smooth p hp).continuousAt
  · by_cases hp : p = 0
    · subst p; exact (at_origin v).lineDifferentiableAt
    · exact (((smooth p hp).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v)
        |>.lineDifferentiableAt
  · intro hd
    let L := fderiv ℝ F 0
    have he (v : ℝ × ℝ) : L v = F v := (hd.hasFDerivAt.hasLineDerivAt v).unique (at_origin v)
    have ha := L.map_add ((1, 0) : ℝ × ℝ) (0, 1)
    simp only [he] at ha; norm_num at ha

private theorem unit_bound {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : |F (x, y) - y / 4| ≤ 1 / 4 := by
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
  have H := abs_eval_T_real_le_one 3 hy
  have e : (T ℝ 3).eval y = 4*y^3 - 3*y := by
    rw [show (3 : ℤ) = 1+2 by decide, T_add_two, show (1 : ℤ)+1 = 2 by decide, T_two, T_one]
    simp; ring
  rw [e] at H; change |x^2*y/(x^2+y^2) - y/4| ≤ 1/4
  rw [h, div_one, show x^2*y - y/4 = -(4*y^3 - 3*y)/4 by nlinarith [congrArg (· * y) h],
    abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith

private theorem witnesses {a b c : ℝ}
    (H : ∀ x y : ℝ, x^2 + y^2 = 1 → |F (x,y) - (a*x+b*y)| ≤ c) :
    b ≤ c ∧ 3/8 - b/2 - a*(√3/2) ≤ c ∧ 3/8 - b/2 + a*(√3/2) ≤ c := by
  have htop := (abs_le.mp (H 0 1 (by norm_num))).1
  have hs : (√3)^2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hp : (√3/2)^2 + (1/2 : ℝ)^2 = 1 := by nlinarith
  have hn : (-(√3/2))^2 + (1/2 : ℝ)^2 = 1 := by nlinarith
  have h₁ := (abs_le.mp (H (√3/2) (1/2) hp)).2
  have h₂ := (abs_le.mp (H (-(√3/2)) (1/2) hn)).2
  dsimp only at htop h₁ h₂; rw [hp] at h₁; rw [hn] at h₂
  norm_num at htop; exact ⟨by linarith, by nlinarith, by nlinarith⟩

/-- **Least error and unique linear fit on every circle about the origin.**
Let $F(x,y)=x^2y/(x^2+y^2)$ for $(x,y)\ne(0,0)$ and $F(0,0)=0$. For each $r>0$, the
least uniform error of $ax+by$ on $x^2+y^2=r^2$ is $r/4$. A linear map achieves error at
most $r/4$ there if and only if $a=0$ and $b=1/4$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.6, p. 44, asks about directional and Fréchet differentiability. The circle minimax
problem and uniqueness of its solution are derived here. -/
theorem circle_minimax {r : ℝ} (hr : 0 < r) :
    let fits := fun a b c : ℝ => ∀ x y : ℝ, x^2 + y^2 = r^2 → |F (x,y) - (a*x + b*y)| ≤ c
    IsLeast {c : ℝ | ∃ a b, fits a b c} (r/4) ∧ ∀ a b, fits a b (r/4) ↔ a = 0 ∧ b = 1/4 := by
  let fits (a b c : ℝ) := ∀ x y : ℝ, x^2 + y^2 = r^2 → |F (x,y) - (a*x + b*y)| ≤ c
  have rescale (a b c : ℝ) : fits a b c ↔
      ∀ x y : ℝ, x^2+y^2 = 1 → |F (x,y) - (a*x+b*y)| ≤ c/r := by
    have E (s x y : ℝ) : F (s*x,s*y) - (a*(s*x)+b*(s*y)) = s*(F (x,y)-(a*x+b*y)) := by
      rw [show F (s*x,s*y) = s*F (x,y) from scale s (x,y)]; ring
    constructor
    · intro H x y h; have hh := H (r*x) (r*y) (by nlinarith [congrArg (r^2 * ·) h])
      rw [E, abs_mul, abs_of_pos hr] at hh; exact (le_div_iff₀ hr).mpr (by linarith)
    · intro H x y h
      have hh := H (r⁻¹*x) (r⁻¹*y) (by field_simp; nlinarith)
      rw [E, abs_mul, abs_of_pos (inv_pos.mpr hr)] at hh
      rw [div_eq_inv_mul] at hh; exact (mul_le_mul_iff_right₀ (inv_pos.mpr hr)).mp hh
  have opt : fits 0 (1/4) (r/4) := by
    rw [rescale]; intro x y h
    rw [show r / 4 / r = 1 / 4 by field_simp, show (0 : ℝ)*x + 1/4*y = y/4 by ring]
    exact unit_bound h
  have lower {a b c : ℝ} (h : fits a b c) : r/4 ≤ c := by
    obtain ⟨h₀, h₁, h₂⟩ := witnesses ((rescale ..).mp h)
    have H : (1/4 : ℝ) ≤ c/r := by linarith
    linarith [(le_div_iff₀ hr).mp H]
  refine ⟨⟨⟨0, 1/4, opt⟩, ?_⟩, fun a b => ⟨fun H => ?_, ?_⟩⟩
  · rintro c ⟨a, b, h⟩; exact lower h
  · obtain ⟨h₀, h₁, h₂⟩ := witnesses ((rescale ..).mp H)
    have hc : r/4/r = 1/4 := by field_simp
    rw [hc] at h₀ h₁ h₂
    have hb : b = 1/4 := by linarith
    have ha : a*(√3/2) = 0 := by linarith
    exact ⟨(mul_eq_zero.mp ha).resolve_right (by positivity), hb⟩
  · rintro ⟨rfl, rfl⟩; exact opt

/-- **Stability of an almost optimal linear fit.**
Let $F(x,y)=x^2y/(x^2+y^2)$ on the Euclidean unit circle. If $ax+by$ approximates $F$
there with uniform error at most $1/4+\varepsilon$, then $|a|\le\sqrt{3}\,\varepsilon$ and
$1/4-2\varepsilon\le b\le 1/4+\varepsilon$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.6, p. 44, specifies the function. The coefficient bounds for almost optimal linear fits
are derived here. -/
theorem coefficient_stability {a b ε : ℝ} (H : ∀ x y : ℝ,
    x ^ 2 + y ^ 2 = 1 → |F (x, y) - (a * x + b * y)| ≤ 1 / 4 + ε) :
    |a| ≤ √3 * ε ∧ 1 / 4 - 2 * ε ≤ b ∧ b ≤ 1 / 4 + ε := by
  obtain ⟨h₀, h₁, h₂⟩ := witnesses H
  have hs := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpos : (0 : ℝ) < √3 := by positivity
  refine ⟨?_, by linarith, h₀⟩
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [show √3 * ε * √3 = 3 * ε by nlinarith only [congrArg (· * ε) hs]]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

end DirectionalMinimax
