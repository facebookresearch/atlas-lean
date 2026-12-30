/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.LevelCurveCrossings
public import MathlibExt.Analysis.Complex.HalfPlaneWinding
public import MathlibExt.Analysis.Complex.WindingNumber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Consecutive equilibria on a two-species isocline

At an interior equilibrium, multiplying the two per capita rates by the respective densities
multiplies the Jacobian determinant by their positive product. Regular level curves therefore
have alternating crossing signs. A connected immersed figure-eight can fail this conclusion.
-/

@[expose] public noncomputable section

open Set Real PlanarLevelCurve

namespace KolmogorovIsocline

/-- At any common zero `p` of two rates differentiable at `p`, the coordinate Jacobian of the
Kolmogorov field `(x f, y g)` is `p.1 * p.2` times the coordinate Jacobian of `(f,g)`.

Sources: derived here by the product rule for system (1) in Mian et al.,
*Dynamics of Two Species with Density-Dependent Interactions and Application to Mutualism*, §2. -/
theorem jacobian_field_at_equilibrium {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hz : f p = 0) (hw : g p = 0) :
    jacobian (fun q => q.1 * f q) (fun q => q.2 * g q) p = p.1 * p.2 * jacobian f g p := by
  simp [jacobian, fderiv_fun_mul differentiableAt_fst hf, fderiv_fun_mul differentiableAt_snd hg,
    hz, hw, smul_eq_mul]
  ring

/-- On a `C¹` parametrized zero isocline of a `C¹` rate `f`, suppose the velocity and `Df` never
vanish on `[a,b]`, `a < b`. A second `C¹` rate `g` vanishes transversely at both endpoints and
nowhere between. If both endpoint densities are strictly positive for each species, the Jacobian
determinants of the Kolmogorov field `(x f,y g)` at the two equilibria have opposite signs.

Sources: regular-level variant derived here from Mian et al., *Dynamics of Two Species with
Density-Dependent Interactions and Application to Mutualism*, §3, doi:10.1007/s11538-026-01724-1. -/
theorem field_jacobian_mul_neg {f g : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hγ : ContDiff ℝ 1 γ) (hab : a < b)
    (hlevel : ∀ t, f (γ t) = 0) (hreg : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (hnorm : ∀ t ∈ Icc a b, fderiv ℝ f (γ t) ≠ 0) (ha : g (γ a) = 0) (hb : g (γ b) = 0)
    (hn : ∀ t ∈ Ioo a b, g (γ t) ≠ 0) (hta : jacobian f g (γ a) ≠ 0)
    (htb : jacobian f g (γ b) ≠ 0) (hpa : 0 < (γ a).1 ∧ 0 < (γ a).2)
    (hpb : 0 < (γ b).1 ∧ 0 < (γ b).2) :
    jacobian (fun p => p.1 * f p) (fun p => p.2 * g p) (γ a) *
      jacobian (fun p => p.1 * f p) (fun p => p.2 * g p) (γ b) < 0 := by
  rw [jacobian_field_at_equilibrium (hf.differentiable one_ne_zero _) (hg.differentiable
    one_ne_zero _) (hlevel a) ha, jacobian_field_at_equilibrium (hf.differentiable one_ne_zero _)
    (hg.differentiable one_ne_zero _) (hlevel b) hb, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hpa.1 hpa.2) (mul_pos hpb.1 hpb.2))
    (jacobian_mul_neg_of_consecutive_zeros hf hg.continuous hγ hab (fun t _ => hlevel t) hreg
      hnorm ha hb hn hta htb)

namespace FigureEight

/-- First per capita rate: in coordinates `u=x−6`, `v=y−13`, it is `v²−u²(25−u²)`.

Sources: example constructed here for the connected-curve reading of Mian et al., §3.1. -/
def f (p : ℝ × ℝ) : ℝ := (p.2 - 13) ^ 2 - (p.1 - 6) ^ 2 * (25 - (p.1 - 6) ^ 2)

/-- Second per capita rate: `g(x,y)=y−25`, positive above and negative below the horizontal line.

Sources: example constructed here for the connected-curve reading of Mian et al., §3.1. -/
def g (p : ℝ × ℝ) : ℝ := p.2 - 25

/-- The figure-eight parametrization `t ↦ (6+5 cos t, 13+25 sin t cos t)`.

Sources: example constructed here for the connected-curve reading of Mian et al., §3.1. -/
def curve (t : ℝ) : ℝ × ℝ := (6 + 5 * cos t, 13 + 25 * sin t * cos t)

/-- The figure-eight parametrization has nonzero velocity at every real parameter. At the
self-crossing its velocities at `π/2` and `3π/2` are `(-5,-25)` and `(5,-25)` respectively;
the branches are distinct even though the gradient of the defining rate vanishes there.

Sources: differentiation of the figure-eight example constructed here for Mian et al., §3.1. -/
theorem regular_immersion : (∀ t, deriv curve t ≠ 0) ∧ deriv curve (π / 2) = (-5, -25) ∧
    deriv curve (3 * π / 2) = (5, -25) ∧ fderiv ℝ f (6, 13) = 0 := by
  have hv (t : ℝ) : deriv curve t =
      (5 * -sin t, (25 * cos t) * cos t + (25 * sin t) * -sin t) :=
    (HasDerivAt.prodMk (((Real.hasDerivAt_cos t).const_mul 5).const_add 6)
      ((((Real.hasDerivAt_sin t).const_mul 25).mul (Real.hasDerivAt_cos t)).const_add 13)).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t he
    rw [hv] at he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy
    nlinarith [Real.sin_sq_add_cos_sq t, show sin t = 0 by linarith]
  · simp [hv]
  · rw [show 3 * π / 2 = π + π / 2 by ring]; simp [hv, Real.cos_add, Real.sin_add]
  · unfold f
    simp (disch := fun_prop) [fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_pow]

private theorem on_level (t : ℝ) : f (curve t) = 0 := by
  dsimp [f, curve]
  linear_combination 625 * cos t ^ 2 * Real.sin_sq_add_cos_sq t

private theorem quadrant (t : ℝ) : 0 < (curve t).1 ∧ 0 < (curve t).2 := by
  dsimp [curve]
  constructor
  · linarith [Real.neg_one_le_cos t]
  · nlinarith [sq_nonneg (sin t + cos t), Real.sin_sq_add_cos_sq t]

private theorem unit_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ t, cos t = c ∧ sin t = s := by
  have hc := Real.cos_arccos (show -1 ≤ c by nlinarith [sq_nonneg s, sq_nonneg (c + 1)])
    (show c ≤ 1 by nlinarith [sq_nonneg s, sq_nonneg (c - 1)])
  have hs : sin (arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with hp | hm
  · exact ⟨_, hc, hs.trans (abs_of_nonneg hp)⟩
  · exact ⟨-arccos c, by simpa using hc, by simp [hs, abs_of_nonpos hm]⟩

/-- The entire zero set of `f` equals the image of the continuous parametrization `curve` and
lies in the open quadrant. The parameters `π/2` and `3π/2` both map to `(6,13)`.

Sources: direct parametrization of the example constructed here for Mian et al., §3.1. -/
theorem parametrizes_isocline : {p | f p = 0} = range curve ∧ Continuous curve ∧
    (∀ t, 0 < (curve t).1 ∧ 0 < (curve t).2) ∧
    curve (π / 2) = (6, 13) ∧ curve (3 * π / 2) = (6, 13) := by
  refine ⟨?_, by unfold curve; fun_prop, quadrant, by simp [curve], ?_⟩
  · ext p
    constructor
    · intro hp
      let u := p.1 - 6
      let v := p.2 - 13
      have he : v ^ 2 - u ^ 2 * (25 - u ^ 2) = 0 := hp
      by_cases hu : u = 0
      · have hv : v = 0 := by rw [hu] at he; nlinarith
        exact ⟨π / 2, Prod.ext (by simp [curve]; linarith [show p.1 - 6 = 0 from hu])
          (by simp [curve]; linarith [show p.2 - 13 = 0 from hv])⟩
      have ht : (u / 5) ^ 2 + (v / (5 * u)) ^ 2 = 1 := by
        field_simp [hu]
        nlinarith [he]
      obtain ⟨t, hc, hs⟩ := unit_angle ht
      refine ⟨t, Prod.ext ?_ ?_⟩
      · dsimp [curve]; rw [hc]; dsimp [u]; ring
      · dsimp [curve]; rw [hs, hc]; field_simp [hu]; dsimp [v, u]; ring
    · rintro ⟨t, rfl⟩
      exact on_level t
  · rw [show 3 * π / 2 = π + π / 2 by ring]
    simp [curve, Real.cos_add, Real.sin_add]

/-- In the translated coordinates `(u,v)`, for `−5 ≤ u ≤ 5` the first rate is negative exactly
between the graphs `v = ±|u|√(25−u²)` and positive exactly outside them.

Sources: direct sign calculation for the figure-eight example constructed here. -/
theorem lobe_sign {u v : ℝ} (hu : u ∈ Icc (-5) 5) :
    (f (6 + u, 13 + v) < 0 ↔ |v| < |u| * √(25 - u ^ 2)) ∧
    (0 < f (6 + u, 13 + v) ↔ |u| * √(25 - u ^ 2) < |v|) := by
  have h : 0 ≤ 25 - u ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1)]
  have hh : (|u| * √(25 - u ^ 2)) ^ 2 = u ^ 2 * (25 - u ^ 2) := by
    rw [mul_pow, sq_abs, Real.sq_sqrt h]
  have hn := mul_nonneg (abs_nonneg u) (Real.sqrt_nonneg (25 - u ^ 2))
  simp only [f, add_sub_cancel_left]
  constructor <;> constructor <;> intro H
  all_goals nlinarith [sq_abs v, abs_nonneg v, hh, hn,
    sq_nonneg (|v| - |u| * √(25 - u ^ 2))]

private theorem eq_iff (p : ℝ × ℝ) : f p = 0 ∧ g p = 0 ↔
    p.2 = 25 ∧ (p.1 = 10 ∨ p.1 = 9 ∨ p.1 = 2 ∨ p.1 = 3) := by
  constructor
  · rintro ⟨hf, hg⟩
    have hy : p.2 = 25 := sub_eq_zero.mp hg
    refine ⟨hy, ?_⟩
    have h : (p.1 - 10) * (p.1 - 9) * (p.1 - 2) * (p.1 - 3) = 0 := by
      unfold f at hf; rw [hy] at hf; linear_combination hf
    simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using h
  · rintro ⟨hy, h⟩
    rcases h with h | h | h | h <;> norm_num [f, g, hy, h]

private theorem fdiff : ContDiff ℝ 1 f := by unfold f; fun_prop
private theorem gdiff : ContDiff ℝ 1 g := by unfold g; fun_prop

private theorem rate_det (p : ℝ × ℝ) :
    jacobian f g p = 2 * (p.1 - 6) * (2 * (p.1 - 6) ^ 2 - 25) := by
  unfold jacobian f g
  simp (disch := fun_prop) [fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_pow, fderiv_fst,
    fderiv_snd, smul_eq_mul]
  ring

private theorem field_det (p : ℝ × ℝ) (hf : f p = 0) (hg : g p = 0) :
    jacobian (fun q => q.1 * f q) (fun q => q.2 * g q) p =
      p.1 * p.2 * (2 * (p.1 - 6) * (2 * (p.1 - 6)^2 - 25)) := by
  rw [jacobian_field_at_equilibrium (fdiff.differentiable one_ne_zero p)
    (gdiff.differentiable one_ne_zero p) hf hg, rate_det]

private theorem adjacent : ∃ a b : ℝ, a < b ∧ curve a = (9, 25) ∧ curve b = (2, 25) ∧
    ∀ t ∈ Ioo a b, g (curve t) ≠ 0 := by
  let α := arccos (4 / 5)
  let β := π / 2 - α
  have hc : cos α = 4 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : sin α = 3 / 5 := by
    rw [show sin α = _ from Real.sin_arccos (4 / 5), Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have hα : 0 < α := Real.arccos_pos.mpr (by norm_num)
  have hα' : α < π / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hπ := Real.pi_pos
  have hβ : α < β := by
    by_contra! H
    have h := Real.strictAntiOn_cos.antitoneOn
      (show β ∈ Icc 0 π from ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩)
      (show α ∈ Icc 0 π from ⟨hα.le, Real.arccos_le_pi _⟩) H
    rw [hc, show cos β = sin α from Real.cos_pi_div_two_sub α, hs] at h
    norm_num at h
  refine ⟨β, π + α, by dsimp [β]; linarith, ?_, ?_, ?_⟩
  · norm_num [curve, β, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hc, hs]
  · norm_num [curve, Real.cos_add, Real.sin_add, hc, hs]
  · intro t ht hz
    have hsin : sin (2 * α) = sin (2 * t) := by
      dsimp [g, curve] at hz
      rw [Real.sin_two_mul, Real.sin_two_mul, hs, hc]
      linarith
    obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp hsin
    all_goals rcases le_or_gt k 0 with hk₀ | hk₁
    all_goals first
      | have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk₀
        have hkp := mul_nonpos_of_nonpos_of_nonneg hk' hπ.le
        dsimp [β] at ht hβ; rcases ht with ⟨hl, hr⟩; nlinarith
      | have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hkp := mul_le_mul_of_nonneg_right hk' hπ.le
        dsimp [β] at ht hβ; rcases ht with ⟨hl, hr⟩; nlinarith

/-- For the specified figure-eight rates, the open-quadrant equilibria of the Kolmogorov field
are exactly `(10,25), (9,25), (2,25), (3,25)`. All have nonzero Jacobian determinant. The
double point `(6,13)` is not an equilibrium (`g = −12`). On the given parametrization `(9,25)`
and `(2,25)` are consecutive, with field determinants `−9450` and `−2800` respectively.

Sources: counterexample derived here for the immersed-curve interpretation of the geometric
hypotheses in Mian et al., §3.1, doi:10.1007/s11538-026-01724-1. -/
theorem consecutive_negative_jacobians :
    (∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 →
      (p.1 * f p = 0 ∧ p.2 * g p = 0 ↔
        p.2 = 25 ∧ (p.1 = 10 ∨ p.1 = 9 ∨ p.1 = 2 ∨ p.1 = 3))) ∧
    (∀ p, f p = 0 → g p = 0 → jacobian f g p ≠ 0) ∧ g (6, 13) = -12 ∧
    ∃ a b : ℝ, a < b ∧ curve a = (9, 25) ∧ curve b = (2, 25) ∧
      (∀ t ∈ Ioo a b, g (curve t) ≠ 0) ∧
      jacobian (fun q => q.1 * f q) (fun q => q.2 * g q) (curve a) = -9450 ∧
      jacobian (fun q => q.1 * f q) (fun q => q.2 * g q) (curve b) = -2800 := by
  refine ⟨fun p hx hy => ?_, fun p hf hg => ?_, by norm_num [g], ?_⟩
  · simpa [hx.ne', hy.ne'] using eq_iff p
  · obtain ⟨_, h⟩ := (eq_iff p).mp ⟨hf, hg⟩
    rcases h with h | h | h | h <;> norm_num [rate_det, h]
  · obtain ⟨a, b, hab, ha, hb, hn⟩ := adjacent
    refine ⟨a, b, hab, ha, hb, hn, ?_, ?_⟩
    · rw [ha, field_det _ (by norm_num [f]) (by norm_num [g])]; norm_num
    · rw [hb, field_det _ (by norm_num [f]) (by norm_num [g])]; norm_num

open unitInterval

/-- The complex velocity whose real and imaginary parts are `x f(x,y)` and `y g(x,y)` for
the figure-eight example, evaluated at `(x + r cos(2πt), 25 + r sin(2πt))` for `0 ≤ t ≤ 1`.
For nonzero `r` this traces a positively oriented circle of radius `|r|` in the domain; for
`r = 0` it evaluates the field on a constant path.

Sources: Mian et al., arXiv:2509.06062v2, Appendix A.1, “Definition of the Index”;
the contour for the present example is derived here. -/
def velocityLoop (x r : ℝ) :
    Path (Complex.mk ((x + r) * f (x + r, 25)) 0) (Complex.mk ((x + r) * f (x + r, 25)) 0) :=
  let V (z : ℂ) := Complex.mk (z.re * f (z.re, z.im)) (z.im * g (z.re, z.im))
  have hV : Continuous V := by
    rw [show V = fun z => ((V z).re : ℂ) + (V z).im * Complex.I from
      funext fun z => (Complex.re_add_im (V z)).symm]
    dsimp [V, f, g]; fun_prop
  have hz : V (Complex.mk x 25 + (r : ℂ)) = Complex.mk ((x + r) * f (x + r, 25)) 0 := by
    dsimp [V, g]; simp
  ((Complex.circlePath (Complex.mk x 25) r).map hV).cast hz.symm hz.symm

private theorem velocityLoop_apply (x r : ℝ) (t : I) :
    let θ := 2 * π * (t : ℝ)
    let X := x + r * cos θ
    let Y := 25 + r * sin θ
    velocityLoop x r t = Complex.mk (X * f (X, Y)) (Y * (r * sin θ)) := by
  dsimp only
  change Complex.mk _ _ = _
  simp [Complex.circlePath, circleMap, Complex.exp_re, Complex.exp_im, g]

private theorem axis_sign {x r : ℝ} (hx : x = 9 ∨ x = 2) (hr : 0 < r) (hr' : r < 1) :
    (x + r) * f (x + r, 25) < 0 ∧ 0 < (x - r) * f (x - r, 25) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 2 - r := by linarith
  have h6 : 0 < 6 - r := by linarith
  have h7 : 0 < 7 - r := by linarith
  have h8 : 0 < 8 - r := by linarith
  have h9 : 0 < 9 - r := by linarith
  rcases hx with rfl | rfl <;> constructor
  · rw [show (9 + r) * f (9 + r, 25) = -((9 + r) * (1-r) * r * (7+r) * (6+r)) by
      unfold f; dsimp; ring]; exact neg_neg_of_pos (by positivity)
  · rw [show (9 - r) * f (9 - r, 25) = (9-r) * (1+r) * r * (7-r) * (6-r) by
      unfold f; dsimp; ring]; positivity
  · rw [show (2 + r) * f (2 + r, 25) = -((2+r) * (8-r) * (7-r) * r * (1-r)) by
      unfold f; dsimp; ring]; exact neg_neg_of_pos (by positivity)
  · rw [show (2 - r) * f (2 - r, 25) = (2-r) * (8+r) * (7+r) * r * (1+r) by
      unfold f; dsimp; ring]; positivity

/-- At each of the two consecutive figure-eight equilibria with first coordinate `9` or `2` and
second coordinate `25`, every circle of radius `0 < r < 1` has a nonvanishing field on it and
its velocity direction winds `−1` times. Thus both local Poincaré indices are `−1` in the
winding-number sense, not just as signs of the linearization.

Sources: direct winding calculation for the example constructed here, using the index
definition in Mian et al., arXiv:2509.06062v2, Appendix A.1, “Definition of the Index”. -/
theorem poincare_index_eq_neg_one {x r : ℝ} (hx : x = 9 ∨ x = 2) (hr : 0 < r) (hr' : r < 1) :
    ∃ hn : ∀ t, velocityLoop x r t ≠ 0, Complex.directionWinding (velocityLoop x r) hn = -1 := by
  let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm : 0 < m ∧ m < 1 := by change (0 : ℝ) < 1 / 2 ∧ 1 / 2 < 1; norm_num
  obtain ⟨hR, hL⟩ := axis_sign hx hr hr'
  have hy (θ : ℝ) : 0 < 25 + r * sin θ := by
    nlinarith [mul_nonneg hr.le (show 0 ≤ sin θ + 1 by linarith [Real.neg_one_le_sin θ])]
  have hn (t : I) : velocityLoop x r t ≠ 0 := by
    rw [velocityLoop_apply]
    let θ := 2 * π * (t : ℝ)
    intro he
    have him := congrArg Complex.im he
    change (25 + r * sin θ) * (r * sin θ) = 0 at him
    have hs := (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left (hy θ).ne')).resolve_left hr.ne'
    have hre := congrArg Complex.re he
    change (x + r * cos θ) * f (x + r * cos θ, 25 + r * sin θ) = 0 at hre
    have hcos : (cos θ - 1) * (cos θ + 1) = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rcases mul_eq_zero.mp hcos with hc | hc
    · have hc' : cos θ = 1 := by linarith
      exact hR.ne (by simpa [hc', hs] using hre)
    · have hc' : cos θ = -1 := by linarith
      exact hL.ne' (by simpa [hc', hs, sub_eq_add_neg] using hre)
  refine ⟨hn, Complex.windingNumber_directionLoop_eq_neg_one _ hn m hm ⟨hR, rfl⟩ ?_ ?_ ?_⟩
  · rw [velocityLoop_apply]; dsimp [m]; rw [show 2 * π * (1 / 2) = π by ring]
    simpa [sub_eq_add_neg] using hL
  · intro t ht
    rw [velocityLoop_apply]; dsimp only
    apply mul_nonneg (hy _).le (mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc ⟨?_, ?_⟩))
    · positivity [t.2.1, Real.pi_pos]
    · change (t : ℝ) ≤ 1 / 2 at ht
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)]
  · intro t ht
    rw [velocityLoop_apply]; dsimp only
    apply mul_nonpos_of_nonneg_of_nonpos (hy _).le (mul_nonpos_of_nonneg_of_nonpos hr.le ?_)
    rw [← Real.sin_sub_two_pi (2 * π * (t : ℝ))]
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
    · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t.2.2)]
    · change 1 / 2 ≤ (t : ℝ) at ht
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)]

end FigureEight
end KolmogorovIsocline
