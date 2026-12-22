/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShell
public import Mathlib.MeasureTheory.Measure.Tilted
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import Mathlib.Tactic.LinearCombination

/-!
# Moment comparisons from midpoint log-concavity

We use the midpoint case of Prékopa–Leindler twice: to control quadratic forms in
terms of their means and to bound the variance of the radius after a Gaussian tilt.
-/

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

@[expose] public section
namespace MathlibExt.Probability.ThinShell

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Midpoint integral inequality.** A measure $\mu$ on $\mathbb{R}^n$ satisfies the midpoint
bound with parameter $t \in \mathbb{R}$ if for all nonnegative continuous functions
$f,g,h : \mathbb{R}^n \to \mathbb{R}$ integrable with respect to $\mu$, the pointwise bound
$$f(x)g(y) \le h\left(\frac{x+y}{2}\right)^2 \exp\left(\frac{t\|x-y\|^2}{4}\right)$$
for all $x,y \in \mathbb{R}^n$ implies
$$\left(\int f\,d\mu\right)\left(\int g\,d\mu\right) \le \left(\int h\,d\mu\right)^2.$$ -/
def MidpointBound (μ : Measure E) (t : ℝ) : Prop :=
  ∀ f g h : E → ℝ, Continuous f → Continuous g → Continuous h →
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) →
    Integrable f μ → Integrable g μ → Integrable h μ →
    (∀ x y, f x * g y ≤ h ((1 / 2 : ℝ) • (x + y)) ^ 2 * exp (t * ‖x - y‖ ^ 2 / 4)) →
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ (∫ x, h x ∂μ) ^ 2

/-- A linear tilt with a quadratic penalty. -/
noncomputable def shellTilt (c : E) (t : ℝ) (x : E) : ℝ := ⟪c, x⟫ - t * ‖x‖ ^ 2 / 2

private lemma shellTilt_balance (c : E) (t : ℝ) (x y : E) :
    shellTilt c t x + shellTilt c t y + t * ‖x - y‖ ^ 2 / 4 =
      2 * shellTilt c t ((1 / 2 : ℝ) • (x + y)) := by
  simp only [shellTilt, real_inner_smul_right, inner_add_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linear_combination t / 4 * parallelogram_law_with_norm ℝ x y

private lemma midpoint_of_density {p : E → ℝ} (hp : IsLogConcaveDensity p)
    {f g h : E → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hmid : ∀ x y, f x * g y ≤ h ((1 / 2 : ℝ) • (x + y)) ^ 2) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ^ (1 / 2 : ℝ) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
  intro μ
  have hp' : Measurable (fun x => ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hp.1
  have hm (u : E → ℝ) (hu : Continuous u) : Measurable (fun x => ENNReal.ofReal (u x)) :=
    ENNReal.measurable_ofReal.comp hu.measurable
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have ht' : (1 : ℝ) / 2 < 1 := by norm_num
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  unfold μ
  rw [lintegral_withDensity_eq_lintegral_mul _ hp' (hm f hf),
    lintegral_withDensity_eq_lintegral_mul _ hp' (hm g hg),
    lintegral_withDensity_eq_lintegral_mul _ hp' (hm h hh)]
  have hpl := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht ht'
    (hp'.mul (hm f hf)) (hp'.mul (hm g hg)) (hp'.mul (hm h hh))
  rw [he] at hpl
  apply hpl
  intro x y
  have hl := hp.2.2 x y _ ht ht'
  rw [he, ← smul_add] at hl
  have hr : f x ^ (1 / 2 : ℝ) * g y ^ (1 / 2 : ℝ) ≤ h ((1 / 2 : ℝ) • (x + y)) := by
    rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_mul (hf0 x), sqrt_le_left (hh0 _)]
    exact hmid x y
  change (ENNReal.ofReal (p x) * ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (p y) * ENNReal.ofReal (g y)) ^ (1 / 2 : ℝ) ≤ _
  simp only [Pi.mul_apply, ← smul_add, ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  rw [mul_mul_mul_comm, ENNReal.ofReal_rpow_of_nonneg (hp.2.1 x) ht.le,
    ENNReal.ofReal_rpow_of_nonneg (hp.2.1 y) ht.le, ENNReal.ofReal_rpow_of_nonneg (hf0 x) ht.le,
    ENNReal.ofReal_rpow_of_nonneg (hg0 y) ht.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hp.2.1 x) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 x) _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hl) (ENNReal.ofReal_le_ofReal hr)

/-- The Gaussian tilt of a log-concave density satisfies the midpoint integral inequality
with the quadratic coefficient of the tilt. -/
theorem IsLogConcaveDensity.midpointBound_tilted {p : E → ℝ} (hp : IsLogConcaveDensity p)
    {μ : Measure E} (heq : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (c : E) (t : ℝ) : MidpointBound (μ.tilted (shellTilt c t)) t := by
  intro f g h hf hg hh hf0 hg0 hh0 hfi hgi hhi hmid
  let ν := μ.tilted (shellTilt c t)
  let z := ∫ x, exp (shellTilt c t x) ∂μ
  let w := fun x => exp (shellTilt c t x) / z
  have hz : 0 ≤ z := integral_nonneg fun _ => (exp_pos _).le
  have hw : Continuous w := by unfold w shellTilt; fun_prop
  have hw0 (x) : 0 ≤ w x := by unfold w; positivity
  have hpw (a : E → ℝ) (ha : ∀ x, 0 ≤ a x) (x) : 0 ≤ w x * a x := mul_nonneg (hw0 x) (ha x)
  have hmid' (x y : E) : (w x * f x) * (w y * g y) ≤
      (w ((1 / 2 : ℝ) • (x + y)) * h ((1 / 2 : ℝ) • (x + y))) ^ 2 := by
    rw [mul_mul_mul_comm, mul_pow]
    refine (mul_le_mul_of_nonneg_left (hmid x y) (mul_nonneg (hw0 x) (hw0 y))).trans_eq ?_
    unfold w
    rw [div_mul_div_comm, div_pow, mul_comm (_ ^ 2) (exp _), ← mul_assoc,
      div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add, shellTilt_balance, two_mul,
      Real.exp_add, sq, sq, sq]
  have hp' := midpoint_of_density hp (hw.mul hf) (hw.mul hg) (hw.mul hh)
    (hpw f hf0) (hpw g hg0) (hpw h hh0) hmid'
  dsimp only at hp'
  rw [← heq] at hp'
  have hl (u : E → ℝ) (hu : ∀ x, 0 ≤ u x) (hi : Integrable u ν) :
      (∫⁻ x, ENNReal.ofReal (w x * u x) ∂μ) = ENNReal.ofReal (∫ x, u x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hu), lintegral_tilted]
    simp_rw [ENNReal.ofReal_mul (hw0 _)]
    rfl
  have ht : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hF : 0 ≤ ∫ x, f x ∂ν := integral_nonneg hf0
  have hG : 0 ≤ ∫ x, g x ∂ν := integral_nonneg hg0
  simp only [Pi.mul_apply] at hp'
  have hH : 0 ≤ ∫ x, h x ∂ν := integral_nonneg hh0
  rw [hl f hf0 hfi, hl g hg0 hgi, hl h hh0 hhi, ENNReal.ofReal_rpow_of_nonneg hF ht,
    ENNReal.ofReal_rpow_of_nonneg hG ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg hF _),
    ENNReal.ofReal_le_ofReal_iff hH, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    ← sqrt_mul hF, sqrt_le_left hH] at hp'
  exact hp'

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {t : ℝ} [IsProbabilityMeasure μ]

/-- **Second moment bound.** Let $\mu$ be a probability measure on $\mathbb{R}^n$ satisfying
the midpoint integral inequality with parameter $t \ge 0$. Let $q : \mathbb{R}^n \to \mathbb{R}$
be nonnegative and continuous, with both $q$ and $q^2$ integrable with respect to $\mu$.
If $q(x) \le 8q((x+y)/2) + 2q(y)$ for all $x,y \in \mathbb{R}^n$, then
$$\int q^2\,d\mu \le 576\left(\int q\,d\mu\right)^2.$$ -/
theorem MidpointBound.integral_sq_le (hμ : MidpointBound μ t) (ht : 0 ≤ t)
    {q : E → ℝ} (hq : Continuous q) (hq0 : ∀ x, 0 ≤ q x) (hi : Integrable q μ)
    (hi2 : Integrable (fun x => q x ^ 2) μ)
    (hm : ∀ x y, q x ≤ 8 * q ((1 / 2 : ℝ) • (x + y)) + 2 * q y) :
    ∫ x, q x ^ 2 ∂μ ≤ 576 * (∫ x, q x ∂μ) ^ 2 := by
  let a := ∫ x, q x ∂μ
  have ha : 0 ≤ a := integral_nonneg hq0
  rcases ha.eq_or_lt with h | h
  · have hz := (integral_eq_zero_iff_of_nonneg hq0 hi).mp h.symm
    have hzero : ∫ x, q x ^ 2 ∂μ = 0 := by
      have he : (fun x => q x ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hz] with x hx
        simp [hx]
      rw [integral_congr_ae he, integral_zero]
    rw [hzero]
    positivity
  let g (x : E) := max (2 * a - q x) 0 ^ 2
  let w (x : E) := 2 * a * (8 * q x + 4 * a)
  have hg : Continuous g := by unfold g; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hgi : Integrable g μ := by
    refine (integrable_const ((2 * a) ^ 2)).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    unfold g
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (hq0 x)) (by positivity)) 2
  have hwi : Integrable w μ := (((hi.const_mul 8).add (integrable_const (4 * a))).const_mul _)
  have hg' : a ^ 2 ≤ ∫ x, g x ∂μ := by
    have hle : (∫ x, 3 * a ^ 2 - 2 * a * q x ∂μ) ≤ ∫ x, g x ∂μ := by
      refine integral_mono ((integrable_const _).sub (hi.const_mul _)) hgi fun x => ?_
      change 3 * a ^ 2 - 2 * a * q x ≤ max (2 * a - q x) 0 ^ 2
      nlinarith [sq_nonneg (max (2 * a - q x) 0 - a),
        mul_le_mul_of_nonneg_left (le_max_left (2 * a - q x) 0) ha]
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul (2 * a) q,
      integral_const, probReal_univ, one_smul] at hle
    dsimp [a] at *
    linarith
  have hw' : (∫ x, w x ∂μ) = 24 * a ^ 2 := by
    unfold w
    rw [integral_const_mul, integral_add (hi.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    unfold a
    ring
  have hp := hμ (fun x => q x ^ 2) g w (hq.pow 2) hg hw (fun x => sq_nonneg _)
    (fun x => sq_nonneg _) (fun x => by unfold w; have := hq0 x; positivity) hi2 hgi hwi
  have hpm (x y : E) : q x ^ 2 * g y ≤ w ((1 / 2 : ℝ) • (x + y)) ^ 2 *
      exp (t * ‖x - y‖ ^ 2 / 4) := by
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by positivity)))
    unfold g w
    rw [← mul_pow, mul_comm (2 * a)]
    rcases le_total (2 * a) (q y) with hy | hy
    · rw [max_eq_right (sub_nonpos.mpr hy), mul_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · apply pow_le_pow_left₀ (mul_nonneg (hq0 _) (le_max_right _ _))
      have hx : q x ≤ 8 * q ((1 / 2 : ℝ) • (x + y)) + 4 * a := by linarith [hm x y]
      exact mul_le_mul hx (max_le (sub_le_self _ (hq0 y)) (by positivity))
        (le_max_right _ _) ((hq0 x).trans hx)
  have hle := (mul_le_mul_of_nonneg_left hg' (integral_nonneg (f := fun x => q x ^ 2)
    (μ := μ) fun x => sq_nonneg _)).trans (hp hpm)
  rw [hw'] at hle
  apply le_of_mul_le_mul_right _ (show 0 < a ^ 2 by positivity)
  change _ ≤ 576 * a ^ 2 * a ^ 2
  linarith

private lemma exp_one_le_four : exp 1 ≤ 4 := by
  have hh := exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hh
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, exp_add]
  nlinarith [exp_pos (1 / 2)]

private lemma sq_le_two_mul_exp_add (s : ℝ) : s ^ 2 ≤ 2 * (exp s + exp (-s)) := by
  rcases le_total 0 s with h | h
  · have hs := pow_div_factorial_le_exp s h 2
    norm_num [Nat.factorial] at hs
    linarith [exp_pos (-s)]
  · have hs := pow_div_factorial_le_exp (-s) (neg_nonneg.mpr h) 2
    norm_num [Nat.factorial] at hs
    linarith [exp_pos s]

/-- **Variance of the radius.** Let $\mu$ be a probability measure on $\mathbb{R}^n$ satisfying
the midpoint integral inequality with parameter $t \ge 0$. If every continuous real-valued
function on $\mathbb{R}^n$ is integrable with respect to $\mu$, then
$$t \int \left(\|x\| - \int \|y\|\,d\mu(y)\right)^2 d\mu(x) \le 16.$$ -/
theorem MidpointBound.radius_variance (hμ : MidpointBound μ t) (ht : 0 ≤ t)
    (hi : ∀ {f : E → ℝ}, Continuous f → Integrable f μ) :
    t * (∫ x, (‖x‖ - ∫ y, ‖y‖ ∂μ) ^ 2 ∂μ) ≤ 16 := by
  let m := ∫ y, ‖y‖ ∂μ
  let u (x : E) := √t * (‖x‖ - m)
  have hu : Continuous u := by unfold u; fun_prop
  have h0 : (∫ x, u x ∂μ) = 0 := by
    unfold u
    rw [integral_const_mul, integral_sub (hi continuous_norm) (integrable_const _),
      integral_const, probReal_univ, one_smul, show (∫ x, ‖x‖ ∂μ) = m from rfl, sub_self, mul_zero]
  have hexp (v : E → ℝ) (hv : Continuous v) (hv0 : (∫ x, v x ∂μ) = 0) :
      1 ≤ ∫ x, exp (v x) ∂μ := by
    have hex : Continuous (fun x => exp (v x)) := by fun_prop
    have he : (∫ x, v x + 1 ∂μ) ≤ ∫ x, exp (v x) ∂μ :=
      integral_mono ((hi hv).add (integrable_const 1)) (hi hex) (fun x => add_one_le_exp (v x))
    simpa [integral_add (hi hv) (integrable_const (1 : ℝ)), hv0] using he
  have h₁ := hexp u hu h0
  have h₂ := hexp (fun x => -u x) hu.neg (by rw [integral_neg, h0, neg_zero])
  have hxy (x y : E) : exp (u x) * exp (-u y) ≤ (2 : ℝ) ^ 2 * exp (t * ‖x - y‖ ^ 2 / 4) := by
    rw [← exp_add]
    have hle : u x + -u y ≤ 1 + t * ‖x - y‖ ^ 2 / 4 := by
      unfold u
      nlinarith [mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) (sqrt_nonneg t),
        sq_nonneg (√t * ‖x - y‖ - 2), congrArg (· * ‖x - y‖ ^ 2) (sq_sqrt ht)]
    refine (exp_le_exp.mpr hle).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right (by norm_num; exact exp_one_le_four) (exp_pos _).le
  have huc : Continuous (fun x => exp (u x)) := by fun_prop
  have hnc : Continuous (fun x => exp (-u x)) := by fun_prop
  have hp := hμ (fun x => exp (u x)) (fun x => exp (-u x)) (fun _ => 2) huc hnc
    continuous_const (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) (fun _ => by norm_num)
    (hi huc) (hi hnc) (integrable_const _) hxy
  rw [integral_const, probReal_univ, one_smul] at hp
  have hub : (∫ x, u x ^ 2 ∂μ) ≤ 16 := by
    have hs : (∫ x, u x ^ 2 ∂μ) ≤ ∫ x, 2 * (exp (u x) + exp (-u x)) ∂μ :=
      integral_mono (hi (hu.pow 2)) (hi (by fun_prop)) fun x => sq_le_two_mul_exp_add _
    rw [integral_const_mul, integral_add (hi huc) (hi hnc)] at hs
    nlinarith
  unfold u at hub
  simp_rw [mul_pow, sq_sqrt ht, integral_const_mul] at hub
  exact hub

end MathlibExt.Probability.ThinShell
