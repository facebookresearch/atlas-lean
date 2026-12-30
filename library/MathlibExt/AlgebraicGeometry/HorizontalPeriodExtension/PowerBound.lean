/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Weight
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Growth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Power bounds for ratios of minors

For correctly sized minors with positive scale and positive height exponent, the
logarithm of the weight is strictly subharmonic wherever the weight is positive in the
upper half-plane. Under the deck nilpotence bound, the strip estimates then control
ratios to a minor known to be nonzero at a sufficiently high point.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {b k : ℕ} {z : ℂ} {p : ℤ}
local notation "L" => EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ
local notation "π₁" => Function.Periodic.qParam 1
local notation "lap" => Laplacian.laplacian

/-- Take a minor of size equal to the level rank at `i`, with positive scale and positive
height exponent. At a point of positive height with positive weight, the logarithm of the
weight is real C² and its Laplacian lies in `(0, (n + 32 C)/y²]`, with `C` the grading
constant. -/
theorem weight_laplacian (hk : Module.finrank ℂ (level H p Complex.I) = k)
    (l : Fin k → L) {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) (hz : 0 < z.im)
    (hp : 0 < weight H b p l D n z) :
    ContDiffAt ℝ 2 (Real.log ∘ weight H b p l D n) z ∧
      lap (Real.log ∘ weight H b p l D n) z ∈
        Set.Ioc 0 (((n : ℝ) + 32 * gradingConstant H) / z.im ^ 2) := by
  obtain ⟨g, j, dg, dj, hj, ⟨hl, hu⟩, he⟩ := weight_chart H b hk l D n hz
  have hgn : g z ≠ 0 := by
    intro hh
    rw [he.self_of_nhds] at hp
    simp [hh] at hp
  let a := (2 : ℝ) • (fun t => Real.log ‖g t‖) - (fun _ => Real.log D)
  let d := (n : ℝ) • (fun t : ℂ => Real.log t.im)
  let u := fun t => Real.log ‖j t‖
  have ha : InnerProductSpace.HarmonicAt a z :=
    ((dg.harmonicAt_log_norm hgn).const_smul (c := (2 : ℝ))).sub
      (InnerProductSpace.harmonicAt_const _)
  have di : ContDiffAt ℝ 2 (fun t : ℂ => Real.log t.im) z :=
    Complex.imCLM.contDiff.contDiffAt.log hz.ne'
  have dd : ContDiffAt ℝ 2 d z := di.const_smul (n : ℝ)
  have du : ContDiffAt ℝ 2 u z := (dj.norm ℂ hj).log (norm_ne_zero_iff.mpr hj)
  have de : Filter.EventuallyEq (nhds z) (Real.log ∘ weight H b p l D n) (a - d - u) := by
    filter_upwards [he, Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
      dg.continuousAt.eventually_ne hgn, dj.continuousAt.eventually_ne hj] with t ht ht' hg hj'
    change 0 < t.im at ht'
    simp only [Function.comp_apply, ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, d, u]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hD.ne' (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    ring
  have dad : ContDiffAt ℝ 2 (a - d) z := ha.1.sub dd
  have df : ContDiffAt ℝ 2 (a - d - u) z := dad.sub du
  refine ⟨df.congr_of_eventuallyEq de, ?_⟩
  have hd : lap d z = -(n : ℝ) / z.im ^ 2 := by
    unfold d
    rw [InnerProductSpace.laplacian_smul _ di, smul_eq_mul, laplacian_log_height hz,
      ← mul_div_assoc, mul_neg_one]
  rw [(InnerProductSpace.laplacian_congr_nhds de).self_of_nhds, dad.laplacian_sub du,
    ha.1.laplacian_sub dd, ha.2.self_of_nhds, Pi.zero_apply, hd, neg_div, zero_sub, neg_neg]
  unfold u
  constructor
  · exact sub_pos.mpr (hu.trans_lt (by positivity))
  · have h := density_bound H hz
    rw [add_div]
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 by norm_num)
    rw [← mul_div_assoc, ← mul_assoc] at h'
    norm_num at h'
    linarith only [hl, h']

/-- If the deck difference has zero `b`th power and the level has rank `k` at `i`, all
order-`b` minors of size `k` from finitely many functionals give strip weights with common
positive scale and positive height exponent. -/
theorem simultaneous_weights (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (hk : Module.finrank ℂ (level H p Complex.I) = k) {ι : Type*} [Finite ι]
    (l : ι → L) : ∃ (D : ℝ) (n : ℕ), 0 < D ∧ 0 < n ∧
      ∀ a : Fin k → ι, StripWeight (weight H b p (l ∘ a) D n) := by
  obtain ⟨D, n, hd, hm⟩ := minor_bound H (p := p) b k l
  refine ⟨D, n + 1, hd, Nat.succ_pos _, fun a => ?_⟩
  have per := weight_periodic H hT hk (l ∘ a) D (n + 1)
  refine ⟨per, fun t ht => (weight_continuous H b hk (l ∘ a) hd (n + 1)
    (zero_lt_one.trans_le ht)).1, ?_, ?_⟩
  · intro t ht
    let u := t - (⌊t.re⌋ : ℤ)
    have hu : 1 ≤ u.im := by rw [show u.im = _ from (reduce_strip t).2]; exact ht
    have hu' := zero_lt_one.trans_le hu
    obtain ⟨s, _, hs⟩ := local_frame H hk hu'
    have h := hs.self_of_nhds
    rw [← periodic_shift per t ⌊t.re⌋, weight_eq H b (l ∘ a) D (n + 1) hu' h]
    have hn := gram_ne H hu' h
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    apply (hm u (reduce_strip t).1 hu _ h a).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hu (Nat.le_succ n)) hd.le) (norm_nonneg _)
  intro t ht hp
  have h := weight_laplacian H hk (l ∘ a) hd (Nat.succ_pos n) (zero_lt_one.trans_le ht) hp
  exact ⟨h.1, h.2.1⟩

/-- Suppose the deck difference has zero `b`th power and the level has rank `k` at `i`. Fix
finitely many functionals and a pivot tuple of size `k`. Assume the pivot minor at order `b`
is nonzero on a frame at a point of height at least one with exponential parameter norm less
than one eighth its norm at height one. Above some height at least one, the pivot is nonzero
on every frame and dominates in norm all minors from the list multiplied by a common power of
the exponential parameter. -/
theorem minor_power (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (hk : Module.finrank ℂ (level H p Complex.I) = k)
    {ι : Type*} [Finite ι] (l : ι → L) (a : Fin k → ι)
    {c : ℂ} (hc : 1 ≤ c.im) (hq : ‖π₁ c‖ < ‖π₁ Complex.I‖ / 8)
    {s : Fin k → E} (hs : IsFrame (level H p c) s) (ha : minor H b c s (l ∘ a) ≠ 0) :
    ∃ (Y : ℝ) (m : ℕ), 1 ≤ Y ∧ ∀ z : ℂ, Y < z.im →
      ∀ u : Fin k → E, IsFrame (level H p z) u →
        minor H b z u (l ∘ a) ≠ 0 ∧
          ∀ d : Fin k → ι, ‖π₁ z ^ m * minor H b z u (l ∘ d)‖ ≤ ‖minor H b z u (l ∘ a)‖ := by
  obtain ⟨D, n, hD, hn, hw⟩ := simultaneous_weights H hT hk l
  let f := weight H b p (l ∘ a) D n
  have hc' : 0 < f c := by
    have h := zero_lt_one.trans_le hc
    have h' := gram_ne H h hs
    unfold f
    rw [weight_eq H b _ _ _ h hs]
    positivity
  obtain ⟨y, hy⟩ := (hw a).positive_above hc hq hc'
    (fun t ht => (weight_continuous H b hk (l ∘ a) hD n (zero_lt_one.trans_le ht)).2)
  let Y := max 1 y
  have hY : 1 ≤ Y := le_max_left _ _
  have hp (t : ℂ) (ht : Y ≤ t.im) : 0 < f t := hy t ((le_max_right _ _).trans ht)
  have hK : 0 ≤ (n : ℝ) + 32 * gradingConstant H := by
    have := gradingConstant_pos H
    positivity
  obtain ⟨m, hm⟩ := (hw a).power_bound hY hp hK fun t ht =>
    (weight_laplacian H hk (l ∘ a) hD hn (zero_lt_one.trans_le (hY.trans ht)) (hp t ht)).2.2
  refine ⟨Y + 2, m, by linarith, fun t ht u hu => ?_⟩
  have ht' : Y ≤ t.im := by linarith
  have h := zero_lt_one.trans_le (hY.trans ht')
  have hpos := hp t ht'
  unfold f at hpos
  rw [weight_eq H b _ _ _ h hu] at hpos
  refine ⟨fun he => by simp [he] at hpos, fun d => ?_⟩
  have h₁ := ((hw d).range t (hY.trans ht')).2
  have h₂ := hm t ht
  rw [weight_eq H b _ _ _ h hu] at h₁ h₂
  have denominator : 0 < D * t.im ^ n * ‖(gram H u).det‖ := by
    have := gram_ne H h hu
    positivity
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_left ((div_le_one denominator).mp h₁) (sq_nonneg _)).trans
    ((le_div_iff₀ denominator).mp h₂)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
