/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Shortest logarithmic paths in the punctured plane

Weight ordinary speed by the reciprocal of the distance to zero. Integrating the logarithmic
velocity records both radial change and the full angular displacement, without choosing an
argument along the curve. Each admissible displacement has a minimizing exponential spiral.
-/

public section

open Set MeasureTheory Complex

namespace LogarithmicPathLength

/-- **Endpoint and length bounds from the logarithmic velocity of a path.**
Let $z:[a,b]\to\mathbb C\setminus\{0\}$ be continuously differentiable, $a\le b$, and write
$w=\int_a^b z'(t)/z(t)\,dt$. Then $z(b)=z(a)e^w$, and $|w|$ is at most the logarithmic
length $\int_a^b |z'(t)|/|z(t)|\,dt$.

Source: proved here. -/
theorem increment {a b : ℝ} (hab : a ≤ b) {z v : ℝ → ℂ} (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt z (v t) (Icc a b) t)
    (hn : ∀ t ∈ Icc a b, z t ≠ 0) :
    let w := ∫ t in a..b, v t / z t
    z b = z a * exp w ∧ ‖w‖ ≤ ∫ t in a..b, ‖v t‖ / ‖z t‖ := by
  let f (t : ℝ) := v t / z t
  have hz : ContinuousOn z (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have hf : ContinuousOn f (Icc a b) := hv.div hz hn
  let F (t : ℝ) := ∫ u in a..t, f u
  have hint := hf.intervalIntegrable_of_Icc (μ := volume) hab
  have hF : ContinuousOn F (Icc a b) := by
    simpa [F, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : a ∈ uIcc a b)
  have diff (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F (f t) t := by
    have hti : IntervalIntegrable f volume a t := hint.mono_set
      (by rw [uIcc_of_le ht.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2.le)
    exact intervalIntegral.integral_hasDerivAt_right hti
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      ((hf t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hzero (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => z s * exp (-F s)) 0 t := by
    have hz' := (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert hz'.mul (diff t ht).neg.cexp using 1
    dsimp [f]; field_simp [hn t (Ioo_subset_Icc_self ht)]; ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hz.mul hF.neg.cexp)
    hzero (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume a b)
  have hFa : F a = 0 := intervalIntegral.integral_same
  simp only [intervalIntegral.integral_zero, Pi.mul_apply, Pi.neg_apply, hFa, exp_zero, exp_neg]
    at he
  refine ⟨?_, ?_⟩
  · exact (div_eq_iff (exp_ne_zero (F b))).mp (by rw [div_eq_mul_inv]; linear_combination -he)
  · simpa only [norm_div] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun t => v t / z t) hab)

/-- **A logarithmic spiral attains the least length for a prescribed logarithmic displacement.**
For $p\in\mathbb C\setminus\{0\}$ and $w\in\mathbb C$ the path $z(t)=pe^{tw}$, $0\le t\le1$,
starts at $p$, ends at $pe^w$, and avoids zero. Its integrated logarithmic velocity is $w$ and
its logarithmic length is $|w|$, the least possible for that displacement.

Source: proved here. -/
theorem spiral (p w : ℂ) (hp : p ≠ 0) :
    let z := fun t : ℝ => p * exp (t * w)
    z 0 = p ∧ z 1 = p * exp w ∧ (∀ t, z t ≠ 0) ∧ (∀ t, HasDerivAt z (z t * w) t) ∧
      (∫ t in (0 : ℝ)..1, deriv z t / z t) = w ∧
      (∫ t in (0 : ℝ)..1, ‖deriv z t‖ / ‖z t‖) = ‖w‖ := by
  intro z
  have hn (t : ℝ) : z t ≠ 0 := mul_ne_zero hp (exp_ne_zero _)
  have hd (t : ℝ) : HasDerivAt z (z t * w) t := by
    have h := (((hasDerivAt_id t).ofReal_comp.mul_const w).cexp).const_mul p
    simpa [z, mul_assoc] using h
  refine ⟨by simp [z], by simp [z], hn, hd, ?_, ?_⟩
  · simp [fun t => (hd t).deriv, mul_div_cancel_left₀ _ (hn _)]
  · simp [fun t => (hd t).deriv, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (hn _))]

private theorem principal_norm {v w : ℂ} (hv : v ≠ 0) (he : exp w = v) : ‖log v‖ ≤ ‖w‖ := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp (he.trans (exp_log hv).symm)
  subst w
  have h₁ := neg_pi_lt_arg v; have h₂ := arg_le_pi v
  have hsq : (v.arg)^2 ≤ (v.arg + (k : ℝ) * (2 * Real.pi))^2 := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have h : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * Real.pi by positivity)
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show (k : ℝ) * (2 * Real.pi) ≤ 0 by linarith)
        (show 2 * v.arg + (k : ℝ) * (2 * Real.pi) ≤ 0 by linarith)]
    · simp
    · have h : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * Real.pi by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) * (2 * Real.pi) by linarith)
        (show 0 ≤ 2 * v.arg + (k : ℝ) * (2 * Real.pi) by linarith)]
  rw [Complex.norm_def, Complex.norm_def]; apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.log_im, pow_two] at hsq ⊢
  linarith

/-- **Shortest logarithmic length between two points of the punctured plane.**
Let $p,q\in\mathbb C\setminus\{0\}$. Among all continuously differentiable paths $z$ from $p$
to $q$ avoiding zero, the minimum of $\int_0^1 |z'(t)|/|z(t)|\,dt$ equals $|\log(q/p)|$, with
$\log$ the principal logarithm. The minimum is attained, including when $q/p$ is negative real.

Source: proved here. -/
theorem shortest (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    IsLeast {L : ℝ | ∃ z v : ℝ → ℂ, z 0 = p ∧ z 1 = q ∧ ContinuousOn v (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1, HasDerivWithinAt z (v t) (Icc 0 1) t) ∧ (∀ t ∈ Icc 0 1, z t ≠ 0) ∧
      L = ∫ t in (0 : ℝ)..1, ‖v t‖ / ‖z t‖} ‖log (q / p)‖ := by
  let w := log (q / p)
  have hr := div_ne_zero hq hp
  obtain ⟨h0, h1, hn, hd, -, hL⟩ := spiral p w hp
  let z (t : ℝ) := p * exp (t * w)
  constructor
  · refine ⟨z, fun t => z t * w, h0, ?_, (by fun_prop), fun t _ => (hd t).hasDerivWithinAt,
      fun t _ => hn t, ?_⟩
    · exact h1.trans (by rw [show exp w = q / p from exp_log hr]; field_simp)
    · simpa only [fun t => (hd t).deriv] using hL.symm
  · rintro _ ⟨z, v, h0, h1, hv, hd, hn, rfl⟩
    obtain ⟨he, hl⟩ := increment zero_le_one hv hd hn
    rw [h0, h1] at he
    exact (principal_norm hr ((eq_div_iff hp).mpr (by rw [he]; ring))).trans hl

end LogarithmicPathLength
