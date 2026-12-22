/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Decay of decreasing integrands on a half-line

A convergent improper integral of a nonnegative nonincreasing function forces decay. The
nonincreasing hypothesis compares each value to the average on the preceding half-interval.
-/

public section

open Real Set Filter Topology MeasureTheory

namespace intervalIntegral

/-- **Decay faster than the reciprocal for a decreasing integrable tail.**
Suppose $f$ is nonnegative and nonincreasing on $[0,\infty)$ and $\int_0^b f$ has a finite
limit as $b\to\infty$. Then $t f(t)\to 0$ as $t\to\infty$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5,
Exercise 5.5.9(a), p. 225, asks for $f(t)\to0$; the rate for the product is derived here. -/
theorem tendsto_mul_of_antitone_integral {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    (h0 : ∀ t ∈ Ici 0, 0 ≤ f t) {L : ℝ} (hI : Tendsto (fun b => ∫ x in 0..b, f x) atTop (𝓝 L)) :
    Tendsto (fun t => t * f t) atTop (𝓝 0) := by
  let P (b : ℝ) := ∫ x in 0..b, f x
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : IntervalIntegrable f volume a b :=
    (hf.mono (uIcc_of_le hb ▸ fun _ hx => ha.trans hx.1)).intervalIntegrable
  have hhalf : Tendsto (fun t : ℝ => t/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hd : Tendsto (fun t => 2 * (P t - P (t/2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hI.sub (hI.comp hhalf))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using mul_nonneg ht (h0 t ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hhalf0 : 0 ≤ t/2 := by positivity
    have hhalft : t/2 ≤ t := by linarith
    have hlow := integral_mono_on (μ := volume) hhalft (intervalIntegrable_const (c := f t))
      (hi hhalf0 hhalft) (fun x hx => hf (hhalf0.trans hx.1) ht hx.2)
    rw [integral_const, smul_eq_mul] at hlow
    have he := integral_add_adjacent_intervals (hi le_rfl hhalf0) (hi hhalf0 hhalft)
    dsimp [P]
    linarith

/-- **A nonnegative decreasing integrand tends to zero if its improper integral converges.**
If $f$ is nonnegative and nonincreasing on $[0,\infty)$ and the partial integrals
$\int_0^b f(x)\,dx$ tend to a finite real limit, then $f(t)\to 0$ as $t\to\infty$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5,
Exercise 5.5.9(a), p. 225. -/
theorem tendsto_zero_of_antitone_integral {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    (h0 : ∀ t ∈ Ici 0, 0 ≤ f t) {L : ℝ} (hI : Tendsto (fun b => ∫ x in 0..b, f x) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_of_antitone_integral hf h0 hI)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using h0 t ht
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact le_mul_of_one_le_left (h0 t (zero_le_one.trans ht)) ht

/-- **Decay to zero does not imply convergence of a decreasing function's improper integral.**
There exists a nonnegative, nonincreasing real function on $[0,\infty)$ which tends to zero at
infinity but whose partial integrals from zero tend to positive infinity.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5,
Exercise 5.5.9(b), p. 225; divergence to positive infinity is proved for the chosen witness. -/
theorem exists_antitone_tendsto_zero_integral_atTop :
    ∃ f : ℝ → ℝ, (∀ t ∈ Ici 0, 0 ≤ f t) ∧ AntitoneOn f (Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
      Tendsto (fun b => ∫ x in 0..b, f x) atTop atTop := by
  let f (t : ℝ) := (t + 1)⁻¹
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_id
  refine ⟨f, fun t ht => inv_nonneg.mpr (by linarith [show 0 ≤ t from ht]), ?_,
    tendsto_inv_atTop_zero.comp hshift, (tendsto_log_atTop.comp hshift).congr' ?_⟩
  · intro a ha b _ hab
    exact inv_anti₀ (by linarith [show 0 ≤ a from ha]) (by linarith)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    change log (b + 1) = ∫ x in 0..b, (x + 1)⁻¹
    rw [integral_comp_add_right (fun x : ℝ => x⁻¹), zero_add,
      integral_inv_of_pos zero_lt_one (by linarith : 0 < b + 1), div_one]

end intervalIntegral
