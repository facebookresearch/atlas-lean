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
# Integer truncations of improper integrals

Integer endpoints can miss the variation between successive integers. A remainder integral
from the integer part to the actual endpoint measures exactly the extra condition needed.
-/

public section

open Real Filter Topology MeasureTheory intervalIntegral

namespace intervalIntegral

/-- **Integer truncation criterion for convergence of an improper integral.**
Suppose $f$ is integrable on every compact interval in the nonnegative half-line. Then
$\int_0^b f$ tends to $L$ as the real endpoint $b$ tends to infinity if and only if
$\int_0^n f\to L$ for integer $n\to\infty$ and $\int_{\lfloor b\rfloor}^b f\to 0$ as
$b\to\infty$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5,
Exercise 5.5.11, p. 225, asks for a counterexample to integer sampling; the criterion with the
remainder integral is derived here using interval Lebesgue integrability. -/
theorem tendsto_integral_iff_nat_and_remainder {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable f volume a b) :
    Tendsto (fun b : ℝ => ∫ x in 0..b, f x) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ => ∫ x in 0..(n : ℝ), f x) atTop (𝓝 L) ∧
      Tendsto (fun b : ℝ => ∫ x in (⌊b⌋₊ : ℝ)..b, f x) atTop (𝓝 0) := by
  have hfloor : Tendsto (fun b : ℝ => ⌊b⌋₊) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (n : ℝ)] with b hb using Nat.le_floor hb
  have hsum : ∀ᶠ b : ℝ in atTop, (∫ x in 0..(⌊b⌋₊ : ℝ), f x) + (∫ x in (⌊b⌋₊ : ℝ)..b, f x) =
      ∫ x in 0..b, f x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb using
      integral_add_adjacent_intervals (hf _ _ le_rfl (by positivity)) (hf _ _ (by positivity) hb)
  constructor
  · intro h
    have hn := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ⟨hn, ?_⟩
    have hs := h.sub (hn.comp hfloor)
    rw [sub_self] at hs
    exact hs.congr' (hsum.mono fun b hb => by dsimp [Function.comp_def]; linarith)
  · rintro ⟨hn, hr⟩
    simpa only [add_zero] using ((hn.comp hfloor).add hr).congr' hsum

/-- **A periodic integrand whose truncation integral is a sine wave.**
For each real $b$, the integral of $2\pi\cos(2\pi x)$ from $0$ to $b$ equals $\sin(2\pi b)$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5,
Exercise 5.5.11, p. 225; this smooth witness and its integral formula are derived here. -/
theorem integral_two_pi_mul_cos (b : ℝ) :
    (∫ x in 0..b, (2 * π) * cos ((2 * π) * x)) = sin ((2 * π) * b) := by
  have h (x : ℝ) : HasDerivAt (fun t => sin ((2 * π) * t)) ((2 * π) * cos ((2 * π) * x)) x := by
    simpa [Function.comp_def, mul_comm] using (hasDerivAt_sin ((2 * π) * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * π))
  simpa using integral_eq_sub_of_hasDerivAt (a := 0) (b := b) (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- **Convergence at integer endpoints need not give an improper integral.**
There exists a continuous real function, integrable on every finite interval, whose integrals
from $0$ to $n$ tend to zero as $n$ ranges through the natural numbers, although its integrals
from $0$ to a real endpoint have no finite limit as the endpoint tends to infinity.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.5,
Exercise 5.5.11, p. 225; continuity on the whole real line and the particular integer limit zero
are derived for the chosen witness. -/
theorem exists_integral_nat_limit_not_improper_limit :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ a b, IntervalIntegrable f volume a b) ∧
      Tendsto (fun n : ℕ => ∫ x in 0..(n : ℝ), f x) atTop (𝓝 0) ∧
      ¬ ∃ L : ℝ, Tendsto (fun b : ℝ => ∫ x in 0..b, f x) atTop (𝓝 L) := by
  let f := fun x : ℝ => (2 * π) * cos ((2 * π) * x)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hnat (n : ℕ) : (∫ x in 0..(n : ℝ), f x) = 0 := by
    rw [integral_two_pi_mul_cos, mul_comm]
    simpa using sin_add_nat_mul_two_pi 0 n
  have hn : Tendsto (fun n : ℕ => ∫ x in 0..(n : ℝ), f x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hnat n).symm
  refine ⟨f, hc, hc.intervalIntegrable, hn, ?_⟩
  rintro ⟨L, hL⟩
  have he : L = 0 := tendsto_nhds_unique (hL.comp (tendsto_natCast_atTop_atTop (R := ℝ))) hn
  have hq (n : ℕ) : (∫ x in 0..((n : ℝ) + 1/4), f x) = 1 := by
    rw [integral_two_pi_mul_cos]
    rw [show 2 * π * (n + 1 / 4) = π / 2 + (n : ℝ) * (2 * π) by ring,
      sin_add_nat_mul_two_pi, sin_pi_div_two]
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1/4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1 : L = 1 := tendsto_nhds_unique (hL.comp ht)
    (tendsto_const_nhds.congr fun n => (hq n).symm)
  linarith

end intervalIntegral
