/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.ScalarModelReferenceAdaptiveTracking
public import MathlibExt.Analysis.LaplaceTransform.Basic
import MathlibExt.Analysis.LaplaceTransform.ExponentialBound

/-!
# Laplace transforms of periodic functions

A function on `[0, ∞)` that repeats with period `P > 0` has a Laplace transform determined by a
single period: for real `s > 0`, and more generally for complex `s` with `0 < Re s`,
`∫₀^∞ e^{-st} f(t) dt = (∫₀^P e^{-st} f(t) dt) / (1 - e^{-sP})`.

## Main results

* `laplace_of_periodic`: for a real function `f` that is piecewise continuous on `[0, ∞)` in the
  sense of `PiecewiseContinuousOnNonneg` and satisfies `f (t + P) = f t` for `t ≥ 0`, the Laplace
  transform of `f` converges at every real `s > 0` and equals the integral over one period
  divided by `1 - e^{-sP}`.
* `laplace_of_periodic_of_re_pos`: the same for every complex `s` with `0 < s.re`.

## Implementation notes

The statements use `LaplaceConvergent` and `laplace` from
`MathlibExt.Analysis.LaplaceTransform.Basic`, applied to `f` composed with the inclusion of `ℝ`
in `ℂ` (with a real parameter `s` cast to `ℂ` in `laplace_of_periodic`), and the hypothesis is
`WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted.PiecewiseContinuousOnNonneg`.
A function with finite one-sided limits at every point is bounded on each compact interval, so
`f` is bounded on `[0, P]`, and periodicity carries the bound to `[0, ∞)`; convergence then
follows from `laplaceConvergent_of_norm_le_exp`. The formula splits the integral at `P` with
Mathlib's `intervalIntegral.integral_interval_add_Ioi` and translates the tail by `P` with
`MeasureTheory.integral_add_right_eq_self`.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.1.2,
  §6.2.6)][lebl2026diffyqs]
-/

open Filter MeasureTheory Set
open scoped Topology
open WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted (PiecewiseContinuousOnNonneg)

public section

/-- A piecewise continuous function on `[0, ∞)` is bounded on every interval `[0, T]`. -/
private theorem exists_abs_le_of_piecewiseContinuousOnNonneg {f : ℝ → ℝ}
    (hf : PiecewiseContinuousOnNonneg f) (T : ℝ) : ∃ C, ∀ t ∈ Icc 0 T, |f t| ≤ C := by
  refine isCompact_Icc.induction_on (p := fun u => ∃ C, ∀ t ∈ u, |f t| ≤ C) ⟨0, by simp⟩
    (fun u v huv ⟨C, hC⟩ => ⟨C, fun t ht => hC t (huv ht)⟩)
    (fun u v ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun t ht => ht.elim
      (fun h => (hC t h).trans (le_max_left _ _)) (fun h => (hD t h).trans (le_max_right _ _))⟩)
    fun x hx => ?_
  -- Near `x`, the values of `f` on `[0, T]` stay close to its one-sided limits or equal `f x`.
  obtain ⟨B₁, hB₁⟩ : ∃ B, ∀ᶠ t in 𝓝[<] x, t ∈ Icc 0 T → |f t| ≤ B := by
    rcases hx.1.eq_or_lt with h0 | h0
    · exact ⟨0, eventually_nhdsWithin_of_forall fun t (ht : t < x) h => absurd h.1 (by linarith)⟩
    · obtain ⟨l, hl⟩ := hf.2.1 x h0
      exact ⟨|l| + 1, (hl.abs.eventually (eventually_le_nhds (lt_add_one |l|))).mono
        fun t ht _ => ht⟩
  obtain ⟨l, hl⟩ := hf.2.2 x hx.1
  have hB₂ : ∀ᶠ t in 𝓝[>] x, t ∈ Icc 0 T → |f t| ≤ |l| + 1 :=
    (hl.abs.eventually (eventually_le_nhds (lt_add_one |l|))).mono fun t ht _ => ht
  set B := max (max B₁ (|l| + 1)) |f x|
  have hnhds : ∀ᶠ t in 𝓝 x, t ∈ Icc 0 T → |f t| ≤ B := by
    rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup, eventually_pure]
    refine ⟨⟨hB₁.mono fun t ht h => (ht h).trans ?_, hB₂.mono fun t ht h => (ht h).trans ?_⟩,
      fun _ => le_max_right _ _⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨{t | |f t| ≤ B}, mem_nhdsWithin_iff_eventually.2 hnhds, B, fun t ht => ht⟩

/-- A piecewise continuous function on `[0, ∞)` is almost everywhere strongly measurable on
`(0, ∞)`. -/
private theorem aestronglyMeasurable_of_piecewiseContinuousOnNonneg {f : ℝ → ℝ}
    (hf : PiecewiseContinuousOnNonneg f) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have h : ∀ n : ℕ, AEStronglyMeasurable f (volume.restrict (Icc 0 ((n : ℝ) + 1))) := by
    intro n
    obtain ⟨s, hs, hcont⟩ := hf.1 ((n : ℝ) + 1) (by positivity)
    have h1 := hcont.aestronglyMeasurable (μ := volume) (measurableSet_Icc.diff hs.measurableSet)
    rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self (hs.measure_zero volume))] at h1
  refine (aestronglyMeasurable_iUnion_iff.2 h).mono_set fun t ht => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact mem_iUnion.2 ⟨n, (mem_Ioi.1 ht).le, by linarith⟩

/-- A function on `[0, ∞)` with `f (t + P) = f t` for `t ≥ 0` that is bounded by `C` on
`[0, P]` is bounded by `C` on `[0, ∞)`. -/
private theorem abs_le_of_periodic {f : ℝ → ℝ} {P C : ℝ} (hP : 0 < P)
    (hper : ∀ t, 0 ≤ t → f (t + P) = f t) (hC : ∀ t ∈ Icc 0 P, |f t| ≤ C) {t : ℝ}
    (ht : 0 ≤ t) : |f t| ≤ C := by
  have key : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → f (r + n * P) = f r := by
    intro n
    induction n with
    | zero => intro r _; simp
    | succ n ih =>
      intro r hr
      rw [Nat.cast_succ, show r + (n + 1) * P = r + n * P + P by ring,
        hper _ (by positivity), ih r hr]
  set n := ⌊t / P⌋₊
  have hn : (n : ℝ) * P ≤ t := (le_div_iff₀ hP).1 (Nat.floor_le (div_nonneg ht hP.le))
  have hn' : t < ((n : ℝ) + 1) * P := (div_lt_iff₀ hP).1 (Nat.lt_floor_add_one _)
  have h := key n (t - n * P) (by linarith)
  rw [sub_add_cancel] at h
  rw [h]
  exact hC _ ⟨by linarith, by linarith⟩

/-- **Periodic inputs: the one-period formula for complex parameters.** Let $P > 0$ and let
$f : \mathbb{R} \to \mathbb{R}$ be piecewise continuous on $[0, \infty)$, that is, continuous on
each interval $[0, T]$ outside finitely many points, with a finite limit from the right at every
$t \ge 0$ and a finite limit from the left at every $t > 0$, and suppose $f(t + P) = f(t)$ for
every $t \ge 0$. Then for every complex $s$ with $\operatorname{Re} s > 0$ the Laplace integral of
$f$ at $s$ converges absolutely and

$$\int_0^\infty e^{-st} f(t)\,dt = \frac{\int_0^P e^{-st} f(t)\,dt}{1 - e^{-sP}}.$$

The values of $f$ at negative times play no role. In particular, the formula holds for every
real $s > 0$.

Source: the case of real $s > 0$ is [J. Lebl, *Notes on Diffy Qs: Differential Equations for
Engineers* (§6.2.6, pp. 305–306)][lebl2026diffyqs], which derives the formula by splitting the
integral at $P$, with existence from [J. Lebl, *Notes on Diffy Qs: Differential Equations for
Engineers* (§6.1.2, Theorem 6.1.2 and the remark extending it to piecewise continuous functions,
pp. 296–297)][lebl2026diffyqs]; the complex parameter and the boundedness of a piecewise continuous
periodic $f$ are derived here. -/
theorem laplace_of_periodic_of_re_pos {f : ℝ → ℝ} (hf : PiecewiseContinuousOnNonneg f) {P : ℝ}
    (hP : 0 < P) (hper : ∀ t, 0 ≤ t → f (t + P) = f t) {s : ℂ} (hs : 0 < s.re) :
    LaplaceConvergent (fun t => (f t : ℂ)) s ∧
      laplace (fun t => (f t : ℂ)) s =
        (∫ t in (0 : ℝ)..P, Complex.exp (-s * t) * f t) / (1 - Complex.exp (-s * P)) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_piecewiseContinuousOnNonneg hf P
  have hconv : LaplaceConvergent (fun t => (f t : ℂ)) s := by
    refine laplaceConvergent_of_norm_le_exp _ 0 (max C 0)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_of_piecewiseContinuousOnNonneg hf))
      (le_max_right _ _) (fun t ht => ?_) (by simpa using hs)
    rw [Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    exact (abs_le_of_periodic hP hper hC ht).trans (le_max_left _ _)
  refine ⟨hconv, ?_⟩
  set g : ℝ → ℂ := fun t => Complex.exp (-s * t) • (f t : ℂ) with hg
  have hL : laplace (fun t => (f t : ℂ)) s = ∫ t in Ioi 0, g t := rfl
  have hI : ∫ t in (0 : ℝ)..P, Complex.exp (-s * t) * f t = ∫ t in (0 : ℝ)..P, g t := by
    simp only [hg, smul_eq_mul]
  -- The tail beyond `P` is the whole integral, translated by `P` and damped by `e^{-sP}`.
  have htail : ∫ t in Ioi P, g t = Complex.exp (-s * P) * ∫ t in Ioi 0, g t := by
    calc ∫ t in Ioi P, g t = ∫ t, (Ioi P).indicator g t :=
          (integral_indicator measurableSet_Ioi).symm
      _ = ∫ t, (Ioi P).indicator g (t + P) :=
        (integral_add_right_eq_self (fun t => (Ioi P).indicator g t) P).symm
      _ = ∫ t, (Ioi 0).indicator (fun t => g (t + P)) t := by
        congr 1
        ext t
        by_cases ht : 0 < t
        · rw [indicator_of_mem (show t + P ∈ Ioi P by simpa using ht),
            indicator_of_mem (show t ∈ Ioi 0 from ht)]
        · rw [indicator_of_notMem (show t + P ∉ Ioi P by simpa using ht),
            indicator_of_notMem (show t ∉ Ioi 0 from ht)]
      _ = ∫ t in Ioi 0, g (t + P) := integral_indicator measurableSet_Ioi
      _ = ∫ t in Ioi 0, Complex.exp (-s * P) * g t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [hg, smul_eq_mul, Complex.ofReal_add, hper t (le_of_lt ht)]
        rw [show -s * ((t : ℂ) + P) = -s * P + -s * t by ring, Complex.exp_add]
        ring
      _ = Complex.exp (-s * P) * ∫ t in Ioi 0, g t := integral_const_mul _ _
  have hsplit : (∫ t in (0 : ℝ)..P, g t) + (∫ t in Ioi P, g t) = ∫ t in Ioi 0, g t :=
    intervalIntegral.integral_interval_add_Ioi hconv (hconv.mono_set (Ioi_subset_Ioi hP.le))
  have hne : 1 - Complex.exp (-s * P) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h1 := congrArg norm h
    rw [norm_one, Complex.norm_exp] at h1
    have h2 : (-s * (P : ℂ)).re < 0 := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith
    exact (Real.exp_lt_one_iff.2 h2).ne h1.symm
  rw [hL, hI, eq_div_iff hne]
  linear_combination -hsplit + htail

/-- **One period determines the Laplace transform of a periodic input.** Let $P > 0$ and let
$f : \mathbb{R} \to \mathbb{R}$ be piecewise continuous on $[0, \infty)$, that is, continuous on
each interval $[0, T]$ outside finitely many points, with a finite limit from the right at every
$t \ge 0$ and a finite limit from the left at every $t > 0$, and suppose $f(t + P) = f(t)$ for
every $t \ge 0$. Then for every real $s > 0$ the Laplace integral of $f$ at $s$ converges
absolutely and

$$\int_0^\infty e^{-st} f(t)\,dt = \frac{\int_0^P e^{-st} f(t)\,dt}{1 - e^{-sP}}.$$

The values of $f$ at negative times play no role.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.2.6,
pp. 305–306)][lebl2026diffyqs], which derives the formula by splitting the integral at $P$ and
notes that the transform of a piecewise continuous periodic input exists for $s > 0$, and
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§6.1.2, Theorem 6.1.2 and the
remark extending it to piecewise continuous functions, pp. 296–297)][lebl2026diffyqs] for that
existence; the boundedness of a piecewise continuous periodic $f$ is derived here. -/
theorem laplace_of_periodic {f : ℝ → ℝ} (hf : PiecewiseContinuousOnNonneg f) {P : ℝ}
    (hP : 0 < P) (hper : ∀ t, 0 ≤ t → f (t + P) = f t) {s : ℝ} (hs : 0 < s) :
    LaplaceConvergent (fun t => (f t : ℂ)) s ∧
      laplace (fun t => (f t : ℂ)) s =
        (∫ t in (0 : ℝ)..P, Complex.exp (-s * t) * f t) / (1 - Complex.exp (-s * P)) :=
  laplace_of_periodic_of_re_pos hf hP hper (by simpa using hs)
