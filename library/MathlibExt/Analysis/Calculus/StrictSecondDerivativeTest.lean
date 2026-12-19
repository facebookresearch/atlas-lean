/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MathlibExt.Topology.Order.LocalExtr

/-!
# Strict second-derivative test

Mathlib's second-derivative test
(`isLocalMin_of_deriv_deriv_pos`, `isLocalMax_of_deriv_deriv_neg` in
`Mathlib/Analysis/Calculus/DerivativeTest.lean`) concludes only the
non-strict `IsLocalMin` / `IsLocalMax`: the function value at the critical
point is `≤` nearby values. This file adds the strict version: under the
same hypotheses, the critical point is a *strict* local extremum, i.e. the
inequality is strict at every distinct nearby point.
`MathlibExt.Topology.Order.LocalExtr` supplies the generic strict predicates,
the bridge lemmas back to Mathlib's non-strict notions, and the negation
lemmas used to derive the maximum version from the minimum version.

The proof goes through the sign of the first derivative: if
`deriv (deriv f) x₀ > 0` and `deriv f x₀ = 0`, then
`eventually_nhdsWithin_sign_eq_of_deriv_pos` says `deriv f` is negative
just left of `x₀` and positive just right of `x₀`, so `f` is strictly
antitone on an interval ending at `x₀` and strictly monotone on an
interval starting at `x₀` (`strictAntiOn_of_deriv_neg`,
`strictMonoOn_of_deriv_pos`).

## Main results

* `isStrictLocalMin_of_deriv_deriv_pos`: the strict second-derivative
  test, minimum version.
* `isStrictLocalMax_of_deriv_deriv_neg`: the strict second-derivative
  test, maximum version.
* `exists_radius_pos_of_deriv_deriv_pos`, `exists_radius_neg_of_deriv_deriv_neg`: if `f` is
  continuous at `x₀`, `f(x₀) = 0`, `f'(x₀) = 0` and `f''(x₀) > 0` (resp. `< 0`), then `f > 0`
  (resp. `f < 0`) at every `z` with `0 < |z - x₀| < δ`, for some `δ > 0`.

Source: `v1/Atlas/RealAnalysis/targets.yaml`, **Theorem (Second Derivative
Test)**, "Taylor's Theorem section", and
`v1/Atlas/RealAnalysis/code/Derivatives/Taylor.lean`
(`second_derivative_test_min`). The v1 statement assumes `ContDiffAt ℝ 2`
and concludes `IsStrictLocalMin` with `iteratedDeriv 2 f x₀ > 0`. Here the
hypotheses are Mathlib's weaker ones (`deriv (deriv f) x₀ > 0` and
`ContinuousAt f x₀`, no `ContDiffAt` needed: the sign of `deriv f` near
`x₀` comes from Mathlib's sign lemma, and the strict-monotonicity lemmas
derive differentiability on the interval interiors from that sign, so
continuity at `x₀` itself is the only extra hypothesis), the minimum
version is stated in Mathlib's `deriv (deriv f)` form, and the maximum
version (absent from v1) is added.
-/

@[expose] public section

open Filter Topology

/-- **Strict second-derivative test, minimum version.** Let $f : \mathbb{R} \to \mathbb{R}$ and
$x_0 \in \mathbb{R}$. If $f''(x_0) > 0$, $f'(x_0) = 0$, and $f$ is continuous at $x_0$, then $f$
has a strict local minimum at $x_0$.

Source: `v1/Atlas/RealAnalysis/targets.yaml`, Theorem (Second Derivative
Test), as strengthened in this file's header: the v1 `ContDiffAt ℝ 2`
hypothesis is weakened to `ContinuousAt`, and `iteratedDeriv 2` is written
in Mathlib's `deriv (deriv f)` form. -/
theorem isStrictLocalMin_of_deriv_deriv_pos {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : 0 < deriv (deriv f) x₀) (hd : deriv f x₀ = 0)
    (hc : ContinuousAt f x₀) : IsStrictLocalMin f x₀ := by
  have hsign : ∀ᶠ x in 𝓝 x₀, SignType.sign (deriv f x) = SignType.sign (x - x₀) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos hf hd
  rw [Metric.eventually_nhds_iff] at hsign
  obtain ⟨δ, hδ, hsign⟩ := hsign
  have hdiff_of_ne : ∀ z : ℝ, z ≠ x₀ → dist z x₀ < δ → DifferentiableAt ℝ f z := by
    intro z hz0 hdist
    have hsz := hsign hdist
    have hne : SignType.sign (z - x₀) ≠ 0 := by
      rw [Ne, sign_eq_zero_iff]
      exact sub_ne_zero.mpr hz0
    have hderiv : deriv f z ≠ 0 := by
      intro h0
      rw [h0, sign_zero] at hsz
      exact hne hsz.symm
    exact differentiableAt_of_deriv_ne_zero hderiv
  -- `f` is continuous on the whole ball: at `x₀` by assumption, elsewhere by differentiability.
  have hcont : ContinuousOn f (Metric.ball x₀ δ) := by
    intro z hz
    by_cases hz0 : z = x₀
    · subst hz0
      exact hc.continuousWithinAt
    · exact (hdiff_of_ne z hz0 hz).continuousAt.continuousWithinAt
  change ∀ᶠ x in 𝓝[≠] x₀, f x₀ < f x
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {y} hy hyne => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hyne
  rcases lt_or_gt_of_ne hyne with hlt | hgt
  · -- `y < x₀`: `f` is strictly antitone on `[y, x₀]`, so `f x₀ < f y`.
    have hsub : Set.Icc y x₀ ⊆ Metric.ball x₀ δ :=
      (convex_ball x₀ δ).ordConnected.out hy (Metric.mem_ball_self hδ)
    have hanti : StrictAntiOn f (Set.Icc y x₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc y x₀) (hcont.mono hsub)
      intro z hz
      rw [interior_Icc] at hz
      have hsz := hsign (hsub (Set.Ioo_subset_Icc_self hz))
      rw [sign_neg (sub_neg.mpr hz.2)] at hsz
      exact sign_eq_neg_one_iff.mp hsz
    exact hanti (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
  · -- `x₀ < y`: `f` is strictly monotone on `[x₀, y]`, so `f x₀ < f y`.
    have hsub : Set.Icc x₀ y ⊆ Metric.ball x₀ δ :=
      (convex_ball x₀ δ).ordConnected.out (Metric.mem_ball_self hδ) hy
    have hmono : StrictMonoOn f (Set.Icc x₀ y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x₀ y) (hcont.mono hsub)
      intro z hz
      rw [interior_Icc] at hz
      have hsz := hsign (hsub (Set.Ioo_subset_Icc_self hz))
      rw [sign_pos (sub_pos.mpr hz.1)] at hsz
      exact sign_eq_one_iff.mp hsz
    exact hmono (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt

/-- **Strict second-derivative test, maximum version.** Let $f : \mathbb{R} \to \mathbb{R}$ and
$x_0 \in \mathbb{R}$. If $f''(x_0) < 0$, $f'(x_0) = 0$, and $f$ is continuous at $x_0$, then $f$
has a strict local maximum at $x_0$.

This is the minimum version applied to $-f$. -/
theorem isStrictLocalMax_of_deriv_deriv_neg {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : deriv (deriv f) x₀ < 0) (hd : deriv f x₀ = 0)
    (hc : ContinuousAt f x₀) : IsStrictLocalMax f x₀ := by
  simpa using isStrictLocalMin_of_deriv_deriv_pos (f := (-f ·))
    (by simpa) (by simpa) hc.neg |>.neg

/-- **Sign near a critical zero with positive second derivative.** Let
$f : \mathbb{R} \to \mathbb{R}$ and $x_0 \in \mathbb{R}$. If $f$ is continuous at $x_0$,
$f(x_0) = 0$, $f'(x_0) = 0$ and $f''(x_0) > 0$ (a derivative that does not exist is read as $0$),
then there is $\delta > 0$ such that $f(z) > 0$ for every $z$ with $0 < |z - x_0| < \delta$.

Source: derived here from `isStrictLocalMin_of_deriv_deriv_pos`. -/
theorem exists_radius_pos_of_deriv_deriv_pos {f : ℝ → ℝ} {x₀ : ℝ}
    (hf0 : f x₀ = 0) (hf1 : deriv f x₀ = 0) (hf2 : 0 < deriv (deriv f) x₀)
    (hc : ContinuousAt f x₀) :
    ∃ δ > 0, ∀ z, 0 < |z - x₀| → |z - x₀| < δ → 0 < f z := by
  have hmin := isStrictLocalMin_of_deriv_deriv_pos hf2 hf1 hc
  simp only [IsStrictLocalMin, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ, hδ, hmin⟩ := hmin
  refine ⟨δ, hδ, fun z hz0 hzδ => ?_⟩
  have hne : z ≠ x₀ := fun heq => by simp [heq] at hz0
  have hlt := hmin (by rwa [Real.dist_eq]) (by simpa using hne)
  simpa [hf0] using hlt

/-- **Sign near a critical zero with negative second derivative.** Let
$f : \mathbb{R} \to \mathbb{R}$ and $x_0 \in \mathbb{R}$. If $f$ is continuous at $x_0$,
$f(x_0) = 0$, $f'(x_0) = 0$ and $f''(x_0) < 0$ (a derivative that does not exist is read as $0$),
then there is $\delta > 0$ such that $f(z) < 0$ for every $z$ with $0 < |z - x_0| < \delta$.

Source: derived here from `isStrictLocalMax_of_deriv_deriv_neg`. -/
theorem exists_radius_neg_of_deriv_deriv_neg {f : ℝ → ℝ} {x₀ : ℝ}
    (hf0 : f x₀ = 0) (hf1 : deriv f x₀ = 0) (hf2 : deriv (deriv f) x₀ < 0)
    (hc : ContinuousAt f x₀) :
    ∃ δ > 0, ∀ z, 0 < |z - x₀| → |z - x₀| < δ → f z < 0 := by
  have hmax := isStrictLocalMax_of_deriv_deriv_neg hf2 hf1 hc
  simp only [IsStrictLocalMax, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨δ, hδ, hmax⟩ := hmax
  refine ⟨δ, hδ, fun z hz0 hzδ => ?_⟩
  have hne : z ≠ x₀ := fun heq => by simp [heq] at hz0
  have hlt := hmax (by rwa [Real.dist_eq]) (by simpa using hne)
  simpa [hf0] using hlt
