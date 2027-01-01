/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMomentsAuxSmooth
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The symmetric bump for sums over affine images

This file collects an elementary input of Section 9 of [Guth and Maynard, *New large value
estimates for Dirichlet polynomials*][guth2024largevalues]: the symmetric bump
$\beta(x) = \psi(2 - |x|)$ is smooth, takes values in $[0, 1]$, equals $1$ on $[-1, 1]$,
vanishes outside $(-2, 2)$, and its Fourier transform decays faster than any power:
$(1 + |y|)^k |\hat\beta(y)| \le B_k$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-! ### The symmetric bump -/

/-- **The symmetric bump is radially decreasing.** If $|x| \le |y|$ then
$\beta(y) \le \beta(x)$. -/
public theorem symBump_anti {x y : ℝ} (h : |x| ≤ |y|) : symBump y ≤ symBump x :=
  Real.smoothTransition.monotone (by linarith)

/-- **The symmetric bump is even.** For every real $x$, $\beta(-x) = \beta(x)$. -/
public theorem symBump_neg (x : ℝ) : symBump (-x) = symBump x := by
  simp [symBump]

/-- **Continuity of the symmetric bump.** The symmetric bump $\beta(x) = \psi(2 - |x|)$, with $\psi$
the standard smooth transition function, is continuous. -/
public theorem continuous_symBump : Continuous symBump :=
  contDiff_symBump.continuous

/-! ### Decay of Fourier transforms of smooth compactly supported functions -/

private theorem one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ k) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + t ^ k) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg ht k])
  · calc (1 + t) ^ k ≤ (2 * t) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * t ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + t ^ k) := by gcongr; linarith

/-- **Rapid decay of Fourier transforms of bumps.** If $g$ is a smooth complex function
vanishing outside a compact interval, then for every $k \ge 0$ there is $B$ with
$(1 + |y|)^k |\hat g(y)| \le B$ for all real $y$. -/
public theorem exists_fourier_decay_of_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (hab : a ≤ b) (hsupp : ∀ u ∉ Set.Icc a b, g u = 0) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, (1 + |y|) ^ k * ‖𝓕 g y‖ ≤ B := by
  have hts : tsupport g ⊆ Set.Icc a b :=
    closure_minimal (fun _ hx => by_contra fun h => hx (hsupp _ h)) isClosed_Icc
  have hbd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖iteratedDeriv j g u‖ ≤ M := by
    intro j
    have hcs : HasCompactSupport (iteratedDeriv j g) :=
      HasCompactSupport.intro isCompact_Icc fun u hu =>
        iteratedDeriv_eq_zero_of_notMem_tsupport (fun h => hu (hts h)) j
    obtain ⟨M, hM⟩ := (hg.continuous_iteratedDeriv j (by simp)).bounded_above_of_compact_support hcs
    exact ⟨max M 0, le_max_right _ _, fun u => (hM u).trans (le_max_left _ _)⟩
  obtain ⟨M₀, hM₀0, hM₀⟩ := hbd 0
  obtain ⟨Mk, hMk0, hMk⟩ := hbd k
  refine ⟨2 ^ k * (M₀ * (b - a) + Mk * (b - a)), by
    have : 0 ≤ b - a := by linarith
    positivity, fun y => ?_⟩
  have h0 := pow_mul_norm_fourier_le hg hab hts 0 hM₀ y
  have hk := pow_mul_norm_fourier_le hg hab hts k hMk y
  rw [pow_zero, one_mul] at h0
  have hyk : |y| ^ k * ‖𝓕 g y‖ ≤ (2 * π * |y|) ^ k * ‖𝓕 g y‖ := by
    gcongr
    exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [Real.two_le_pi])
  calc (1 + |y|) ^ k * ‖𝓕 g y‖ ≤ 2 ^ k * (1 + |y| ^ k) * ‖𝓕 g y‖ := by
        gcongr; exact one_add_pow_le _ (abs_nonneg _) k
    _ = 2 ^ k * (‖𝓕 g y‖ + |y| ^ k * ‖𝓕 g y‖) := by ring
    _ ≤ 2 ^ k * (M₀ * (b - a) + Mk * (b - a)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Rapid decay of the Fourier transform of the symmetric bump.** For every $k \ge 0$ there is
$B$ with $(1 + |y|)^k |\hat\beta(y)| \le B$ for all real $y$. -/
public theorem exists_fourier_symBump_decay (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, (1 + |y|) ^ k * ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) y‖ ≤ B :=
  exists_fourier_decay_of_contDiff (ofRealCLM.contDiff.comp contDiff_symBump)
    (by norm_num : (-2 : ℝ) ≤ 2)
    (fun u hu => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      have : 2 ≤ |u| := by
        rcases hu with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [symBump_eq_zero this]) k

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
