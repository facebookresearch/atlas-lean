/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Euler's limit for gamma in the right half-plane

For `Re s > 0` the integral `Γ(s) = ∫₀^∞ e^{-x} x^{s-1} dx` is the limit of
`n! n^s / (s (s + 1) ⋯ (s + n))` as the positive integer `n` tends to infinity, where
`n^s = exp (s log n)` with the real logarithm.

## Main statements

* `Complex.tendsto_eulerLimit_integral_of_re_pos`: Euler's limit for the gamma integral.
-/

public section

open Filter Topology Nat

namespace Complex

/-- **Euler's limit for gamma in the right half-plane.** For $\operatorname{Re} s > 0$, let
$\Gamma(s) = \int_0^\infty e^{-x} x^{s-1} \, dx$. Then

$$\Gamma(s) = \lim_{n \to \infty} \frac{n! \, n^{s}}{s(s+1) \cdots (s+n)},
\qquad n^s = \exp(s \log n).$$

Here $n$ runs through the positive integers, written $n + 1$ for natural numbers $n$, and $\log$
is the real logarithm.

A specialization of Mathlib's `Complex.GammaSeq_tendsto_Gamma` (Euler's limit for every complex
$s$) combined with `Complex.Gamma_eq_integral` (the integral formula for
$\operatorname{Re} s > 0$).

Source: Derived here from the repository page
[Euler’s limit for gamma in the right half-plane](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Analysis/special-functions/gamma-function/euler-gamma-function/euler-limit-for-gamma-in-the-right-half-plane.md),
which credits Dan Romik, *Complex Analysis Lecture Notes*, MAT 205A, revision of May 14, 2020
(§14, Corollary 10, printed p. 43, following Lemmas 6–7, pp. 42–43) (not read; unverified). -/
theorem tendsto_eulerLimit_integral_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ((n + 1)! : ℂ) * exp (s * Real.log ((n : ℝ) + 1)) /
        ∏ j ∈ Finset.range (n + 2), (s + j)) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))) := by
  -- `Complex.GammaSeq s n` is `n ^ s * n! / ∏ j ∈ Finset.range (n + 1), (s + j)`: shift `n` to
  -- `n + 1` in `Complex.GammaSeq_tendsto_Gamma` and rewrite its limit with
  -- `Complex.Gamma_eq_integral`.
  have h := (GammaSeq_tendsto_Gamma s).comp (tendsto_add_atTop_nat 1)
  rw [Gamma_eq_integral hs] at h
  refine h.congr fun n => ?_
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hlog : log ((n + 1 : ℕ) : ℂ) = (Real.log ((n : ℝ) + 1) : ℂ) := by
    rw [ofReal_log (by positivity)]
    push_cast
    rfl
  simp only [Function.comp_apply, GammaSeq, cpow_def_of_ne_zero hn, hlog]
  ring_nf

end Complex
