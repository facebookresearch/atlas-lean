/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmega
public import MathlibExt.NumberTheory.KFull
public import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
public import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmegaZetaFourthMomentLeUniform
public import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmegaAsymptotic

/-!
# Venkatasubbareddy–Sankaranarayanan, `2^{ω(n)}` on squareful integers — wishlist

The two statement-only records are the Vinogradov–Korobov estimates quoted in Lemmas 5 and 6 of
Venkatasubbareddy and Sankaranarayanan, INTEGERS 24 (2024), Article A110. The uniform
fourth-moment estimate (Lemma 4) and the squareful asymptotic (Theorem 1) are proved and
re-exported. This module also re-exports the
factorizations of `F(s) = ∑_{n squareful} 2^{ω(n)} n^{-s}` through zeta products
(Lemmas 1 and 2), with squareful expressed as `Nat.IsKFull 2`, and the Lindelöf bound for `ζ`
under the Riemann hypothesis (the bound for `ζ` in Lemma 8). The bound for `1/ζ` under the
Riemann hypothesis in Lemma 8, `MetaMathlibExt.inv_zeta_le_rpow_of_riemannHypothesis`, is proved
in `MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis`. A positive integer `n` is
squareful when `p ∣ n` implies `p^2 ∣ n` for every prime `p`; `n = 1` is squareful. The
paper's Lemma 7 (`N(T) ≪ T log T`) is implied by
`MetaMathlibExt.bellotti_wong_zero_count_bound`.

Proved targets (`zeta_fourth_moment_le_uniform`, `squareful_two_pow_omega_sum_asymptotic`) are
re-exported via the module header above.
-/

open Complex

namespace MetaMathlibExt

@[expose] public section

/-- **Vinogradov–Korobov bound for $1/\zeta$.** Write $s = \sigma + it$ and
$g(T) = (\log T)^{2/3} (\log \log T)^{1/3}$. There are real constants $C > 0$, $K$ and
$T_0 \ge 3$ such that for every real $T$ and every complex $s$ with $T_0 < t \le T$ and
$\sigma \ge 1 - C / g(T)$, we have $\zeta(s) \ne 0$ and $|1/\zeta(s)| \le K g(T)$.

Source: Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the
Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24
(2024), Article A110, Lemma 5 (`integers-2024-A110-lem-5`). -/
public theorem_wanted inv_zeta_le_vinogradov_korobov :
    ∃ C K T₀ : ℝ, 0 < C ∧ 3 ≤ T₀ ∧ ∀ T : ℝ, ∀ s : ℂ, T₀ < s.im → s.im ≤ T →
      1 - C / (Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)) ≤ s.re →
        riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤
          K * Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)

/-- **Vinogradov–Korobov zero-free region.** There are real constants $C > 0$ and $t_0 \ge 3$
such that $\zeta(\sigma + it) \ne 0$ for all real $\sigma$ and $t$ with $|t| \ge t_0$ and
$\sigma \ge 1 - C / \bigl((\log |t|)^{2/3} (\log \log |t|)^{1/3}\bigr)$.

Source: Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the
Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24
(2024), Article A110, Lemma 6 (`integers-2024-A110-lem-6`). -/
public theorem_wanted zeta_ne_zero_vinogradov_korobov :
    ∃ C t₀ : ℝ, 0 < C ∧ 3 ≤ t₀ ∧ ∀ s : ℂ, t₀ ≤ |s.im| →
      1 - C / (Real.log |s.im| ^ ((2 : ℝ) / 3) *
          Real.log (Real.log |s.im|) ^ ((1 : ℝ) / 3)) ≤ s.re →
        riemannZeta s ≠ 0

end

end MetaMathlibExt
