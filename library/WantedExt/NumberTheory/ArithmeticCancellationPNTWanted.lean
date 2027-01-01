/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.NumberTheory.ArithmeticCancellationFactor

/-!
# Prime-number-theorem asymptotic for the cancellation factor Φ_n

The asymptotic of $\frac{1}{n} \log \Phi_n$ for the arithmetic cancellation factor $\Phi_n$ of
`MathlibExt.NumberTheory.ArithmeticCancellationFactor`, registered as a `theorem_wanted`.

* `tendsto_log_arithmeticCancellationFactor_div_atTop`: under the hypotheses of the definition of
  $\Phi_n$ (`arithmeticCancellationFactor`), $\frac{1}{n} \log \Phi_n$ tends to
  $\int_0^1 \phi(x)\, d\psi(x) - \int_0^{1/m_3} \phi(x)\, x^{-2}\, dx$, where $\psi$ is the
  digamma function.
-/

public section

set_option autoImplicit false

namespace MathlibExt.NumberTheory.ArithmeticCancellationFactorWanted

/-- **Prime-number-theorem asymptotic for the cancellation factor $\Phi_n$.** Let $m_0 > 0$,
$m_3 \ge 1$, and let $\phi : \mathbb{R} \to \mathbb{Z}_{\ge 0}$ be a $1$-periodic,
right-continuous step function with finitely many jump discontinuities in $[0, 1)$ that vanishes
on $[0, \delta)$ for some $\delta > 0$. Then the arithmetic cancellation factor
$\Phi_n = \prod_{\sqrt{m_0 n} < p \le m_3 n} p^{\phi(n/p)}$ satisfies
$\lim_{n \to \infty} \frac{\log \Phi_n}{n} =
\int_0^1 \phi(x)\, d\psi(x) - \int_0^{1/m_3} \phi(x)\, \frac{dx}{x^2}$, where
$\psi(x) = \Gamma'(x) / \Gamma(x)$ is the digamma function (so $d\psi(x) = \psi'(x)\,dx$).

The sequence is indexed by $n + 1$, so that its index is positive, as the definition of $\Phi_n$
requires; this indexing is introduced here.

Source: as stated on the repository page
`graph/roadmap/NumberTheory/zeta-l-functions/riemann-zeta/irrationality-of-zeta-values/`
`hypergeometric-linear-forms/arithmetic-cancellation-pnt-asymptotic.md`,
which credits [W. Zudilin, *Arithmetic of linear forms involving odd zeta values*
(Lemma 11)][zudilin2004arithmetic] (not read; unverified), [M. Hata, *Rational approximations
to $\pi$ and some other numbers* (§2)][hata1993rational] (not read; unverified) and [G. Rhin and
C. Viola, *The group structure for $\zeta(3)$* (§5)][rhin2001group] (not read; unverified). -/
public theorem_wanted tendsto_log_arithmeticCancellationFactor_div_atTop (m₀ m₃ : ℝ)
    (φ : ℝ → ℕ) (hm₀ : 0 < m₀) (hm₃ : 1 ≤ m₃) (hperiodic : Function.Periodic φ 1)
    (hright : ∀ x : ℝ, ContinuousWithinAt φ (Set.Ici x) x)
    (hstep : ∃ k : ℕ, ∃ a : Fin (k + 1) → ℝ,
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last k) = 1 ∧
        ∀ i : Fin k, ∀ x ∈ Set.Ico (a i.castSucc) (a i.succ), φ x = φ (a i.castSucc))
    (hzero : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ico 0 δ, φ x = 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((arithmeticCancellationFactor m₀ m₃ φ (n + 1) hm₀ hm₃ n.succ_pos
        hperiodic hright hstep hzero).1 : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop
      (nhds ((∫ x in (0 : ℝ)..1,
          (φ x : ℝ) * deriv (fun t ↦ deriv Real.Gamma t / Real.Gamma t) x) -
        ∫ x in (0 : ℝ)..(1 / m₃), (φ x : ℝ) / x ^ 2))

end MathlibExt.NumberTheory.ArithmeticCancellationFactorWanted
