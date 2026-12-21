/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import WantedExt.NumberTheory.GcdSumMomentsWanted

/-!
# Mean square of the error term for moments of the gcd-sum function

Statements from Isao Kiuchi and Yuki Tsuruta, *Mean Square Estimates for GCD-Sum Functions*,
INTEGERS 25 (2025), Article A53. With `A(n) = (1/n) ∑_{m=1}^n gcd(m, n)` (`gcdSumMean`), the
paper writes `∑_{n ≤ x} A(n)^k = x Q_{2^k - 1}(log x) + E_k(x)` (Zhang and Zhai) and studies
`I_k(T) = ∫_1^T E_k(u)^2 du` and `J_k(T) = ∫_1^T E_k(u) du` under the Riemann Hypothesis.

The statements below assert the existence of a real polynomial `P` for which the error term
`E(u) = ∑_{n ≤ u} A(n)^k - u P(log u)` satisfies the bound. Either bound forces
`E(u) = o(u)` on average, so such a `P` is unique and is the paper's `Q_{2^k - 1}`; the existential
form loses nothing. The paper's range `η_k ≤ (1/2^{k+1}) log log T - 1` is equivalent to its
condition `T ≥ exp(exp(2^{k+1}(η_k + 1)))`; for a fixed `η_k` both hold for all large `T`, so they
are absorbed into the threshold `T₀`.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

/-- **Mean square of the error term for gcd-sum moments under RH.** Let
$A(n) = \frac{1}{n} \sum_{m=1}^{n} \gcd(m, n)$ be the mean gcd-sum function. Assume the Riemann
Hypothesis and let $k \ge 2$ be an integer. Then there is a real polynomial $P$ with the following
property. Write $E(u) = \sum_{1 \le n \le u} A(n)^k - u P(\log u)$ for real $u$. For every real
$\eta$ with $\frac{1}{2^k}\left(4^k - 3^k - \binom{2^k}{2}\right) + \frac{1}{2^{k+1}} + 1 \le \eta$
there are real constants $C$ and $T_0$ such that for all real $T \ge T_0$,
$$\int_1^T E(u)^2 \, du \le C \, T^{2 - 1/2^k} \exp\left(\frac{2 \eta \log T}{\log \log T}\right).$$

As of 7 December 2026, this statement is not proved here. Its hypothesis, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here).

Source: Isao Kiuchi and Yuki Tsuruta, *Mean Square Estimates for GCD-Sum Functions*, INTEGERS 25
(2025), Article A53, Theorem 1 (`integers-2025-A53-thm-1`); L. Alpöge, Lean library of 20 November
2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem_wanted gcdSumMean_pow_error_sq_integral_le (hRH : RiemannHypothesis) (k : ℕ)
    (hk : 2 ≤ k) :
    ∃ P : ℝ[X], ∀ η : ℝ,
      ((4 : ℝ) ^ k - 3 ^ k - ((2 ^ k).choose 2 : ℕ)) / 2 ^ k + 1 / 2 ^ (k + 1) + 1 ≤ η →
      ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ∫ u in (1 : ℝ)..T,
            (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gcdSumMean n ^ k - u * P.eval (Real.log u)) ^ 2 ≤
          C * T ^ (2 - 1 / (2 : ℝ) ^ k) *
            Real.exp (2 * η * Real.log T / Real.log (Real.log T))

/-- **Integral of the error term for gcd-sum moments under RH.** Let
$A(n) = \frac{1}{n} \sum_{m=1}^{n} \gcd(m, n)$ be the mean gcd-sum function. Assume the Riemann
Hypothesis and let $k \ge 2$ be an integer. Then there is a real polynomial $P$ with the following
property. Write $E(u) = \sum_{1 \le n \le u} A(n)^k - u P(\log u)$ for real $u$. For every real
$\eta$ with $\frac{1}{2^k}\left(4^k - 3^k - \binom{2^k}{2}\right) + \frac{1}{2^{k+1}} + 1 \le \eta$
there are real constants $C$ and $T_0$ such that for all real $T \ge T_0$,
$$\left|\int_1^T E(u) \, du\right| \le C \, T^{3/2 - 1/2^{k+1}}
\exp\left(\frac{\eta \log T}{\log \log T}\right).$$

As of 7 December 2026, this statement is not proved here. Its hypothesis, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here).

Source: Isao Kiuchi and Yuki Tsuruta, *Mean Square Estimates for GCD-Sum Functions*, INTEGERS 25
(2025), Article A53, Corollary 1 (`integers-2025-A53-cor-1`); L. Alpöge, Lean library of 20 November
2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem_wanted gcdSumMean_pow_error_integral_le (hRH : RiemannHypothesis) (k : ℕ)
    (hk : 2 ≤ k) :
    ∃ P : ℝ[X], ∀ η : ℝ,
      ((4 : ℝ) ^ k - 3 ^ k - ((2 ^ k).choose 2 : ℕ)) / 2 ^ k + 1 / 2 ^ (k + 1) + 1 ≤ η →
      ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        |∫ u in (1 : ℝ)..T,
            (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, gcdSumMean n ^ k - u * P.eval (Real.log u))| ≤
          C * T ^ (3 / 2 - 1 / (2 : ℝ) ^ (k + 1)) *
            Real.exp (η * Real.log T / Real.log (Real.log T))

end

end MetaMathlibExt
