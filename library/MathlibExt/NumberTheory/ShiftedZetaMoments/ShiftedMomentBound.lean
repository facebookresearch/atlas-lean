/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.ShiftedZetaMoments.Integral
import MathlibExt.NumberTheory.ShiftedZetaMoments.UniformCosts

/-!
# Upper bound for shifted zeta moments under the Riemann hypothesis

The proof uses local zero estimates and a smoothed sum over prime powers. It groups each
prime with its square and controls the resulting Dirichlet polynomials on fourth roots
of unity. The coefficient of the prime variance is one, giving the shift factors through
the logarithmic series of zeta to the right of one.

Source: A. Hamieh, H. Kadiri, G. Martin, N. Ng (eds.), Moments of L-functions Problem List,
arXiv:2405.17800 (2024), Moments of the Riemann zeta function, Problem 5 (N. Ng). UnsolvedMath
record UM-00800158 (`AMR-117-0006`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMomentsAMR117Problem0006Wanted

open Complex

/-- Curran's bound for shifted moments of the Riemann zeta function, conditional on the Riemann
hypothesis: for exponents `β₁, …, βₘ ≥ 0` there are `C, T₀` such that for `T ≥ T₀` and all shifts
with `|αₖ| ≤ T/2`,
`∫_T^{2T} ∏ₖ |ζ(1/2 + i (t + αₖ))|^{2βₖ} dt ≤ C T (log T)^{β₁² + ⋯ + βₘ²}
  ∏_{j < k} |ζ(1 + i (αⱼ - αₖ) + 1/log T)|^{2βⱼβₖ}`. -/
def shiftedMomentBound : Prop :=
  RiemannHypothesis → ∀ (m : ℕ) (β : Fin m → ℝ), (∀ k, 0 ≤ β k) →
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ α : Fin m → ℝ, (∀ k, |α k| ≤ T / 2) →
      ∫ t in T..2 * T, ∏ k, ‖riemannZeta (1 / 2 + ((t + α k : ℝ) : ℂ) * I)‖ ^ (2 * β k) ≤
        C * T * Real.log T ^ (∑ k, β k ^ 2) *
          ∏ j, ∏ k, if j < k then
            ‖riemannZeta (1 + ((α j - α k : ℝ) : ℂ) * I + ((1 / Real.log T : ℝ) : ℂ))‖ ^
              (2 * β j * β k) else 1

/--
**A bound for shifted moments of the zeta function under the Riemann hypothesis, as a statement.**
Assume the Riemann hypothesis. For every natural number $m$ and all real exponents
$\beta_1, \dots, \beta_m \ge 0$ there are real constants $C$ and $T_0$ such that, for every real
$T \ge T_0$ and all real shifts $\alpha_1, \dots, \alpha_m$ with $|\alpha_k| \le T/2$,
$$
\int_T^{2T} \prod_{k=1}^{m} \Bigl|\zeta\Bigl(\frac12 + i (t + \alpha_k)\Bigr)\Bigr|^{2\beta_k} dt
\le C \, T (\log T)^{\beta_1^2 + \dots + \beta_m^2}
\prod_{1 \le j < k \le m}
\Bigl|\zeta\Bigl(1 + i (\alpha_j - \alpha_k) + \frac{1}{\log T}\Bigr)\Bigr|^{2\beta_j\beta_k}.
$$

As of 7 December 2026, this statement is not proved here. Its conclusion follows from Mathlib's
`RiemannHypothesis`, which has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f; these checks are reported by those sources and were not run here), by Theorem 1.1 of
Curran (Mathematika 70 (2024), no. 4, e12268, cited below).

Source: A. Hamieh, H.
Kadiri, G. Martin, N. Ng (eds.), Moments of L-functions Problem List, arXiv:2405.17800 (2024),
Moments of the Riemann zeta function, Problem 5 (N. Ng); resolution: M. J. Curran, Correlations of
the Riemann zeta function, Mathematika 70 (2024), no. 4, e12268, arXiv:2303.10123, Theorem 1.1
(assuming RH, for βₖ ≥ 0 and |αₖ| ≤ T/2, ∫_T^{2T} ∏ₖ |ζ(1/2 + i(t + αₖ))|^{2βₖ} dt ≪_β T (log
T)^{β₁² + ⋯ + βₘ²} ∏_{j<k} |ζ(1 + i(αⱼ - αₖ) + 1/log T)|^{2βⱼβₖ}, T large in terms of β), which §1
presents as removing the ε loss of Chandee's bound in general, https://doi.org/10.1112/mtk.12268; formula
as rendered in arXiv:2303.10123v2 (`\bm` typeset as `\boldsymbol`), Theorem 1.1, (1) and the Remark
after Theorem 1.1, https://arxiv.org/html/2303.10123v2;
L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as
mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at
commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH
Lean proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November
2026), Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann
Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem shiftedMomentBound_holds : shiftedMomentBound := by
  intro rh m β hβ
  obtain ⟨C, _, h⟩ := ShiftedZetaMoments.integral_weight rh hβ
  obtain ⟨E, _, he⟩ := ShiftedZetaMoments.exists_cost_bound β
  obtain ⟨T₀, ht⟩ := Filter.eventually_atTop.1
    (h.and (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)))
  refine ⟨C * E, T₀, ?_⟩
  intro T hT α hα
  obtain ⟨ha, hl⟩ := ht T hT
  refine (ha α hα _ (he α _ hl)).trans_eq ?_
  unfold ShiftedZetaMoments.shiftFactor
  ring

end MathlibExt.NumberTheory.ShiftedZetaMomentsAMR117Problem0006Wanted
