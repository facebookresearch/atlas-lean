# A bound for shifted moments of the zeta function under the Riemann hypothesis, as a statement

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
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here), by Theorem 1.1 of
Curran (Mathematika 70 (2024), no. 4, e12268, cited below), whose hypothesis reads "Assume the
Riemann hypothesis." Its bound, as rendered in arXiv:2303.10123v2 (`\bm` typeset as `\boldsymbol`),
Theorem 1.1 (for $\beta_{k}\geq 0$ and $|\alpha_{k}|\leq T/2$, with
$M_{\boldsymbol{\alpha},\boldsymbol{\beta}}(T)$ the integral above, as defined in (1)), reads:

$$
M_{\boldsymbol{\alpha},\boldsymbol{\beta}}(T)\ll_{\boldsymbol{\beta}}
T(\log T)^{\beta_{1}^{2}+\cdots+\beta_{m}^{2}}
\prod_{1\leq j\lt k\leq m}|\zeta(1+i(\alpha_{j}-\alpha_{k})+1/\log T)|^{2\beta_{j}\beta_{k}}.
$$

The Remark after it reads: "Throughout this paper we will assume $T$ is sufficiently large in terms
of $\boldsymbol{\beta}$."

## Sources

- A. Hamieh, H. Kadiri, G. Martin, N. Ng (eds.), Moments of L-functions Problem List, arXiv:2405.17800 (2024), Moments of the Riemann zeta function, Problem 5 (N. Ng); resolution: M. J. Curran, Correlations of the Riemann zeta function, Mathematika 70 (2024), no. 4, e12268, arXiv:2303.10123, Theorem 1.1 (assuming RH, for βₖ ≥ 0 and |αₖ| ≤ T/2, ∫\_T^\{2T\} ∏ₖ |ζ(1/2 + i(t + αₖ))|^\{2βₖ\} dt ≪\_β T (log T)^\{β₁² + ⋯ + βₘ²\} ∏\_\{j< k\} |ζ(1 + i(αⱼ - αₖ) + 1/log T)|^\{2βⱼβₖ\}, T large in terms of β), which §1 presents as removing the ε loss of Chandee's bound in general (Chandee's bounds are 'sharp up to a $(\log T)^{\varepsilon}$ loss', Ng, Shen and Wong 'removed the $(\log T)^{\varepsilon}$ loss in the special case where $\boldsymbol{\beta}=(\beta,\beta)$', and the paper extends their work 'to arbitrary $\boldsymbol{\alpha}$ and $\boldsymbol{\beta}$', quoted as rendered in arXiv:2303.10123v2, §1, `\bm` typeset as `\boldsymbol`); the problem list (arXiv:2405.17800v1, Problem 5) records 'Michael Curran [25] has solved this problem.', https://doi.org/10.1112/mtk.12268; formula as rendered in arXiv:2303.10123v2 (`\bm` typeset as `\boldsymbol`), Theorem 1.1, (1) and the Remark after Theorem 1.1, https://arxiv.org/html/2303.10123v2; L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026), Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
