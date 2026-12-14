# Convergence properties of the M-estimation auxiliary optimization

Assume [Assumption 1(a) and Assumption 2](m-estimation-moreau-summary-assumptions.md). Lemma A.5 uses a random scalar objective $\mathcal R_n(\alpha,\tau_g,\beta,\tau_h;g,h,z,x_0)$ whose definition is referenced earlier in Appendix A. For $\mathcal A\subseteq[0,\infty)$, it writes

$$
\phi_{\mathcal A}:=\inf_{\substack{\alpha\in\mathcal A\\\tau_g>0}}
\sup_{\substack{0\le\beta\le K_\beta\\\tau_h>0}}
\mathcal R_n(\alpha,\tau_g,\beta,\tau_h;g,h,z,x_0),
$$

where $K_\beta>0$ is a constant and the Gaussian vectors and data are those of the [normalized comparison problems](m-estimation-normalized-comparison-problems.md). Let $\mathcal D$ and $\bar\phi_{\mathcal A}$ be the [deterministic scalar comparison objective and cost](m-estimation-scalar-comparison-programs.md).

(a) For every $(\alpha,\tau_g,\beta,\tau_h)$ with $\alpha,\beta\ge0$ and $\tau_g,\tau_h>0$,

$$
\mathcal R_n(\alpha,\tau_g,\beta,\tau_h)\xrightarrow{\mathbb P}\mathcal D(\alpha,\tau_g,\beta,\tau_h).
$$

The function $\mathcal D$ is convex in $(\alpha,\tau_g)$ and concave in $(\beta,\tau_h)$.

(b) Assume $\alpha_*\ge0$ is the unique minimizing radius of the deterministic program with $\mathcal A=[0,\infty)$. For $\varepsilon>0$, define $\mathcal S_\varepsilon:=\{\alpha\in[0,\infty):|\alpha-\alpha_*|<\varepsilon\}$. For every sufficiently large constant $K_\alpha>\alpha_*$ and $K_\beta>0$, and every $\eta>0$, the source states, with probability approaching one as $n\to\infty$,

$$
\phi_{[0,K_\alpha]}<\bar\phi_{[0,\infty)}+\eta,
$$

$$
\phi_{[0,K_\alpha]\setminus\mathcal S_\varepsilon}
\ge\bar\phi_{[0,\infty)\setminus\mathcal S_\varepsilon}-\eta,
$$

and the strict deterministic separation

$$
\bar\phi_{[0,\infty)\setminus\mathcal S_\varepsilon}>
\bar\phi_{[0,\infty)}.
$$

The random lower bound is $\ge$, rather than $>$. These are one-sided random cost bounds. The hypotheses allow $\alpha_*=0$ and the definition of $\phi_{\mathcal A}$ allows $\mathcal A=\varnothing$.

## Depends on

- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md): Assumptions 1(a) and 2.
- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md): $g,h,z,x_0$ and auxiliary setting.
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md): $\mathcal D$, deterministic costs, and minimizing radius.

## Proof depends on

- Appendix A, Convergence properties of the (AO), proof of Lemma A.5.
- Appendix B, source steps supporting Lemma A.5 and the summary-functional assumptions.

## Expansion

Retain the definition and centering of $\mathcal R_n$ referenced by Lemma A.5, including its zero-parameter values. Retain the proofs in the rest of Appendix A and Appendix B, the definitions needed by Assumption 2, and the extended-real and empty-set cost conventions. The unrestricted upper bound in (b) alone does not assert two-sided convergence of optimal costs. Keep the source's actual inequalities when assembling the hypotheses of the CGMT transfer lemma.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, Lemma A.5 (a) and (b)(i)–(iii). Numbering follows the arXiv copy 1601.06233, v1.
