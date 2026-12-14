# Boundedness reduction for the M-estimation error

Use $J_n$ from the [normalized comparison problems](m-estimation-normalized-comparison-problems.md). Fix the finite minimizing radius $\alpha_*\ge0$ of the [deterministic scalar comparison program](m-estimation-scalar-comparison-programs.md), and a constant $\zeta>0$. Put $K_\alpha=\alpha_*+\zeta$.

Let $\hat w$ be an optimal solution of $\min_{w\in\mathbb R^n}J_n(w)$ and $\hat w^B$ an optimal solution of $\min_{\|w\|_2\le K_\alpha}J_n(w)$. Lemma A.1 states the implication

$$
\|\hat w^B\|_2\xrightarrow{\mathbb P}\alpha_*
\quad\Longrightarrow\quad
\|\hat w\|_2\xrightarrow{\mathbb P}\alpha_*.
$$

Optimal solutions are assumed as in the source statement; this lemma does not assert their existence. The case $\alpha_*=0$ is included, with $K_\alpha=\zeta>0$.

## Depends on

- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md): $J_n$ and the bounded and unbounded primary minimizations.
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md): minimizing radius $\alpha_*$.

## Proof depends on

- Appendix A, Boundedness of the Error, proof of Lemma A.1.

## Expansion

Retain the proof of Lemma A.1 from Appendix A. The implication is conditional on the bounded minimizer's norm convergence; it does not establish that convergence.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, Boundedness of the Error, Lemma A.1. Numbering follows the arXiv copy 1601.06233, v1.
