# Bounded dual reformulation for regularized M-estimation

Use the [normalized comparison problems](m-estimation-normalized-comparison-problems.md) with $K_\alpha=\alpha_*+\zeta$, where $\alpha_*\ge0$ is the finite radius of the [scalar comparison program](m-estimation-scalar-comparison-programs.md) and $\zeta>0$ is constant. Assume the [bounded-noise-or-bounded-subgradient condition](m-estimation-moreau-summary-assumptions.md).

Then there exists a sufficiently large constant $K_\beta>0$ such that the bounded dual optimization

$$
\min_{\substack{w\in\mathcal S_w\\v\in\mathbb R^m}}\max_{u\in\mathcal S_u}
\left\{\frac{-u^T(\sqrt nA)w+u^Tz-u^Tv}{\sqrt n}
+\frac{\mathcal L(v)+\lambda f(x_0+\sqrt nw)}{n}\right\}
$$

is equivalent to $\min_{w\in\mathcal S_w}J_n(w)$ with probability approaching one as $n\to\infty$. Here $\mathcal S_w=\{w:\|w\|_2\le K_\alpha\}$ and $\mathcal S_u=\{u:\|u\|_2\le K_\beta\}$.

## Depends on

- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md): bounded-noise-or-bounded-subgradient condition.
- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md): bounded primary and bounded dual problems.
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md): $\alpha_*$.

## Proof depends on

- Appendix A, Identifying the (PO), Lagrange-dual reformulation and proof of Lemma A.2.

## Expansion

Supply the proof of Lemma A.2, including the dual-variable bound under Assumption 1(b), and the meaning of the equivalence of the two optimizations. Resolve the residual scaling in the preceding equality-constrained formulation as identified on the normalized comparison-problems page.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, Identifying the (PO), Lemma A.2. Numbering follows the arXiv copy 1601.06233, v1.
