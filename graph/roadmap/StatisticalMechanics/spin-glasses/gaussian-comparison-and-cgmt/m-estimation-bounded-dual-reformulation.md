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

- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md)
- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md)
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md)

## Proof depends on

None.

## Expansion

- Prove that an optimal point $(w_*, v_*, u_*)$ of the min-max problem with $u$ unconstrained satisfies $u_* \in \frac{1}{\sqrt n}\,\partial\mathcal L(v_*)$ and $v_* = z - \sqrt n A w_*$ (Thrampoulidis, Abbasi and Hassibi, proof of Lemma A.2).
- Prove that the spectral norm of the Gaussian matrix $A$ is bounded by a constant with probability approaching one as $n \to \infty$ (used without proof in Thrampoulidis, Abbasi and Hassibi, proof of Lemma A.2, citing Vershynin).

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, Identifying the (PO), Lemma A.2. (arXiv:1601.06233v1)
