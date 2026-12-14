# CGMT transfer for the regularized M-estimation error

Use the [normalized comparison problems](m-estimation-normalized-comparison-problems.md), and let $\hat w(A)$ be an optimal solution of their unbounded primary minimization. Let $\alpha_*\ge0$ be the finite radius specified by the [scalar comparison program](m-estimation-scalar-comparison-programs.md). Fix $\varepsilon>0$ and put

$$
\mathcal S:=\{w\in\mathbb R^n:|\|w\|_2-\alpha_*|<\varepsilon\}.
$$

Let $\phi(g,h)$ be the vector auxiliary optimal cost and $\phi_{\mathcal S^c}(g,h)$ the cost with the further constraint $w\notin\mathcal S$. Assume that, for every $K_\alpha>\alpha_*$ and every sufficiently large $K_\beta$, there are constants $\bar\phi<\bar\phi_{\mathcal S^c}$ such that, for every $\eta>0$, the two inequalities

$$
\phi(g,h)<\bar\phi+\eta,\qquad
\phi_{\mathcal S^c}(g,h)>\bar\phi_{\mathcal S^c}-\eta
$$

hold with probability approaching one as $n\to\infty$. Lemma A.3 concludes

$$
\lim_{n\to\infty}\mathbb P\bigl(|\|\hat w(A)\|_2-\alpha_*|<\varepsilon\bigr)=1.
$$

The neighborhood inequality is strict; its complement contains the boundary $|\|w\|_2-\alpha_*|=\varepsilon$. The statement includes $\alpha_*=0$.

## Depends on

- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md): primary minimizer and auxiliary costs.
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md): $\alpha_*$.
- [Convex Gaussian Min-Max Theorem (CGMT)](convex-gaussian-min-max-theorem.md): Gaussian comparison setting.

## Proof depends on

- [Boundedness reduction for the M-estimation error](m-estimation-boundedness-reduction.md): bounded-to-unbounded reduction.
- [Bounded dual reformulation for regularized M-estimation](m-estimation-bounded-dual-reformulation.md): admissible dual bound.
- [Convex Gaussian Min-Max Theorem (CGMT)](convex-gaussian-min-max-theorem.md): the source's Theorem 7.1 and Corollary 7.1.
- Appendix A, The CGMT for M-estimators, proof of Lemma A.3.

## Expansion

Retain the proof of Lemma A.3 and its application of Theorem 7.1 and Corollary 7.1. Retain the source's restricted-cost convention if $\mathcal S_w\setminus\mathcal S$ is empty. Establish the two cost bounds and their strict deterministic separation using scalarization and convergence results; neither bound is a two-sided convergence assertion.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, The CGMT for M-estimators, Lemma A.3; source Theorem 7.1 and Corollary 7.1. Numbering follows the arXiv copy 1601.06233, v1.
