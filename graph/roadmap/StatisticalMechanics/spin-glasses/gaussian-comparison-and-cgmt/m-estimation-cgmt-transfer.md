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

hold with probability approaching one as $n\to\infty$. Then

$$
\lim_{n\to\infty}\mathbb P\bigl(|\|\hat w(A)\|_2-\alpha_*|<\varepsilon\bigr)=1.
$$

## Depends on

- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md)
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md)

## Proof depends on

- [Boundedness reduction for the M-estimation error](m-estimation-boundedness-reduction.md)
- [Bounded dual reformulation for regularized M-estimation](m-estimation-bounded-dual-reformulation.md)
- [Convex Gaussian Min-Max Theorem (CGMT)](convex-gaussian-min-max-theorem.md)

## Expansion

- Define the restricted auxiliary cost $\phi_{\mathcal S^c}$ when $\mathcal S_w\setminus\mathcal S$ is empty (Thrampoulidis–Abbasi–Hassibi, Appendix A, The CGMT for M-estimators).

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, The CGMT for M-estimators, Lemma A.3; source Theorem 7.1 and Corollary 7.1. (arXiv:1601.06233v1)
