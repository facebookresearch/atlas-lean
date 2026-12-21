# Bounding the primary optimization of a regularized M-estimator

Restricting the error vector to a ball and the dual variable to a ball does not change the regularized M-estimator's error problem asymptotically, so the error problem can be studied through a convex–concave min–max problem over balls in $w$ and $u$, in which the Gaussian design enters bilinearly.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md), with the error problem $M(w)$, the minimizers $\hat{w}$ and $\hat{w}^B$, the balls $S_w$ and $S_u$ and the problems of [the primary and auxiliary optimizations of the M-estimator](m-estimator-primary-and-auxiliary-optimizations.md).

**Lemma (Boundedness of the error and of the dual variable; Thrampoulidis, Lemmas B.1.1 and B.1.2).**

1. (Bounded error.) Let $\alpha_* \ge 0$ and $\zeta > 0$, and take $K_\alpha := \alpha_* + \zeta$. If $\|\hat{w}^B\|_2 \xrightarrow{P} \alpha_*$ for every choice of the minimizer $\hat{w}^B$ of $M$ over $S_w$, then $\|\hat{w}\|_2 \xrightarrow{P} \alpha_*$ for every choice of the minimizer $\hat{w}$ of $M$.
2. (Lagrange form.) For every $K_\alpha > 0$, the minimization of $M$ over $S_w$ and the Lagrange-form min-max problem have the same minimizers $w$, since the maximum over $u \in \mathbb{R}^m$ is $+\infty$ unless $v = z - \sqrt{n} A w$.
3. (Bounded dual variable.) If Assumption 1(b) holds, then there is a constant $K_\beta > 0$ such that, with probability tending to $1$ as $n \to \infty$, the bounded Lagrange-form problem, with $u \in S_u$, is equivalent to the minimization of $M$ over $S_w$: it has the same optimal value and the same minimizers $w$.
4. (Fenchel form.) The bounded Lagrange-form problem and the primary optimization are the same problem, since $f(x) = \sup_s\{s^\top x - f^*(s)\}$ for the proper continuous convex function $f$.

## Depends on

- [Regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md): the model and Assumption 1(b)
- [Primary and auxiliary optimizations for a regularized M-estimator](m-estimator-primary-and-auxiliary-optimizations.md): $M$, $\hat{w}$, $\hat{w}^B$, $S_w$, $S_u$, the Lagrange form and the primary optimization

## Proof depends on

- [Largest singular value of a standard Gaussian matrix](../../../Probability/high-dimensional-probability/measure-real-sigma-max-ge-le.md): part 3, the operator norm of $\sqrt{n} A$ is at most a constant times $\sqrt{n}$ with high probability
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md): part 4, $f$ equals its Fenchel biconjugate

## Proof sketch

For part 1, if a minimizer $\hat{w}$ of $M$ left the annulus $\alpha_* - \varepsilon \le \|w\|_2 \le \alpha_* + \varepsilon$ with $\alpha_* + \varepsilon < K_\alpha$ while $\hat{w}^B$ stays in it, a point of the segment from $\hat{w}^B$ to $\hat{w}$ inside $S_w$ but outside the annulus would also minimize $M$ over $S_w$, by convexity of $M$, contradicting the convergence of $\|\hat{w}^B\|_2$. For part 3, a saddle point $(w_*, v_*, u_*)$ of the Lagrange form has $u_* \in \frac{1}{\sqrt{n}}\partial\mathcal{L}(v_*)$ and $v_* = z - \sqrt{n} A w_*$. Either $\partial\mathcal{L}$ is bounded, or $\|z\|_2 \le C\sqrt{m}$ and the operator norm of $A$ is bounded with high probability, so $\|v_*\|_2 \le C'\sqrt{n}$ and the normalization of $\mathcal{L}$ bounds $\|u_*\|_2$, with $K_\beta$ larger than that bound.

## Sources

- C. Thrampoulidis, *Recovering Structured Signals in High Dimensions via Non-Smooth Convex Optimization: Precise Performance Analysis*, Ph.D. thesis, California Institute of Technology, 2016 (defended May 17, 2016), [doi:10.7907/Z998850V](https://doi.org/10.7907/Z998850V), <https://thesis.caltech.edu/9836/07/main.pdf>: Appendix B.1, eqs. (B.2)–(B.3) and Lemma B.1.1 (p. 190), eqs. (B.4)–(B.6) and Lemma B.1.2 (pp. 190–191), and their proofs in Appendix B.2 (p. 196). Lemma B.1.1 (p. 190) speaks of optimal solutions; its proof (p. 196) uses every minimizer of the bounded problem. Lemma B.1.2's "equivalent" (p. 191) is read as the same optimal value and the same minimizers w, which follows from the bound on the optimal dual variable in its proof (p. 196) once K_β exceeds it.
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-estimators in High-dimensions", [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), cited in the thesis as [TAH16]: the same lemmas as Lemmas A.1 and A.2 (pp. 39–40), with their proofs in §B.3–B.4 (p. 44). A revised version appeared in *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720); it was not read, and nothing here rests on it.
