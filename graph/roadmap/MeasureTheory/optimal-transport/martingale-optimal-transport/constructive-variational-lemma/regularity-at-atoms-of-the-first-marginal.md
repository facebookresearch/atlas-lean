# Regularity at atoms of the first marginal

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$, and let $(\pi_t)_{t\in\mathbb R}$ be the family of probability measures given by equation (B.4). Fix the associated set $S$ of regular points.

Let $x\in S$ satisfy $\mu(\{x\})>0$, let $B$ be any rational semiopen interval, and let $N_n=[x-\varepsilon_n,x+\varepsilon_n]$, where $\varepsilon_n>0$ and $\varepsilon_n\downarrow0$. Then $\mu(N_n)\downarrow\mu(\{x\})>0$, and

$$
0\leq
\frac{1}{\mu(N_n)}
\int_{N_n}|\pi_t(B)-\pi_x(B)|\,d\mu(t)
\leq
2\,\frac{\mu(N_n)-\mu(\{x\})}{\mu(N_n)}
\longrightarrow0.
$$

## Depends on

- [Quantile formula for conditional laws](quantile-formula-for-conditional-laws.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Proof depends on

- The atomic case of the proof of Lemma B.2: continuity of $\mu$ on the decreasing neighborhoods $N_n$; vanishing of the integrand at $x$; and the bound $|\pi_t(B)-\pi_x(B)|\leq2$ away from $x$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, proof of Lemma B.2, atomic case.
