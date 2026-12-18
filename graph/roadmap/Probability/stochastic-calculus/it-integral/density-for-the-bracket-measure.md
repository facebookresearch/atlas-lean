# Density of elementary integrands for the bracket measure

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space satisfying the usual conditions: the filtration is right-continuous, the space is complete and $\mathcal F_0$ contains all null sets. Let $M$ be a real continuous martingale with $\sup_{t\ge0}\mathbb E[M_t^2]<\infty$. Write $A=\langle M\rangle$ for its continuous increasing quadratic variation starting at zero. The measure $\mu_M$ on time and sample points integrates a nonnegative measurable function $f$ by

$$
\int f\,d\mu_M=\mathbb E\int_{(0,\infty)} f(t,\omega)\,dA_t(\omega).
$$

Let $L^2(M)$ consist of real progressive processes $H$ with $\int H^2\,d\mu_M<\infty$, identifying processes equal $\mu_M$-almost everywhere. Progressiveness means that the restriction to $[0,t]\times\Omega$ is measurable for $\mathcal B([0,t])\otimes\mathcal F_t$ at each $t$.

The [elementary integrands](elementary-integrand.md) form a dense vector subspace of $L^2(M)$. Thus for every such $H$ there are finite step processes $H^{(n)}$ with bounded coefficients measurable at the left endpoints of their deterministic intervals $(s,t]$ such that

$$
\lim_{n\to\infty}\mathbb E\int_{(0,\infty)} |H^{(n)}_s-H_s|^2\,dA_s=0.
$$

## Depends on

- [Filtrations, progressive processes and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Elementary integrand](elementary-integrand.md)
- [The space of $L^p$ functions](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Orthogonal complement in a Hilbert space](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): take $p=2$ for the bracket measure on the progressive $\sigma$-algebra.
- [A complete subspace has an orthogonal projection](../../../Analysis/hilbert-spaces/of-complete-space.md): use the closure of the elementary integrands in $L^2(M)$.
- [A continuous local martingale of finite variation is constant](../../martingales/quadratic-variation-of-continuous-local-martingales/finite-variation-local-martingale-is-constant.md)

## Sources

- A. Etheridge, [*Continuous martingales and stochastic calculus*](https://www.stats.ox.ac.uk/~etheridg/ctsmartingales.pdf#page=48), Oxford lecture notes, 11 March 2018, §4, Definitions 4.1 and 4.3, pp. 23–24; §6, p. 36, for the filtration convention; §7.1, (33), Definition 7.3 and Proposition 7.4, pp. 48–50.
