# Lévy's characterization of multidimensional Brownian motion

Let $d\ge1$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space.
Suppose $M=(M^1,\ldots,M^d)$ is an adapted $\mathbb R^d$-valued process with $M_0=0$ almost surely.
Let its coordinates be continuous local martingales for this filtration. Assume that almost surely,
for all $t\ge0$ and all $1\le j,k\le d$,

$$
\langle M^j,M^k\rangle_t=\delta_{jk}t,
$$

where $\delta_{jk}$ is $1$ for $j=k$ and $0$ otherwise. The bracket condition means that each process
$(M^j_t M^k_t-\delta_{jk}t)_{t\ge0}$ is a local martingale. Here localization means stopping along a
sequence of stopping times increasing to infinity almost surely so that the stopped processes are
martingales.

Then $M$ is a standard $d$-dimensional $(\mathcal F_t)$-[Brownian motion](multidimensional-brownian-motion.md).
The coordinates are independent real Brownian motions. For each $0\le s\le t$, the increment $M_t-M_s$
is independent of $\mathcal F_s$ and has distribution $\mathcal N(0,(t-s)I_d)$, with $I_d$ the identity
matrix. At $s=t$ this is the point mass at zero.

## Remarks

The source's claims beyond the statement above.

- For $d=1$ with both $M$ and $(M_t^2-t)_{t\ge0}$ true martingales, see [the scalar martingale version](../../it-s-formula/is-brownian-real-of-martingale-sq-sub.md) (Pitman and Yor, §5.1, pp. 21–22).

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation and covariation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md), for the compensated-product characterization of the bracket.
- [Multidimensional Brownian motion](multidimensional-brownian-motion.md), for the filtered definition.
- [Standard Brownian motion in dimension $d$](d-dimensional-brownian-motion.md), for independence of the coordinate processes.
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

- [Preservation of martingales under the usual augmentation](../../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md), item 1, for the stopped coordinates and stopped compensated products on each finite horizon.
- [Conditional characteristic function of increments under the identity bracket condition](conditional-characteristic-function-identity-bracket.md), for the augmented filtration.
- [Independence within and across rows of a doubly indexed family](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-uncurry.md), for the array of scalar increments on a common time grid.
- [Measurable functions of disjoint blocks preserve mutual independence](../../../foundations/independence-and-zero-one-laws/i-indep-fun-block-functions.md), for indicators of coordinate events on finite time grids.
- [Independent π-systems generate independent σ-algebras](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md), for the coordinate σ-fields.

## Sources

- W. Whitt, [*Proofs of the martingale FCLT*](https://arxiv.org/pdf/0712.1929v2), Probability Surveys 4 (2007), §5.1, p. 293, Theorem 5.2 and the paragraph preceding it, with $C=I_d$.
- J. Pitman and M. Yor, [*A guide to Brownian motion and related stochastic processes*](https://arxiv.org/pdf/1802.09679v1), survey (2018), §1.2, pp. 4–5 (independent coordinates), §5.1, pp. 21–22 (filtration and true martingales), §5.3, pp. 24–26 (localization and brackets), and §5.6.3, p. 35, the statement at (69) with $A_t=t$ (local martingales for the given filtration).
- D. Chua, [*Part III — Stochastic Calculus and Applications*](https://dec41.user.srcf.net/notes/III_L/stochastic_calculus_and_applications.pdf), notes on R. Bauerschmidt's lectures, Lent 2018, §3.6, pp. 35–36 (theorem and proof under the usual conditions of §2.2, p. 11).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), <https://link.springer.com/book/10.1007/978-3-662-06400-9>, Lévy's characterization (statement and proof) (not read; unverified).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Section 3.3 (statement and proof) (not read; unverified).
