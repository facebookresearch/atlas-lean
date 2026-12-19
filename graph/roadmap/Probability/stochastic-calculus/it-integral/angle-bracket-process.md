# Angle bracket process of a square-integrable martingale

Let $(\Omega, \mathcal A, P)$ be a [probability space](../../foundations/probability-measures/is-probability-measure.md) with a [filtration](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t \ge 0}$, and let $M = (M_t)_{t \ge 0}$ be a real-valued [martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md) with respect to $(\mathcal F_t)$ and $P$ whose paths $t \mapsto M_t(\omega)$ are right-continuous, with [expectation](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $E[M_t^2] < \infty$ for every $t \ge 0$. An angle bracket process of $M$ is a real-valued process $\langle M\rangle = (\langle M\rangle_t)_{t \ge 0}$ such that

1. each $\langle M\rangle_t$ is $\mathcal F_t$-measurable;
2. each path $t \mapsto \langle M\rangle_t(\omega)$ is continuous and non-decreasing, with $\langle M\rangle_0(\omega) = 0$; and
3. $(M_t^2 - \langle M\rangle_t)_{t \ge 0}$ is a martingale with respect to $(\mathcal F_t)$ and $P$.

## Remarks

The source's claims beyond the statement above. The source states that every continuous square-integrable martingale has an angle bracket process, deferring the proof to Section 4.3, and that a Brownian motion $B$ has the angle bracket process $\langle B\rangle_t = t$ (Section 3.2, p. 34).

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Sources

- A. Eberle, *Introduction to Stochastic Analysis*, lecture notes, University of Bonn, version of July 14, 2025, <https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay> (file `IntroStochAnalysis2025.pdf`), Section 3.2, Assumption A and the name "angle bracket process" in Theorem 3.7 (p. 34).
