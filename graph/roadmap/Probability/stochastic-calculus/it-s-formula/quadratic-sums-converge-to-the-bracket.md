# Quadratic sums converge to the bracket of a continuous local martingale

Let $M$ be a real continuous local martingale starting at zero on a filtered probability space satisfying the usual conditions (the filtration is complete and right-continuous). Write $\langle M\rangle$ for the continuous adapted nondecreasing process starting at zero for which $M^2-\langle M\rangle$ is a local martingale.

For each finite $T\ge0$ and every sequence of deterministic partitions $\pi_n$ of $[0,T]$ with mesh tending to zero,

$$
\sum_{[u,v]\in\pi_n}(M_v-M_u)^2
  \xrightarrow[n\to\infty]{\mathbb P}\langle M\rangle_T.
$$

The sum runs over consecutive endpoints; the mesh is the largest gap. For $T=0$ the sum and mesh are zero.

## Depends on

- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md): the bracket characterized by the local martingale property.

## Proof depends on

- [Quadratic covariation of semimartingales](semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md): the partition limit $[M,M]$ and its jumps.
- [Stochastic integral against a semimartingale](semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md): the local martingale term in the product formula for $M^2$.
- [A continuous local martingale of finite variation is constant](../../martingales/quadratic-variation-of-continuous-local-martingales/finite-variation-local-martingale-is-constant.md): uniqueness of the continuous compensator.

## Sources

- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), University of Bonn, November 1, 2019, §6.3, Corollary 6.19, (6.37), p. 121 (partition limit), Theorem 6.23, p. 123 and Corollary 6.25(1), p. 124 (identification for continuous martingales, with both arguments equal to $M$).
