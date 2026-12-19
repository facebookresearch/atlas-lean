# Functional limit theorem for vector local martingales

Let $M_n$ be $k$-dimensional càdlàg local martingales, each with its own filtration and starting at zero, and $C$ a real symmetric positive semidefinite $k\times k$ matrix. For a scalar or vector path $u$ write $J_T(u)=\sup_{0<s\le T}|u(s)-u(s-)|$. Suppose either of the following holds:

1. For every $T>0$, $\mathbb E J_T(M_n)\to0$, and the optional covariations $[M_n^i,M_n^j]_t$ converge in distribution to $t C_{ij}$ for every $t>0$ and all $i,j$.
2. The martingales are locally square integrable. For every $T>0$ and all $i,j$, $\mathbb E[J_T(M_n)^2]\to0$ and $\mathbb E J_T(\langle M_n^i,M_n^j\rangle)\to0$. The predictable covariations $\langle M_n^i,M_n^j\rangle_t$ converge in distribution to $t C_{ij}$ for every $t>0$ and all $i,j$.

Then $M_n$ converges in distribution in $D([0,\infty),\mathbb R)^k$ with the product Skorokhod $J_1$ topology to Brownian motion with covariance $tC$ at time $t$.

## Depends on

- [Skorokhod space](../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [Local martingales and localization](../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic covariation of semimartingales](../../../../Probability/stochastic-calculus/it-s-formula/semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Lévy's characterization of multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)

## Expansion

Develop tightness for each covariation criterion separately. Show that subsequential limits are continuous and identify their laws using the limiting covariations. Allow singular covariance matrices.

## Sources

- W. Whitt, [*Proofs of the martingale FCLT*](https://arxiv.org/pdf/0712.1929v1), Probability Surveys 4 (2007), arXiv:0712.1929v1, §2, Theorem 2.1, (1)–(8), pp. 3–4.
