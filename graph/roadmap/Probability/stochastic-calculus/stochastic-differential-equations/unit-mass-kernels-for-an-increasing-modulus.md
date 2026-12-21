# Unit-mass kernels for an increasing diffusion modulus

Let $h:[0,\infty)\to[0,\infty)$ be strictly increasing, with $h(0)=0$ and $\int_{(0,\varepsilon]}h(u)^{-2}\,du=\infty$ for every $\varepsilon>0$. Integrals are Lebesgue integrals.

There are numbers $1=a_0>a_1>\cdots>0$ tending to zero and continuous functions $q_n:\mathbb R\to[0,\infty)$ for $n\ge1$ such that

$$
\int_{a_n}^{a_{n-1}}h(u)^{-2}\,du=n,\qquad
\int_{a_n}^{a_{n-1}}q_n(u)\,du=1.
$$

The support of $q_n$ is contained in $(a_n,a_{n-1})$ and

$$
q_n(u)\le\frac{2}{n h(u)^2}\qquad(a_n<u<a_{n-1}).
$$

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

None.

## Expansion

Separate the choice of intervals with prescribed integral from the construction of continuous densities with support strictly inside them. Treat increasing moduli without imposing continuity away from zero.

## Sources

- N. Ikeda and S. Watanabe, [*A comparison theorem for solutions of stochastic differential equations and its applications*](https://ocu-omu.repo.nii.ac.jp/record/2008526/files/111F0000002-01403-14.pdf#page=2), Osaka J. Math. 14 (1977), 619–633, proof of Theorem 1.1, pp. 619–621, conditions (1.1)–(1.2) and the choice of the continuous functions on p. 621.
- Z. Fu and Z. Li, [*Stochastic equations of non-negative processes with jumps*](https://doi.org/10.1016/j.spa.2009.11.005), Stochastic Processes and their Applications 120 (2010), 306–330. In the [author manuscript](https://arxiv.org/pdf/0802.0933v1), see condition (3.b) and the construction preceding (3.4) in the proof of Theorem 3.2, p. 13.
