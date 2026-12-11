# Fristedt–Spitzer formula for the supremum at an independent exponential time

At an independent exponential time $\mathbf{e}_q$, the supremum of a real Lévy process and minus its infimum are infinitely divisible, and the characteristic function of the supremum is an explicit exponential of an integral over the laws of the $X_t$.

Let $X = (X_t)_{t \ge 0}$ be a real-valued [Lévy process](levy-process-definition.md), write $\overline{X}_t = \sup_{0 \le s \le t} X_s$ and $\underline{X}_t = \inf_{0 \le s \le t} X_s$, and let $\mathbf{e}_q$ be an exponential random variable of rate $q > 0$, with density $q e^{-qx}$ on $(0, \infty)$, independent of $X$. Then $\overline{X}_{\mathbf{e}_q}$ and $-\underline{X}_{\mathbf{e}_q}$ are [infinitely divisible](../infinitely-divisible-distributions/is-infinitely-divisible.md), and for every $\xi \in \mathbb{R}$ the characteristic function $\Phi_q^+(\xi) = \mathbb{E}[e^{i \xi \overline{X}_{\mathbf{e}_q}}]$ is given by

$$
\Phi_q^+(\xi) = \exp\left(\int_0^\infty t^{-1} e^{-qt}\, \mathbb{E}\bigl[(e^{i \xi X_t} - 1)\mathbf{1}_{\{X_t > 0\}}\bigr]\, dt\right).
$$

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)

## Proof depends on

This node is to be expanded; its proof is the work of the expansion.

## Expansion

A good expansion follows one of the two routes in Bertoin, Chapter VI:

1. **Discrete skeleton:** [Spitzer's combinatorial identity for random-walk maxima](../../random-walks/first-passage-and-arcsine-universality/fluctuation-theory-and-sparre-andersen/spitzer-baxter-combinatorial-identity.md), applied to random walks killed at an independent geometric time, and its passage to the limit along the dyadic skeletons $(X_{k 2^{-n}})_{k \ge 0}$ using the càdlàg paths.
2. **Ladder process:** the ladder-time and ladder-height bivariate subordinator of $X$ and Fristedt's formula for its Laplace exponent.

## Sources

- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter VI, Section 2, Theorem 5 (pp. 165–167).
- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 9, Theorem 45.2 and Theorem 45.7.
- A. Kuznetsov, *Wiener–Hopf factorization and distribution of extrema for a family of Lévy processes*, Ann. Appl. Probab. 20 (2010), 1801–1830, [DOI](https://doi.org/10.1214/09-AAP673), read in arXiv:1011.1790v1, Section 1, p. 2 (p. 1802 of the journal), for the infinite divisibility of $\overline{X}_{\mathbf{e}_q}$ and $\underline{X}_{\mathbf{e}_q}$.
