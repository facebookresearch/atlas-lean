# Wasserstein contraction of Markov kernels

A Markov kernel $P$ on a Polish metric space $(E, d)$ is a $W_p$-Wasserstein contraction with rate $\kappa > 0$ if one transition step shrinks the $p$-Wasserstein distance between point-mass evolutions by a factor at most $1 - \kappa$.

Let $(E, d)$ be a Polish metric space, let $p \in [1, \infty)$, and let $\mathcal{P}_p(E)$ denote the space of Borel probability measures on $E$ with finite $p$-th moment $\int_E d(x, x_0)^p \, \mu(dx) < \infty$ (for some, hence all, $x_0 \in E$), equipped with the $L^p$-Wasserstein metric $W_p$. A Markov transition kernel $P$ on $E$ mapping $\mathcal{P}_p(E)$ into itself satisfies **$W_p$-Wasserstein contraction** with contraction constant $c = 1 - \kappa \in [0, 1)$ (equivalently contraction rate $\kappa \in (0, 1]$) if

$$
W_p(P(x, \cdot), P(y, \cdot)) \le (1 - \kappa) \, d(x, y) \qquad \text{for all } x, y \in E.
$$

By convexity of $W_p^p$ and disintegration over an optimal coupling of $\mu, \nu \in \mathcal{P}_p(E)$, pointwise contraction implies global measure contraction $W_p(\mu P, \nu P) \le (1 - \kappa) W_p(\mu, \nu)$ for all $\mu, \nu \in \mathcal{P}_p(E)$, and by iteration $W_p(\mu P^n, \nu P^n) \le (1 - \kappa)^n W_p(\mu, \nu)$ for all $n \ge 0$.

## Depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)

## Proof depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [Optimal couplings exist for the Wasserstein cost](../../../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/exists-is-coupling-lintegral-eq-transpor.md)
- [Sequential composition of couplings and contraction of a common kernel](../../../../foundations/statistical-distance-and-couplings/coupling-composition-and-kernel-contraction.md)

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, Journal of Functional Analysis 256(3) (2009), 810–864, §1–§2 and Proposition 20, [DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001).
- C. Villani, *Optimal Transport: Old and New*, Springer (2009), Chapter 6, [DOI:10.1007/978-3-540-71050-9](https://doi.org/10.1007/978-3-540-71050-9).
