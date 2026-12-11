# Ollivier–Ricci coarse curvature of a Markov kernel

The Ollivier–Ricci coarse curvature $\kappa(x, y)$ of a Markov kernel $P$ along distinct points $x, y$ of a metric space measures the relative shrinkage of the $W_1$-Wasserstein distance between the transition laws $P(x, \cdot)$ and $P(y, \cdot)$ compared with $d(x, y)$.

Let $(E, d)$ be a Polish metric space and let $P$ be a Markov transition kernel on $E$ such that $P(x, \cdot) \in \mathcal{P}_1(E)$ for every $x \in E$. For any two distinct points $x, y \in E$ ($d(x, y) > 0$), the **coarse Ricci curvature** (or **Ollivier–Ricci curvature**) of $P$ along $(x, y)$ is

$$
\kappa(x, y) := 1 - \frac{W_1(P(x, \cdot), P(y, \cdot))}{d(x, y)}.
$$

The kernel has **coarse Ricci curvature bounded below by $\kappa_0 \in \mathbb{R}$** if $\kappa(x, y) \ge \kappa_0$ for all distinct $x, y \in E$. When $(E, d)$ is a geodesic metric space (or a connected graph with shortest-path metric), the triangle inequality for $W_1$ implies that $\kappa(x, y) \ge \kappa_0$ for all distinct $x, y \in E$ holds whenever it holds locally along every adjacent pair or infinitesimal geodesic step. On a Riemannian manifold $M$ of dimension $n$ with small-ball random walk of radius $\varepsilon$, $\kappa(x, y)$ recovers the classical Ricci curvature $\operatorname{Ric}(v, v)$ at order $\varepsilon^2 / (2(n+2))$.

## Depends on

- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Proof depends on

- [Wasserstein contraction of Markov kernels](wasserstein-contraction-of-markov-kernels.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, Journal of Functional Analysis 256(3) (2009), 810–864, Definition 3 and Proposition 19, [DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001).
