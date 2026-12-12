# Entropically regularized optimal transport problem

Entropic optimal transport augments the linear Kantorovich cost with a positive multiple $\varepsilon > 0$ of the relative entropy $\mathrm{KL}(\pi \,\|\, \mu \otimes \nu)$, making the optimization problem strictly convex and computationally tractable via Sinkhorn scaling.

Let $X$ and $Y$ be Polish spaces equipped with Borel probability measures $\mu \in \mathcal{P}(X)$ and $\nu \in \mathcal{P}(Y)$, let $c : X \times Y \to [0, \infty)$ be a measurable cost function, and let $\varepsilon > 0$ be the entropic regularization parameter. The **entropically regularized optimal transport (EOT) cost** is

$$
\mathrm{OT}_\varepsilon(\mu, \nu) := \inf_{\pi \in \Pi(\mu, \nu)} \left\{ \int_{X \times Y} c(x, y)\, d\pi(x, y) + \varepsilon\, D(\pi \,\|\, \mu \otimes \nu) \right\} \in [0, \infty],
$$

where $\Pi(\mu, \nu)$ is the set of [couplings](../monge-kantorovich-existence-theorem/couplings.md) of $\mu$ and $\nu$ and $D(\pi \,\|\, \mu \otimes \nu)$ is the [relative entropy (Kullback–Leibler divergence)](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md). Because the product coupling $\mu \otimes \nu \in \Pi(\mu, \nu)$ satisfies $D(\mu \otimes \nu \,\|\, \mu \otimes \nu) = 0$, the infimum $\mathrm{OT}_\varepsilon(\mu, \nu)$ is finite whenever $c \in L^1(\mu \otimes \nu)$. On finite spaces with marginals $a \in \Delta_n$, $b \in \Delta_m$ and cost matrix $C \in \mathbb{R}^{n \times m}$, this becomes $\min_{P \in U(a, b)} \langle C, P \rangle + \varepsilon \sum_{i, j} P_{ij} \log \frac{P_{ij}}{a_i b_j}$.

## Depends on

- [Couplings](../monge-kantorovich-existence-theorem/couplings.md)
- [Kantorovich cost](../monge-kantorovich-existence-theorem/kantorovich-cost.md)
- [Relative entropy of measures](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- M. Cuturi, [*Sinkhorn distances: lightspeed computation of optimal transport*](https://proceedings.neurips.cc/paper/2013/hash/af21d0c97db2e27e13572cbf59eb343d-Abstract.html), Adv. Neural Inf. Process. Syst. 26 (2013), 2292–2300.
- G. Peyré and M. Cuturi, [*Computational Optimal Transport: With Applications to Data Science*](https://doi.org/10.1561/2200000073), Found. Trends Mach. Learn. 11(5–6) (2019), 355–607: Section 4.1.
