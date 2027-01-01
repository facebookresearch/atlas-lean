# Linearized quadratic transport distance

**Definition (Delalande and Mérigot, Abstract, p. 1).** Let $d$ be a positive integer and fix a probability measure $\rho$ on $\mathbb{R}^d$ supported on a compact convex set $X$, with a Lebesgue density bounded above and below on $X$ by positive constants. For probability measures $\mu$ and $\nu$ on $\mathbb{R}^d$ with finite second moments, let $T_\mu$ and $T_\nu$ be the Brenier maps from $\rho$ to $\mu$ and $\nu$, respectively. The linearized quadratic transport distance based at $\rho$ is

$$W_{2,\rho}(\mu,\nu)=\left(\int_X \lVert T_\mu(x)-T_\nu(x)\rVert^2\,d\rho(x)\right)^{1/2},$$

where $\lVert\cdot\rVert$ is the Euclidean norm. This formula compares the two maps at the same source point; it does not minimize over couplings of the target measures as the quadratic Wasserstein distance does.

## Depends on

- [Brenier's theorem](brenier.md), for the optimal maps from the common source.

## Sources

- A. Delalande and Q. Mérigot, *Quantitative stability of optimal transport maps under variations of the target measure*, Duke Mathematical Journal 172 (2023), no. 17, <https://doi.org/10.1215/00127094-2022-0106>. [Authors' version](https://arxiv.org/pdf/2103.05934v2), pp. 1–2: Abstract (formula) and §1, opening paragraphs and Definition 1.1 (optimal maps, source assumptions, and the contrast with the quadratic Wasserstein distance).
