# A single-scale Besicovitch bound from reconstruction

Let $d\geq2$ and let $X_F\subseteq A^{\mathbb Z^d}$ be a nonempty subshift of finite type. Suppose that for a grid of density at most $\rho>0$ it is $\rho$-almost $p$-periodic and has $C$-reconstruction, with integer period $p\geq1$ and reconstruction margin $C\geq0$. Every symbol law $\mu\in\mathcal M_F^{\mathcal B}(\epsilon)$ at noise level $0<\epsilon\leq1$ satisfies

$$
d_B(\mu,\mathcal M_F)\leq 48\bigl(2(C+\lceil p/2\rceil)+1\bigr)^d\epsilon+\rho.
$$

## Proof idea

Gayral and Sablik reconstruct a blanked periodic configuration on the connected clear region. Two adjacent windows there share a side-$p$ cube, so they give the same grid translate and periodic symbols. Disagreements are confined to the grid or the complement of the clear component.

## Depends on

- [Local reconstruction off a periodic grid](reconstruction-off-a-grid.md)
- [Invariant measures with Bernoulli noise](bernoulli-noise-model/bernoulli-noisy-measures.md)
- [Besicovitch distance between invariant measures](bernoulli-noise-model/besicovitch-distance-of-measures.md)

## Proof depends on

- [Frequency bound for the infinite clear cluster](thickened-bernoulli-clear-cluster.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Proposition 4.1 and its proof.
- L. Gayral and M. Sablik, [“On the Besicovitch-Stability of Noisy Random Tilings”](https://doi.org/10.1214/23-EJP917), *Electronic Journal of Probability* 28 (2023), paper 25, §5.3 (percolation in dimensions at least two).
