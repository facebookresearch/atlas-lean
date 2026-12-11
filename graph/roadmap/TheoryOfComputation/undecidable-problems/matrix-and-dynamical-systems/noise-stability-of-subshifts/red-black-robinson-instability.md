# The red–black Robinson tiling is unstable

Let $RB$ be the forbidden patterns of the two-color Robinson tiling of $\mathbb Z^2$, allowing both colors of bumpy corner. At every Bernoulli noise level $0<\epsilon\leq1$, there is a noisy symbol law $\mu\in\mathcal M^{\mathcal B}_{RB}(\epsilon)$ with

$$
d_B(\mu,\mathcal M_{RB})\geq \tfrac18.
$$

Here the distance is to all translation-invariant probability laws on the clean tiling. In particular, this tiling is not stable.

## Proof idea

In the proof of Proposition 3.1, a macro-tile can flip colors when both of its designated crosses are obscured. The pairs of sites used at different scales are disjoint. Averaging the randomized coloring over a clean invariant law produces an invariant noisy law. In a generic clean tiling the bumpy corners have only one color; in the noisy construction the two colors each occupy half the bumpy corners. These corners occupy a quarter of the plane.

## Depends on

- [The red–black Robinson tile set](red-black-robinson-tiles.md)
- [Invariant measures with Bernoulli noise](bernoulli-noise-model/bernoulli-noisy-measures.md)
- [Besicovitch distance between invariant measures](bernoulli-noise-model/besicovitch-distance-of-measures.md)
- [Besicovitch stability under Bernoulli noise](bernoulli-noise-model/stability-under-bernoulli-noise.md)

## Proof depends on

- [Color flips at obscured Robinson crosses](color-flips-on-obscured-macrotiles.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Proposition 3.1, its proof and Figure 4.
