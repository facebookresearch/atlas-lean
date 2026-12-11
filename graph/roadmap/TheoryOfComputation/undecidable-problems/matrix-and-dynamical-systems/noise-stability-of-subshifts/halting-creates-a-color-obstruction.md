# Halting creates a persistent color discrepancy

Suppose the Turing machine $M$ halts on the empty input. In the planar presentation $P_1(M)$, let $n$ be the last simulation scale, at which $M$ halts in the construction of Proposition 5.6. For every $0<\epsilon\leq1$ there is a symbol law $\mu\in\mathcal M_{P_1(M)}^{\mathcal B}(\epsilon)$ such that

$$
d_B(\mu,\mathcal M_{P_1(M)})\geq 4^{-(n+1)}.
$$

The lower bound depends on the machine's simulation scale, but not on the noise level.

## Proof idea

The proof flips the blue–green channel from order $2(n+1)$ on. It counts mismatches on the borders of the large squares, considering aligned and misaligned macro-tiles separately.

## Depends on

- [Finite tile rules for the two blank-input simulations](robinson-blank-input-simulations.md)
- [The halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [Invariant measures with Bernoulli noise](bernoulli-noise-model/bernoulli-noisy-measures.md)
- [Besicovitch distance between invariant measures](bernoulli-noise-model/besicovitch-distance-of-measures.md)

## Proof depends on

- [Color flips at obscured Robinson crosses](color-flips-on-obscured-macrotiles.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Proposition 5.6 and its proof.
