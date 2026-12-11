# Besicovitch distance between invariant measures

Let $\mu,\nu$ be translation-invariant Borel probability measures on $A^{\mathbb Z^d}$ for a finite alphabet $A$ and $d\geq 1$. A stationary joining is a probability measure $\lambda$ on pairs $(x,y)$ with marginals $\mu,\nu$, invariant under translating both configurations by the same vector. With $d_H$ the upper density of mismatches in centered lattice boxes, the distance is

$$
d_B(\mu,\nu)=\inf_{\lambda\ \mathrm{stationary\ joining}}\int d_H(x,y)\,d\lambda(x,y).
$$

For a nonempty set $K$ of invariant laws, $d_B(\mu,K)$ denotes $\inf_{\nu\in K}d_B(\mu,\nu)$.

## Depends on

- [Hamming–Besicovitch pseudodistance of configurations](hamming-besicovitch-pseudodistance.md)
- [Coupling of probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)

## Proof depends on

None.

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Definition 2.4 and the paragraph following it.
- L. Gayral and M. Sablik, [“On the Besicovitch-Stability of Noisy Random Tilings”](https://doi.org/10.1214/23-EJP917), *Electronic Journal of Probability* 28 (2023), paper 25, Definitions 3.3–3.4 (couplings in the space of invariant measures).
