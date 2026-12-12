# Decay of the far-electron cutoff gradients

Let $x=(x_1,\ldots,x_N)\in\mathbb R^{3N}$ and take a smooth square partition for which $\phi_j(\lambda x)=\phi_j(x)$ whenever $|x|\ge1$ and $\lambda\ge1$. For each $j$ their full configuration gradients obey

$$\nabla\phi_j(\lambda x)=\lambda^{-1}\nabla\phi_j(x)\qquad (|x|\ge1,\ \lambda\ge1).$$

In particular $|\nabla\phi_j(x)|\to0$ as $|x|\to\infty$. The limit holds over all directions, not just along one ray.

## Depends on

- [Real cutoffs with sum of squares one](real-cutoffs-with-sum-of-squares-one.md)
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)

## Proof depends on

- [Square partition localizing a distant electron](square-partition-localizing-a-distant-electron.md)
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): the unit sphere in this finite-dimensional Euclidean space is compact.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the continuous gradient norm is bounded on the unit sphere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=292), AMS Graduate Studies in Mathematics 157, §11.2, Lemma 11.4, gradient limit after (11.14) on p. 279 and the differentiated scaling relation in the last sentence of its proof on p. 280.
