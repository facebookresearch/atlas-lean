# Kagome hexagon eigenstate

**Lemma (Bergman, Wu and Balents, §II.B, Eq. (6)).** Let $H$ be the one-particle nearest-neighbour hopping operator on the kagome lattice, with real matrix element $-t$ on each bond and $t\ne 0$. Fix a hexagonal plaquette and enumerate its six sites in cyclic order as $j=1,\dots,6$. The vector $\phi$ with amplitude $(-1)^j/\sqrt{6}$ at site $j$ and zero at every other site is a unit eigenvector of $H$ with eigenvalue $2t$.

## Depends on

- [Kagome nearest-neighbour tight-binding model](kagome-nearest-neighbour-tight-binding-model.md)

## Expansion

Each site on the hexagon has two neighbours on the hexagon, both with the opposite amplitude. Multiplying their sum by $-t$ gives $2t$ times the amplitude at that site. At each exterior site adjacent to the hexagon, the contributions from the two successive vertices of the neighbouring triangle cancel. The six nonzero amplitudes have squared magnitude $1/6$, so the vector is normalized (Eq. (6), Fig. 2, and the destructive-interference argument in §II.B).

## Sources

- D. L. Bergman, C. Wu and L. Balents, “Band touching from real-space topology in frustrated hopping models,” *Physical Review B* 78, 125104 (2008), [doi.org](https://doi.org/10.1103/PhysRevB.78.125104); [arXiv:0803.3628v2](https://arxiv.org/pdf/0803.3628v2), §II.B, p. 3, Eq. (6), Fig. 2, and the paragraph on destructive interference following Eq. (7).
