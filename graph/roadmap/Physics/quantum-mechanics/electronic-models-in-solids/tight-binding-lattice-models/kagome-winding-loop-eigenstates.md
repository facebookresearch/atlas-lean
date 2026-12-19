# Kagome winding-loop eigenstates

**Lemma (Bergman, Wu and Balents, §II.C, p. 4, Fig. 3).** Let $H$ be the kagome nearest-neighbour hopping operator with real bond matrix element $-t$, where $t\ne 0$. Impose periodic boundary conditions along two of the three shortest Bravais lattice directions (the directions of the straight nearest-neighbour bond lines), with periods large enough to retain the local kagome triangles. In each of the two chosen directions, take a straight nearest-neighbour chain winding once around the torus. Assign alternating amplitudes $+1,-1$ to successive sites on that chain and zero elsewhere. The two resulting loop vectors are eigenvectors of $H$ at energy $2t$. For each loop, sum its distinct translates along the other chosen direction. The two sums are linearly independent eigenvectors at the same energy and are invariant under every Bravais lattice translation (Bloch momentum $q=0$).

## Depends on

- [Kagome nearest-neighbour tight-binding model](kagome-nearest-neighbour-tight-binding-model.md)

## Expansion

Along a loop the two supported neighbours have the opposite amplitude, and at an adjacent site off the loop the contributions from the two loop sites of the intervening triangle cancel. This gives the eigenvalue $2t$ (Fig. 3 and the interference argument in §II.B). A shortest Bravais translation along a loop moves two sites and preserves the alternating pattern. A shortest Bravais translation in the other chosen direction permutes the terms in the transverse sum. These translations generate all Bravais lattice translations, so the sum has the same pattern in every cell. Each shortest bond-line direction alternates between two of the three kagome sublattices and omits the third. The two chosen directions use different pairs, so their transverse sums are nonzero on different pairs of sublattices and cannot be proportional (§II.C, p. 4).

## Sources

- D. L. Bergman, C. Wu and L. Balents, “Band touching from real-space topology in frustrated hopping models,” *Physical Review B* 78, 125104 (2008), [doi.org](https://doi.org/10.1103/PhysRevB.78.125104); [arXiv:0803.3628v2](https://arxiv.org/pdf/0803.3628v2), §II, Fig. 1 (shortest Bravais directions); §II.B, p. 3, destructive-interference paragraph following Eq. (7); and §II.C, p. 4, Fig. 3 and the paragraphs constructing the winding loops and their zero-momentum superpositions.
