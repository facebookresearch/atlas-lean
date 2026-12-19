# Kagome plaquette span on a torus

**Lemma (Bergman, Wu and Balents, §II.C, p. 3).** Consider a finite periodic kagome lattice with $N$ unit cells and one hexagonal plaquette per cell. Take the periods large enough to preserve the usual plaquette geometry: each site lies in two distinct hexagons, and neighbouring hexagons share a single site. For each plaquette centre $R$, let $\phi_R$ be the alternating hexagon eigenstate, with phases chosen by translating a single reference state. The vectors $\phi_R$ sum to zero, and every linear relation among them is a multiple of that sum. In particular, their span has dimension $N-1$.

## Depends on

- [Kagome hexagon eigenstate](kagome-hexagon-eigenstate.md)

## Expansion

The two plaquette vectors meeting at a site have opposite amplitudes there, as reflected by the negative overlap for adjacent plaquettes in Eq. (7). This gives sitewise cancellation in the sum of all plaquette vectors. More generally, if $\sum_R b_R\phi_R=0$, evaluating at a site shared by plaquettes with centres $R$ and $R'$ forces $b_R=b_{R'}$. The adjacency graph of the plaquette centres is a connected periodic triangular lattice, so all coefficients are equal. Thus the all-plaquette sum is the only relation up to scalar multiples (§II.B, Eq. (7); §II.C, p. 3).

## Sources

- D. L. Bergman, C. Wu and L. Balents, “Band touching from real-space topology in frustrated hopping models,” *Physical Review B* 78, 125104 (2008), [doi.org](https://doi.org/10.1103/PhysRevB.78.125104); [arXiv:0803.3628v2](https://arxiv.org/pdf/0803.3628v2), §II.B, p. 3, Eq. (7), and §II.C, p. 3, the paragraph counting independent plaquette states under periodic boundary conditions.
