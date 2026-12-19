# The root lattice in fundamental-weight coordinates

**Lemma (Benkart–Klivans–Reiner, §4 opening, p. 12, and proof of Proposition 4.2, p. 13; Geck, §5, Remark 5.1, Step 1, p. 15, for the diagrams in Table 1).** Let $\Phi$ be a finite, reduced, irreducible crystallographic root system with simple roots $\alpha_i$ indexed by $I$, corresponding simple coroots $\alpha_i^\vee$, and fundamental weights $\omega_i$. Write $P$ for the [weight lattice](weight-lattice.md) and $Q=\mathbb Z\Phi$ for the [root lattice](root-lattice.md), the integer span of the roots. Use the Cartan matrix convention $A_{ij}=\langle\alpha_j,\alpha_i^\vee\rangle$, where the brackets denote the pairing with a coroot. Under the identification of $P$ with $\mathbb Z^I$ by fundamental-weight coordinates, $Q$ corresponds to $A\mathbb Z^I$.

The simple roots generate $Q$ over $\mathbb Z$, as stated on the [root lattice](root-lattice.md) page. The coordinate vector of $\alpha_j=\sum_{i\in I}A_{ij}\omega_i$ is column $j$ of $A$, so the integer combinations of simple roots correspond exactly to the integer combinations of its columns. Benkart, Klivans and Reiner index the Cartan matrix with simple roots in the rows, so their $C$ is $A^t$. Their formula $b=C^t z$ sends the simple-root coefficient vector $z$ to the fundamental-weight coordinate vector $b$.

## Depends on

- [Weight lattice of a crystallographic root system](weight-lattice.md)
- [Root lattice of a crystallographic root system](root-lattice.md)
- [The weight lattice in fundamental-weight coordinates](weight-lattice-coordinates.md)

## Sources

- G. Benkart, C. Klivans and V. Reiner, [*Chip Firing on Dynkin Diagrams and McKay Quivers*](https://arxiv.org/pdf/1601.06849v2), §4, opening coordinate identification, p. 12, and §4.1, proof of Proposition 4.2, p. 13: fundamental-weight coordinates and the formula $b=C^t z$ for a root-lattice element with simple-root coefficients $z$, where $C=A^t$.
- M. Geck, [*Minuscule Weights and Chevalley Groups*](https://arxiv.org/pdf/1603.07179v4), §5, Remark 5.1, Step 1, p. 15: $\alpha_j$ is column $j$ of $A$ for the diagrams in Table 1; Remark 5.2, p. 16: the inclusion $\mathbb Z\Phi\subseteq\Lambda$, where $\Lambda$ is Geck's weight lattice.
