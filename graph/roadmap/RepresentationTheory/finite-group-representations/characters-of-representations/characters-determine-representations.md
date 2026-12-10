# Characters determine representations

Let $G$ be a finite group and $k$ an algebraically closed field of characteristic $0$. If two finite-dimensional representations $V$ and $W$ of $G$ over $k$ have the same character, $\chi_V = \chi_W$, then $V$ and $W$ are isomorphic as representations of $G$.

For irreducible complex representations this is [Characters determine irreducible representations](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun-inj.md).

## Depends on

- [Character of a representation](representation-character.md), for $\chi_V$ and $\chi_W$

## Proof depends on

- [Multiplicity equals the dimension of the intertwining space](../schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md), for reading the multiplicity of each irreducible representation $\rho_i$ in $V$ (a direct sum of irreducible representations by Maschke's theorem over $k$, Etingof et al., Theorem 3.1) as $\dim_k \operatorname{Hom}_G(\rho_i, V)$, and likewise for $W$
- [The inner product of two characters is the dimension of the intertwiners](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-inner-product-is-the-dimension-of-intertwiners.md), so that this dimension is computed from $\chi_V$; since $k$ has characteristic $0$, the dimension read in $k$ determines it as an integer

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>, Corollary 3.7, p. 35 (the book's standing assumption, §1.2, is that the field is algebraically closed).
