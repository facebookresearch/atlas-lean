# Multiplicities in a tensor product of irreducible representations

Let $G$ be a finite group, let $V_1, \dots, V_r$ be representatives of the isomorphism classes of irreducible finite-dimensional complex representations of $G$, and let $\chi_1, \dots, \chi_r$ be their characters. For all $i, j$, the tensor product representation $V_i \otimes V_j$, on which $g \in G$ acts by $\rho_{V_i}(g) \otimes \rho_{V_j}(g)$, is isomorphic to the direct sum over $k = 1, \dots, r$ of $N_{ij}^k$ copies of $V_k$, where

$$
N_{ij}^k = (\chi_i \chi_j, \chi_k) = \frac{1}{|G|} \sum_{g \in G} \chi_i(g)\, \chi_j(g)\, \overline{\chi_k(g)}.
$$

## Depends on

- [Character of a representation](representation-character.md), for $\chi_1, \dots, \chi_r$
- [Hermitian inner product of class functions](hermitian-inner-product-of-class-functions.md), for $(\chi_i \chi_j, \chi_k)$
- [Isomorphism classes of simple representations](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md), for the classes represented by $V_1, \dots, V_r$

## Proof depends on

- [Maschke's theorem](../maschke-decomposition.md), for a decomposition of $V_i \otimes V_j$ into irreducible representations
- [Multiplicity equals the dimension of the intertwining space](../schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md), for each multiplicity as $\dim \operatorname{Hom}_G(V_k, V_i \otimes V_j)$
- [The inner product of two characters is the dimension of the intertwiners](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-inner-product-is-the-dimension-of-intertwiners.md), for that dimension through characters
- [Character of a tensor product of representations](char-tensor.md), for $\chi_{V_i \otimes V_j} = \chi_i \chi_j$
- [Character values at inverses are complex conjugates](char-inv-eq-conj.md), for $\chi_k(g^{-1}) = \overline{\chi_k(g)}$

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>, §3.9, p. 42.
