# Little-group classification of the irreducible representations

Let $A$ be a finite abelian group and let a finite group $H$ act on it by automorphisms. Consider the action $(t\cdot x)(a)=x(t^{-1}(a))$ on $\widehat A=\operatorname{Hom}(A,\mathbb C^\times)$. From each $H$-orbit choose one character $x$. For this $x$, let $U$ run through representatives of the isomorphism classes of irreducible complex representations of its stabilizer $H_x$.

The little-group representations $V(x,U)$ are irreducible over $\mathbb C$. Each isomorphism class of irreducible representations of $A\rtimes H$ occurs for exactly one pair in this list.

In the subgroup-induction description, the representation attached to $(x,U)$ is

$$
\operatorname{Ind}_{A\rtimes H_x}^{A\rtimes H}\!\big((a,s)\longmapsto x(a)U(s)\big).
$$

## Depends on

- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Characters of simple representations of a finite abelian group are homomorphisms](../abelian-simple-char-is-hom.md)
- [Every homomorphism of a finite abelian group to the complex numbers is a simple character](../abelian-hom-is-simple-char.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Isomorphism classes of simple representations](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md)
- [The function model for a little-group representation](little-group-function-model.md)
- [Extending an abelian character over its stabilizer](extension-over-the-character-stabilizer.md)
- [Coinduced (induced) representation](../../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)

## Proof depends on

- [Support of the abelian weight spaces in the little-group function model](weight-spaces-in-the-function-model.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../../../GroupTheory/permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [Sum of squared degrees](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/sum-deg-sq.md)
- [A finite abelian group is isomorphic to its dual group](../../../../GroupTheory/abelian-groups/dual-groups-of-finite-abelian-groups/finite-abelian-dual-iso.md)

## Sources

- T. Ceccherini-Silberstein, F. Scarabotti and F. Tolli, [*Homogeneous spaces of semidirect products and finite Gelfand pairs*](https://arxiv.org/pdf/2405.08371v1), §4, equations (4.1)–(4.2), p. 9 of the authors’ version (exhaustion and inequivalence), and Proposition 4.1, equation (4.7), p. 10 (the stabilizer-subgroup action).

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §5.27, Theorem 5.27.1(i)–(iii), pp. 146–147.
- A. Singh, [*Representation Theory of Finite Groups*](https://arxiv.org/pdf/1001.0462v2), revised November 2022, Chapter 21, construction and Theorem 21.3, p. 97 (induction of the extended character tensored with the pullback of the stabilizer representation).
