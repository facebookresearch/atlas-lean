# Little-group classification of the irreducible representations

Let $A$ be a finite abelian group and let a finite group $H$ act on it by automorphisms. Consider the action $(t\cdot x)(a)=x(t^{-1}(a))$ on $\widehat A=\operatorname{Hom}(A,\mathbb C^\times)$. From each $H$-orbit choose one character $x$. For this $x$, let $U$ run through representatives of the isomorphism classes of irreducible complex representations of its stabilizer $H_x$.

The little-group representations $V(x,U)$ are irreducible over $\mathbb C$. Each isomorphism class of irreducible representations of $A\rtimes H$ occurs for exactly one pair in this list.

In the subgroup-induction description, the representation attached to $(x,U)$ is

$$
\operatorname{Ind}_{A\rtimes H_x}^{A\rtimes H}\!\big((a,s)\longmapsto x(a)U(s)\big).
$$

## Depends on

- [Semidirect product of groups](../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Stabilizer of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Isomorphism classes of simple representations](../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md)
- [The function model for a little-group representation](little-group-function-model.md)
- [Extending an abelian character over its stabilizer](extension-over-the-character-stabilizer.md)
- [Coinduced (induced) representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)

## Proof depends on

- [Clifford correspondence over a fixed simple normal-subgroup module](../../representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/clifford-correspondence.md)
- [Conjugation transports normal-subgroup weight spaces](normal-subgroup-weight-transport.md)
- [Restriction to the stabilizer complement preserves invariant subspaces under scalar action](scalar-action-invariant-subspaces.md)

## Sources

- T. Ceccherini-Silberstein, F. Scarabotti and F. Tolli, [*Homogeneous spaces of semidirect products and finite Gelfand pairs*](https://arxiv.org/pdf/2405.08371v1), arXiv:2405.08371v1, §4, equations (4.1)–(4.2) and the text following (4.2), p. 9 (irreducibility, exhaustion and inequivalence); equation (4.7), p. 10 (the stabilizer-subgroup action).
- G. Venkataraman, [*On irreducibility of induced modules and an adaptation of the Wigner–Mackey method of little groups*](https://arxiv.org/pdf/0908.0026v1), arXiv:0908.0026v1, §4, construction before Theorem 4.1 and Theorem 4.1(i)–(iii), pp. 8–9, applied over $\mathbb C$.
- A. Singh, *Representation Theory of Finite Groups*, arXiv:1001.0462v2, Chapter 21, p. 97, immediately before Theorem 21.3.
