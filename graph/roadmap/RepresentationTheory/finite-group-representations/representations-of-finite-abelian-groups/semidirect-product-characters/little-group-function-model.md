# The function model for a little-group representation

Let $K=A\rtimes H$, with $A$ finite abelian and $H$ finite. For a character $x:A\to\mathbb C^\times$, let $H_x$ be its stabilizer under $(t\cdot x)(a)=x(t^{-1}(a))$. Take an irreducible complex representation $U$ of $H_x$. The little-group representation $V(x,U)$ of $K$ has underlying $H$-representation $\operatorname{Ind}_{H_x}^H U$. In the function model a vector is a function $f:H\to U$ satisfying $f(st)=U(s)f(t)$ for $s\in H_x$ and $t\in H$. The $H$-action is right translation and $A$ acts by

$$
(a\cdot f)(t)=x(t(a))f(t)\qquad(a\in A,\ t\in H).
$$

## Depends on

- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Coinduced (induced) representation](../../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)
- [A finite abelian group is isomorphic to its dual group](../../../../GroupTheory/abelian-groups/dual-groups-of-finite-abelian-groups/finite-abelian-dual-iso.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Isomorphism classes of simple representations](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md)

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §5.27, pp. 145–146, construction before Theorem 5.27.1; §5.8, Definition 5.8.1, p. 108 (right translation).
