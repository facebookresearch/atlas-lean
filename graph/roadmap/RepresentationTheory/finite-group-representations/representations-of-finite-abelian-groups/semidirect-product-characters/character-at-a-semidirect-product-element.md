# Character formula for a little-group representation

Let $A$ be finite abelian, let the finite group $H$ act on $A$ by automorphisms, and let $x:A\to\mathbb C^\times$ be a character. Write $H_x$ for its stabilizer under $(t\cdot x)(a)=x(t^{-1}(a))$. Let $U$ be an irreducible complex representation of $H_x$ with character $\chi_U$. For $a\in A$ and $h\in H$, the character of the little-group representation $V(x,U)$ of $A\rtimes H$ is

$$
\chi_{V(x,U)}(a,h)=\frac{1}{|H_x|}\sum_{\substack{t\in H\\tht^{-1}\in H_x}} x(t(a))\,\chi_U(tht^{-1}).
$$

## Depends on

- [The function model for a little-group representation](little-group-function-model.md)
- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [A finite abelian group is isomorphic to its dual group](../../../../GroupTheory/abelian-groups/dual-groups-of-finite-abelian-groups/finite-abelian-dual-iso.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Character of a representation](../../characters-of-representations/representation-character.md)
- [Isomorphism classes of simple representations](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/irr.md)

## Proof depends on

- [Character of an induced representation](../../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-of-an-induced-representation.md)

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §5.27, Theorem 5.27.1(iv), p. 146; proof on p. 147.
