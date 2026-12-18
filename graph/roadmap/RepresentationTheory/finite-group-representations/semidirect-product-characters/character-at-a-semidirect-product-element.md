# Character formula for a little-group representation

Let $A$ be finite abelian, let the finite group $H$ act on $A$ by automorphisms, and let $x:A\to\mathbb C^\times$ be a character. Write $H_x$ for its stabilizer under $(t\cdot x)(a)=x(t^{-1}(a))$. Let $U$ be an irreducible complex representation of $H_x$ with character $\chi_U$. For $a\in A$ and $h\in H$, the character of the little-group representation $V(x,U)$ of $A\rtimes H$ is

$$
\chi_{V(x,U)}(a,h)=\frac{1}{|H_x|}\sum_{\substack{t\in H\\tht^{-1}\in H_x}} x(t(a))\,\chi_U(tht^{-1}).
$$

## Depends on

- [The function model for a little-group representation](little-group-function-model.md)
- [Semidirect product of groups](../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Stabilizer of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Character of a representation](../characters-of-representations/representation-character.md)

## Proof depends on

- [Character of an induced representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-of-an-induced-representation.md)

## Sources

Source: S. Andrews, [*Supercharacter theories constructed by the method of little groups*](https://arxiv.org/pdf/1405.5479v2), [*Communications in Algebra* 44 (2016), 2152–2179](https://doi.org/10.1080/00927872.2015.1044096), §3, conjugation convention on p. 4, Corollary 3.5, equation (1) and Lemma 3.6 on p. 5, and its proof on p. 6 of the author version. Here the subgroup in Lemma 3.6 is the full stabilizer $H_x$.
