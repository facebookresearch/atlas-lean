# Support of the abelian weight spaces in the little-group function model

Let $K=A\rtimes H$, with $A$ finite abelian and $H$ finite. For $x\in\widehat A=\operatorname{Hom}(A,\mathbb C^\times)$ and an irreducible complex representation $U$ of its stabilizer $H_x$, take the function model $V=V(x,U)$. Write $O=H\cdot x$, with $(t\cdot y)(a)=y(t^{-1}(a))$. As an $A$-representation, $V$ is the direct sum of its weight spaces $V_y$ for $y\in O$. The space of vectors on which each $a\in A$ acts as the scalar $y(a)$ is exactly

$$
V_y=\{f\in V:f(t)=0\text{ for each }t\in H\text{ with }t\cdot y\ne x\}.
$$

For $y=t_0\cdot x$, the action of $H_y$ on $V_y$ is isomorphic to the representation in which $s\in H_y$ acts as $U(t_0^{-1}s t_0)$.

## Depends on

- [The function model for a little-group representation](little-group-function-model.md)
- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [A finite abelian group is isomorphic to its dual group](../../../../GroupTheory/abelian-groups/dual-groups-of-finite-abelian-groups/finite-abelian-dual-iso.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §5.27, proof of Theorem 5.27.1(i), p. 146 (weight decomposition and function support).
