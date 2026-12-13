# The function model for a little-group representation

Let $K=A\rtimes H$, where $A$ is finite abelian and $H$ is finite and acts on $A$ by automorphisms. For a complex character $x$ of $A$, let $H_x$ be its stabilizer under $(t\cdot x)(a)=x(t^{-1}(a))$, and let $U$ be an irreducible unitary complex representation of $H_x$ on $W$. Induce the representation $(a,s)\mapsto x(a)U(s)$ from $A\rtimes H_x$ to $K$.

This induced representation $V(x,U)$ can be realized on the space of functions $f:H\to W$ satisfying $f(ts)=U(s)^{-1}f(t)$ for $s\in H_x$. In this model the group element $(a,h)$ acts by

$$
\bigl((a,h)\cdot f\bigr)(t)=x(t^{-1}(a))\,f(h^{-1}t)\qquad(t\in H).
$$

## Depends on

- [Semidirect product of groups](../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Coinduced (induced) representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md)
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Stabilizer of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Extending an abelian character over its stabilizer](extension-over-the-character-stabilizer.md)

## Sources

Source: T. Ceccherini-Silberstein, F. Scarabotti and F. Tolli, [*Homogeneous spaces of semidirect products and finite Gelfand pairs*](https://arxiv.org/pdf/2405.08371v1), [The Ramanujan Journal (2025)](https://doi.org/10.1007/s11139-025-01220-5), §2, finite unitary convention and (2.2), pp. 3–4; §3, (3.1), p. 5; §4, Proposition 4.1, (4.4)–(4.5) and (4.7), p. 10. The pair $(a,h)$ here is written $(h,a)$ in the paper.
