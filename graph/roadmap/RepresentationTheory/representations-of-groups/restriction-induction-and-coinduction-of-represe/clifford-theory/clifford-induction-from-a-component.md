# Recovering a simple module by induction from its inertia group

Let $k$ be a field and $N$ a normal subgroup of a group $G$. Suppose the restriction of an irreducible $k[G]$-module $U$ contains a simple $k[N]$-submodule $W$. Let $C$ be its $W$-homogeneous component. The stabilizer of $C$ in $G$ is $T=I_G(W)$. With its inherited $T$-action, $C$ is a simple $k[T]$-module, and $U$ is isomorphic to the induced module $k[G]\otimes_{k[T]}C$.

## Depends on

- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Homogeneous component of a simple module type](homogeneous-component.md)
- [Inertia group of a module](inertia-group.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Induce Scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md)
- [Balanced](../../../../LinearAlgebra/multilinear-algebra/balanced-tensor-products-over-a-possibly-noncomm/balanced.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Semisimplicity and the sum of all simple submodules](semisimple-iff-sum-of-simple-submodules.md)
- [A translate is isomorphic to the twisted module](translate-isomorphic-to-twist.md)
- [Transitive decomposition into homogeneous components](transitive-decomposition-into-homogeneous-components.md)

## Expansion

Prove that if $V$ is the direct sum of the $G$-translates of an $FH$-submodule, with $G$ permuting them transitively, then $V$ is induced from it, for arbitrary groups (Szechtman, proof of Theorem 3.2(d), p. 5 of the arXiv version, 'by (b)'; the source proves only the forward direction, in the proof of Theorem 2.2).

## Sources

- Fernando Szechtman, [*Clifford theory for infinite dimensional modules*](https://arxiv.org/pdf/1504.07319v3), [Communications in Algebra 45 (2017), 943–953](https://doi.org/10.1080/00927872.2016.1172604), author’s version arXiv:1504.07319v3, §3, Theorem 3.2(c–d) and proof, p. 5; §1, p. 1, for the finite-dimensional, finite-index form.
- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §5.3, Theorem 5.3.2(3), pp. 79–80, for the induction isomorphism in the finite-group case.
