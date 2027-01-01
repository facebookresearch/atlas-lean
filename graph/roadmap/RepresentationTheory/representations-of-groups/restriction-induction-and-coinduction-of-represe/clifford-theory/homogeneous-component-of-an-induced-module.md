# The homogeneous component of a module induced from the inertia group

Let $N$ be a normal subgroup of a group $G$, let $k$ be a field, and let $W$ be a simple $k[N]$-module with [inertia group](inertia-group.md) $T = I_G(W)$. Let $S$ be a simple $k[T]$-module whose restriction to $N$ contains a submodule isomorphic to $W$, and put $V = k[G] \otimes_{k[T]} S$. Then:

1. the restriction of $V$ to $N$ is [semisimple](../../../../Algebra/modules/simple-and-semisimple-modules/complements.md);
2. every simple $k[N]$-submodule of $V$ has a $G$-translate that is isomorphic to $W$;
3. the $W$-[homogeneous component](homogeneous-component.md) of the restriction of $V$ to $N$, the sum of all its submodules isomorphic to $W$, is $1 \otimes S$.

## Depends on

- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Inertia group of a module](inertia-group.md)
- [Homogeneous component of a simple module type](homogeneous-component.md)
- [Induce Scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md)
- [Balanced](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balanced.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Semisimple modules and complements](../../../../Algebra/modules/simple-and-semisimple-modules/complements.md)

## Proof depends on

- [Coset decomposition of an induced module](coset-decomposition-of-an-induced-module.md)
- [Summands of an induced module over a normal subgroup](summands-of-an-induced-module-over-a-normal-subgroup.md), for the twists carried by the summands $g\otimes S$ and the cosets that give isomorphic twists of $W$
- [A simple inertia-group module restricts to copies of the fixed constituent](restriction-over-the-inertia-group-is-isotypic.md)
- [Semisimplicity and the sum of all simple submodules](semisimple-iff-sum-of-simple-submodules.md)

## Expansion

A good expansion first compares the statement with the proof of Theorem 3.3 of the paper of Szechtman cited below (§3, p. 5). The two separate steps, the twists carried by the summands $g \otimes S$ and the cosets that give isomorphic twists of $W$, are on the page on [summands of an induced module](summands-of-an-induced-module-over-a-normal-subgroup.md).

## Sources

- The main result is derived here.
- Fernando Szechtman, *Clifford theory for infinite dimensional modules*, [Communications in Algebra 45 (2017), 943–953](https://doi.org/10.1080/00927872.2016.1172604), author's version [arXiv:1504.07319v3](https://arxiv.org/abs/1504.07319v3), §3, proof of Theorem 3.3, p. 5 (not read; unverified).
