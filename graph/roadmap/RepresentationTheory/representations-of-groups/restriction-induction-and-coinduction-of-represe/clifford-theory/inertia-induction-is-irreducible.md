# Induction of a simple inertia-group module lying over a fixed constituent

Let $N\trianglelefteq G$, let $k$ be a field, and fix a simple $k[N]$-module $W$ with inertia group $T=I_G(W)$. If $S$ is a simple $k[T]$-module whose restriction to $N$ contains a submodule isomorphic to $W$, then $k[G]\otimes_{k[T]}S$ is a simple $k[G]$-module.

## Depends on

- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Inertia group of a module](inertia-group.md)
- [Induce Scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md)
- [Balanced](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balanced.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Homogeneous component of a simple module type](homogeneous-component.md)
- [Coset decomposition of an induced module](coset-decomposition-of-an-induced-module.md)
- [The homogeneous component of a module induced from the inertia group](homogeneous-component-of-an-induced-module.md)

## Expansion

A good expansion first compares the statement with Theorem 3.3 and its proof in the paper of Szechtman cited below (p. 5). The coset decomposition, the restriction of $S$ to $N$ and the homogeneous component of the induced module have pages of their own; what remains is the final step, that a nonzero submodule of the induced module meets $1 \otimes S$ and therefore contains it.

The steps of that proof, with their places in the paper:

- Prove that if $N \trianglelefteq G$ and $W, U$ are isomorphic $k[N]$-modules, then the twisted $k[N]$-modules $W^g$ and $U^g$ (with action $x \cdot w = (g x g^{-1}) w$) are isomorphic for every $g \in G$ (Szechtman, 2015, arXiv:1504.07319v3, Section 3, Lemma 3.1, p. 4).
- Prove that if $N \trianglelefteq G$ and $S$ is a simple $k[T]$-module admitting a simple $k[N]$-submodule $W$, then $S = \sum_{t \in T} t W$ is a completely reducible $k[N]$-module (Szechtman, 2015, arXiv:1504.07319v3, Section 3, Theorem 3.2(a), p. 5).
- Prove that as a $k[N]$-module, $V = k[G] \otimes_{k[T]} S$ decomposes as the direct sum $\bigoplus_{gT \in G/T} g S$ over left cosets of $T$ in $G$ (used without proof in Szechtman, 2015, arXiv:1504.07319v3, Section 2, proof of Theorem 2.2, p. 4, and Section 3, proof of Theorem 3.3, p. 5).
- Prove that for every $g \in G$, the translate $g S$ is isomorphic to $S^{g^{-1}}$ as a $k[N]$-module (used without proof in Szechtman, 2015, arXiv:1504.07319v3, Section 2, proof of Theorem 2.2, p. 4, and Section 3, proof of Theorem 3.2(c), p. 5).
- Prove that if $S$ is a completely reducible $k[N]$-module, then the induced module $V = k[G] \otimes_{k[T]} S$ is a completely reducible $k[N]$-module (stated without proof in Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).
- Prove that every $k[N]$-submodule $U$ of a completely reducible $k[N]$-module $V$ is completely reducible (used without proof in Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).
- Prove that every simple $k[N]$-submodule of $V = \bigoplus_{gT \in G/T} g S$ is isomorphic to $g W$ for some $g \in G$ (stated without proof in Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).
- Prove that if $U$ is a nonzero $k[G]$-submodule of $V$ containing a simple $k[N]$-submodule isomorphic to $g W$, then $g^{-1} U = U$ contains a $k[N]$-submodule isomorphic to $W$ (stated without proof in Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).
- Prove that the $W$-homogeneous component of the completely reducible $k[N]$-module $V = k[G] \otimes_{k[T]} S$ is $S$ (stated without proof in Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).
- Prove that if $U$ is a nonzero $k[G]$-submodule of $V$ containing a $k[N]$-submodule isomorphic to $W$ and $S$ is the $W$-homogeneous component of $V$, then $U \cap S \ne 0$ (Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).
- Prove that if $U$ is a $k[G]$-submodule of $V$ with $U \cap S \ne 0$ and $S$ is $k[T]$-simple, then $S \subseteq U$ (Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).
- Prove that every $k[G]$-submodule $U$ of $V = k[G] \otimes_{k[T]} S$ containing $S$ satisfies $U = V$ (Szechtman, 2015, arXiv:1504.07319v3, Section 3, proof of Theorem 3.3, p. 5).

## Sources

- Fernando Szechtman, [*Clifford theory for infinite dimensional modules*](https://arxiv.org/pdf/1504.07319v3), [Communications in Algebra 45 (2017), 943–953](https://doi.org/10.1080/00927872.2016.1172604), author’s version arXiv:1504.07319v3, §3, Theorem 3.3 and proof, p. 5.
- arXiv:1504.07319v3 (2015), read; published as F. Szechtman, "Clifford theory for infinite dimensional modules", *Communications in Algebra* 45 (2017), 943–953, doi:10.1080/00927872.2016.1172604.
