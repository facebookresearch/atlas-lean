# Transitive decomposition into homogeneous components

Let $F$ be a [field](../../../../Algebra/rings-and-fields/field.md), $G$ a [group](../../../../GroupTheory/group-basics/group.md), $N$ a [normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md) of $G$, and $V$ an [irreducible](../../../../Algebra/modules/simple-module.md) $FG$-module. Here $FG$ is the group algebra of $G$ over $F$: the finite formal sums $\sum_{g\in G}a_g\,g$ with $a_g\in F$, with the product that is bilinear over $F$ and extends that of $G$. Likewise for $FN$, and every [module](../../../../Algebra/modules/module.md) is a left module. Suppose $V$ contains an irreducible $FN$-[submodule](../../../../Algebra/modules/submodule.md) $W$, with $FN$ acting by restriction. For an irreducible $FN$-submodule $W'$ of $V$, write $C(W')$ for the sum of all irreducible $FN$-submodules of $V$ isomorphic to $W'$. Then $V$, viewed as an $FN$-module by restriction, equals the direct sum of its distinct [homogeneous components](homogeneous-component.md) $C(W')$. Moreover, $G$ acts on the set of homogeneous components by translation $S \mapsto gS$, where $gS = \{g \cdot s : s \in S\}$, and the action is transitive: for any two homogeneous components $S_1$ and $S_2$ there is $g \in G$ with $gS_1 = S_2$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Homogeneous component of a simple module type](homogeneous-component.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Restriction of a group representation to a subgroup](restriction-to-a-subgroup.md)

## Proof depends on

- [Inertia group of a module](inertia-group.md)
- [Sum of translates is completely reducible](sum-of-translates-completely-reducible.md)
- [Semisimplicity and the sum of all simple submodules](semisimple-iff-sum-of-simple-submodules.md), for the sum of the homogeneous components.
- [The isotypic components of a module are independent](../../../../Algebra/modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/independence-of-isotypic-components.md), for the directness of this sum.
- [A simple submodule of a sum of simple submodules](../../../../Algebra/modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/simple-submodules-of-a-sum-of-simple-submodules.md), for the transitivity of the action.

## Sources

- Fernando Szechtman, [*Clifford theory for infinite dimensional modules*](https://arxiv.org/pdf/1504.07319v3), [Communications in Algebra 45 (2017), 943–953](https://doi.org/10.1080/00927872.2016.1172604), author’s version arXiv:1504.07319v3, §3, Lemma 3.1 and Theorem 3.2(b) and proof (p. 5 of the arXiv version for the proof of (b)).
