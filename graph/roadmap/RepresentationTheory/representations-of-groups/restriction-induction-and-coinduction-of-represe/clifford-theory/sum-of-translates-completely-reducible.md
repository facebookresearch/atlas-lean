# Sum of translates is completely reducible

Let $F$ be a [field](../../../../Algebra/rings-and-fields/field.md), $G$ a [group](../../../../GroupTheory/group-basics/group.md), $N$ a [normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md) of $G$, and $V$ an [irreducible](../../../../Algebra/modules/simple-module.md) $FG$-module. Here $FG$ and $FN$ are the [group algebras](../../representations-as-modules-over-monoid-algebras/monoid-algebra.md) of $G$ and $N$ over $F$, and every [module](../../../../Algebra/modules/module.md) is a left module. Suppose $V$ contains an irreducible $FN$-[submodule](../../../../Algebra/modules/submodule.md) $W$, with $FN$ acting by restriction. For $g \in G$, write $gW = \{g \cdot v : v \in W\}$ for the $g$-translate of $W$ inside $V$. Then $V = \sum_{g \in G} gW$ as $FN$-modules, and $V$ is a [completely reducible](../../../../Algebra/modules/simple-and-semisimple-modules/complements.md) $FN$-module.

## Depends on

- [Semisimple modules and complements](../../../../Algebra/modules/simple-and-semisimple-modules/complements.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Semisimplicity and the sum of all simple submodules](semisimple-iff-sum-of-simple-submodules.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Monoid algebra and group algebra](../../representations-as-modules-over-monoid-algebras/monoid-algebra.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Restriction of a group representation to a subgroup](restriction-to-a-subgroup.md)

## Proof depends on

- [Semisimplicity and the sum of all simple submodules](semisimple-iff-sum-of-simple-submodules.md)
- [A translate is isomorphic to the twisted module](translate-isomorphic-to-twist.md)

## Sources

- Fernando Szechtman, [*Clifford theory for infinite dimensional modules*](https://arxiv.org/pdf/1504.07319v3), [Communications in Algebra 45 (2017), 943–953](https://doi.org/10.1080/00927872.2016.1172604), author’s version arXiv:1504.07319v3, §3, Theorem 3.2(a) and proof (p. 5 of the arXiv version).
