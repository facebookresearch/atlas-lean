# A translate is isomorphic to the twisted module

Let $F$ be a [field](../../../../Algebra/rings-and-fields/field.md), $N$ a [normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md) of a [group](../../../../GroupTheory/group-basics/group.md) $G$, $V$ an [irreducible](../../../../Algebra/modules/simple-module.md) $FG$-module, and $W$ an irreducible $FN$-[submodule](../../../../Algebra/modules/submodule.md) of $V$, with $FN$ acting by restriction. For $g \in G$, write $W^g$ for the $FN$-module with underlying $F$-vector space $W$ and $N$-action $x \cdot w = (g x g^{-1}) w$ for $x \in N$ and $w \in W$. For $g \in G$, write $g^{-1}W = \{g^{-1} \cdot v : v \in W\}$ for the $g^{-1}$-translate of $W$ inside $V$. Then $g^{-1}W \cong_{FN} W^g$ as $FN$-modules for every $g \in G$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Inertia group of a module](inertia-group.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Inertia group of a module](inertia-group.md)

## Expansion

- Define the group algebra $FG$ of an arbitrary group $G$ over a field $F$, and $FG$-modules.
- Prove that $w \mapsto g^{-1}w$ is an $FN$-isomorphism $W^g \to g^{-1}W$ (Szechtman, proof of Theorem 3.2(c)).

## Sources

- Fernando Szechtman, [*Clifford theory for infinite dimensional modules*](https://arxiv.org/pdf/1504.07319v3), [Communications in Algebra 45 (2017), 943–953](https://doi.org/10.1080/00927872.2016.1172604), author’s version arXiv:1504.07319v3, §3, Lemma 3.1 and proof of Theorem 3.2(c) (p. 5 of the arXiv version for the proof).
