# A finitely presented group whose embeddable finitely presented groups are not recursively enumerable

There is a finitely presented group $G$ such that the set of finite presentations of groups that embed in $G$ is not recursively enumerable.

By Theorem 6.8 of the source, there exists a finitely presented group $G$ such that the set of all finite presentations $P$ for which $\overline{P}$ embeds in $G$ is not recursively enumerable. Here $\overline{P}$ is the group presented by $P$, and embeds means is isomorphic to a subgroup.

## Depends on

- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Uniform finite presentations encoding complements of recursively enumerable sets in torsion orders](uniform-finite-presentations-encoding-torsion-orders.md)

## Expansion

- Prove that there exists $n' \in \mathbb{N}$ such that $W_{n'}$ is [non-recursive](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (used without proof in Chiodo, arXiv:1002.2786v3, §6, proof of Theorem 6.8).
- Prove that, for every [group](../../../group-basics/group.md) $G$ and every integer $m \ge 2$, the [group presented](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) by $\langle t \mid t^m \rangle$ embeds in $G$ if and only if $G$ has an element of [order](../../../orders-and-spectra/element-orders/order-of-an-element.md) $m$ (used without proof in Chiodo, arXiv:1002.2786v3, §6, proof of Theorem 6.8).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Theorem 6.2, Theorem 6.8, Lemma 6.9, Theorem 6.10 and Lemma 6.11 of arXiv:1002.2786v3).
