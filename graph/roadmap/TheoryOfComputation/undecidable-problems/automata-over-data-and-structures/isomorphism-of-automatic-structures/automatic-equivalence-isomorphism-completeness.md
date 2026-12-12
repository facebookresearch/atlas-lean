# Isomorphism of automatic equivalence structures is Π⁰₁-complete

Consider the set of pairs of automatic presentations $P_1,P_2$ describing isomorphic equivalence structures. Here each presentation specifies a regular domain $D_i$ and a synchronously recognizable equivalence relation $E_i$ on it; isomorphism means that some bijection $f:D_1\to D_2$ satisfies $xE_1y\iff f(x)E_2f(y)$ for all $x,y\in D_1$. This set is $\Pi^0_1$-complete under computable many-one reductions: it is co-recursively enumerable, and every co-recursively enumerable set reduces to it. In particular the isomorphism problem is undecidable.

## Proof sketch

For the upper bound, compare the two class-size profiles. Each value is computable from its presentation, and isomorphism is equality of the two values for *every* class size, including $\aleph_0$. For hardness, Kuske, Liu and Lohrey keep the second presentation fixed: isomorphism to their single automatically presentable structure $\mathcal E_{\mathrm{Good}}$ is already $\Pi^0_1$-hard.

## Depends on

- [Automatic structures and their isomorphism problem](automatic-structure.md)
- [Equivalence relation](../../../../Order/ordered-sets/equivalence-relation.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Computable many-one reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Co-recognizability](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Class-size profiles characterize isomorphism](isomorphism-by-class-size-profile.md)
- [Computing the number of classes of a given size](computing-class-size-multiplicities.md)
- [Hardness of isomorphism to one automatic equivalence structure](fixed-equivalence-structure-isomorphism-hardness.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures*](https://doi.org/10.1109/LICS.2010.10), LICS 2010, pp. 160–169, Corollary 3.12. The direct proof using equivalence-class sizes is in [arXiv:1001.2086v1](https://arxiv.org/abs/1001.2086v1), §3, Theorem 5, and in §3 of the authors' [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), pp. 5103–5151.
