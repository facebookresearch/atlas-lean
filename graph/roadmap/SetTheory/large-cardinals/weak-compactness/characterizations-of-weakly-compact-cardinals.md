# Characterizations of weakly compact cardinals

For every uncountable cardinal $\kappa$ the following are equivalent:

1. $\kappa$ is [weakly compact](../is-weakly-compact.md): $\kappa \to (\kappa)^2_2$.
2. $\kappa$ is [inaccessible](../../cardinal-arithmetic/strongly-inaccessible-cardinal.md) and has the linear order property: every linear order of cardinality $\kappa$ has a subset of order type $\kappa$ or of the reverse order type $\kappa^*$.
3. $\kappa$ is inaccessible and has the [tree property](tree-property.md).
4. $\kappa \to (\kappa)^2_\lambda$ for every cardinal $\lambda$ with $1 < \lambda < \kappa$, in the notation of the [partition relation for cardinals](../../infinitary-combinatorics/partition-relations-for-infinite-cardinals/partition-relation.md).

In particular every weakly compact cardinal is inaccessible. Monk proves (i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (i). For (i) ⇒ (ii) he obtains regularity from a colouring of pairs that separates the pieces of a short partition into small sets, the strong limit property from the negative relation $2^\lambda \not\to (\lambda^+, \lambda^+)^2$, and the linear order property by comparing a linear order with a well-order. The implication (ii) ⇒ (iii) holds for every regular $\kappa$: a $\kappa$-tree is linearly ordered by its tree order together with a well-order at the first difference of incomparable nodes, and a subset of order type $\kappa$ or $\kappa^*$ yields a chain of size $\kappa$. For (iii) ⇒ (iv) a colouring $F : [\kappa]^2 \to \lambda$ is turned into a tree of sequences $t_\alpha$ with $F(\{\beta, \alpha\}) = t_\alpha(\operatorname{dom} t_\beta)$ whenever $t_\beta \subset t_\alpha$; its levels have at most $\lambda^{|\xi|} < \kappa$ elements by inaccessibility, and a branch of size $\kappa$ yields a homogeneous set.

## Depends on

- [Weakly compact cardinal](../is-weakly-compact.md)
- [Strongly inaccessible cardinal](../../cardinal-arithmetic/strongly-inaccessible-cardinal.md)
- [Linear order property](linear-order-property.md)
- [Tree property](tree-property.md)
- [Partition relation for cardinals](../../infinitary-combinatorics/partition-relations-for-infinite-cardinals/partition-relation.md)

## Proof depends on

- [Weak compactness in partition notation](is-weakly-compact-iff-partition-relation.md)
- [Weakly compact cardinals are inaccessible](is-inaccessible.md)
- [Linear orders at a weakly compact cardinal](has-linear-order-property.md)
- [Weak compactness from partition relations](is-weakly-compact-of-forall-partition-re.md)
- A linearization of a $\kappa$-tree at regular $\kappa$ with the chain extraction property for monotone sequences of length $\kappa$.
- The tree of sequences for a pair colouring at inaccessible $\kappa$, with its level bounds and homogeneous set of size $\kappa$ from a branch of size $\kappa$.
- [No homogeneous set of size $\kappa^+$ for a colouring of pairs from $2^\kappa$](../../infinitary-combinatorics/partition-relations-for-infinite-cardinals/negative-partition-relation-at-two-to-the-kappa.md), for the strong limit property

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 26, the definitions of weak compactness, the tree property and the linear order property, Lemma 26.6 and Theorem 26.7 with its proof.
