# Labelled forests of bounded depth are well-quasi-ordered

Let $L$ be a finite set and $l\ge0$ an integer. Consider finite rooted forests whose nodes have labels in $L$ and levels at most $l$, where roots have level $1$ and a child of a node of level $i$ has level $i+1$. An **embedding** of $F$ in $F'$ is an injective map from the nodes of $F$ to those of $F'$ that preserves the labels, maps roots to roots, and maps the children of every node $v$ to children of the image of $v$. Write $F\le F'$ if there is one.

The relation $\le$ is reflexive, transitive and [well-quasi-ordered](well-quasi-orders-and-partially-well-ordered-set.md) on these forests, and it is decidable for finite forests given explicitly.

## Depends on

- [Well-quasi-ordered relations](well-quasi-orders-and-partially-well-ordered-set.md)

## Proof depends on

- [Finite multisets over a well-quasi-order are well-quasi-ordered](finite-multisets-over-a-well-quasi-order.md)
- [Dickson's lemma for finite products of well-quasi-orders](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Related results

- [Kruskal's tree theorem](../../../Logic/first-order-logic/term-rewriting/kruskal-s-tree-theorem.md), without a bound on the depth, for embeddings that need not map children to children

## Sources

The statement in this form and its proof are derived here.
