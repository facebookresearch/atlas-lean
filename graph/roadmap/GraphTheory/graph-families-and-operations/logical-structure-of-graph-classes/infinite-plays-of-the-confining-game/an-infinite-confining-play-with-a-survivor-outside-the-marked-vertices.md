# An infinite confining play with a survivor outside the marked vertices

Fix $r\in\mathbb N$, let $\varphi_k$ be the sentences of [the first-order description of the confining game](the-confining-game-is-first-order.md), and let $\mathbb M$ be a nonempty simple undirected graph with these two properties:

- $\mathbb M\models\neg\varphi_k$ for every $k\ge1$;
- every countable family of first-order formulas in one free variable, with parameters from $V(\mathbb M)$, any finitely many of which are satisfied together in $\mathbb M$, is satisfied by one vertex of $\mathbb M$.

Then there are an infinite legal play $(c_1,s_1,c_2,s_2,\dots)$ of the radius-$r$ [confining game](../flipper-game-stability/confining-game-with-definable-separation.md) on $\mathbb M$ in which every arena $A_i$ has at least two vertices, a countable elementary subgraph $M$ of $\mathbb M$ with $c_i\in V(M)$ for every $i$ and $V(M)=\{s_1,s_2,\dots\}$, and a vertex $v\in V(\mathbb M)\setminus V(M)$ that lies in every arena $A_i$.

The second property holds in every ultrapower of a nonempty graph by a non-principal ultrafilter on $\mathbb N$.

## Depends on

- [The confining game is described by first-order formulas](the-confining-game-is-first-order.md)
- [The confining game with quantifier-free definable separation](../flipper-game-stability/confining-game-with-definable-separation.md)

## Proof depends on

- [Downward Löwenheim–Skolem](../../../../Logic/model-theory/categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/exists-elementary-substructure-card-le-o.md), for countable elementary subgraphs containing a countable set
- [Tarski–Vaught elementary chain theorem](../../../../Logic/model-theory/categoricity-and-stability/elementary-chains-and-their-unions/to-elementary-embedding.md), for the union of the chain
- [Separation over a larger marked set, and isolating a marked vertex](marked-vertices-and-larger-marked-sets-in-separation.md), item 2, for $v\notin V(M)$
- [Countably indexed ultrapowers are $\aleph_1$-saturated](../../../../Logic/model-theory/categoricity-and-stability/diagonal-embeddings-into-ultrapowers/exists-realize-of-forall-exists.md), for the remark on ultrapowers

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
