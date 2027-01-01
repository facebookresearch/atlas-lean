# Guarded labels on the endpoints of grid edges

Let $(C,H,V)$ be a grid tiling system. Use binary relation symbols $F,G$ and a distinct unary symbol $P_c$ for each $c\in C$. On a nonempty domain $X$, let $E$ be the set of all endpoints of edges of either relation, including both endpoints of each directed edge.

For each pair of distinct tiles $c,d$ take the clause $\forall x\,(P_c(x)\to\neg P_d(x))$. For $(R,D)=(F,H),(G,V)$ take the clause

$$
\forall x y\,\left(R(x,y)\to
\bigvee_{(c,d)\in D}(P_c(x)\land P_d(y))\right),
$$

using $\neg R(x,y)$ in place of the disjunction if $D$ is empty. The conjunction of these clauses is equality-free and guarded with two variable names when the displayed two-name blocks are allowed.

The clauses hold exactly when the unary predicates are pairwise disjoint, each element of $E$ has a label, and the resulting unique labelling on $E$ respects $H$ on $F$-edges and $V$ on $G$-edges. Elements outside $E$ need not have a label. For $C=\varnothing$ the clauses require both relations to be empty.

## Depends on

- [Guarded fragment of first-order logic](guarded-fragment.md)
- [Grid tiling system](grid-tiling-system.md)
- A unary predicate denotes a subset of the domain. A binary relation denotes a set of ordered pairs, with loops allowed.

## Proof depends on

- A universal implication tests its consequent on each tuple satisfying the guard. A nonempty finite disjunction holds exactly when one of its disjuncts holds.

## Expansion

Check the quantifier block convention against the source. Bind both names at once in the edge clauses. Distinguish the empty relation of allowed pairs from an empty collection of exclusion clauses.

## Sources

- E. Grädel, *On the restraining power of guards*, DOI 10.2307/2586808, for the grid reduction. The formulation here follows directly from the tiling and guard conditions.
