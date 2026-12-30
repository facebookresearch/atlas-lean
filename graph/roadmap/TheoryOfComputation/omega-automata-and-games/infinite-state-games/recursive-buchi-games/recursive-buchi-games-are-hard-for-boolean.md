# Solving recursive Büchi games is hard for Boolean combinations of Σ¹₁ sets

Let $B\Sigma^1_1$ be the class of subsets of $\mathbb N$ obtained by taking finite Boolean combinations of lightface $\Sigma^1_1$ sets. The winner problem for recursive Büchi games is $B\Sigma^1_1$-hard under computable many-one reductions: for every $A\in B\Sigma^1_1$ there is a total computable function $f:\mathbb N\to\mathbb N$ such that every $f(x)$ is a valid recursive Büchi game code and, for every $x\in\mathbb N$, player 0 has a winning strategy in the game coded by $f(x)$ if and only if $x\in A$. The strategy need not be computable. The reduction always produces codes satisfying the input promise, including on inputs outside $A$.

## Depends on

- [The analytical class $\Sigma^1_n$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma.md)
- [The analytical class $\Pi^1_n$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md)
- [Recursive Büchi games and their winner problem](recursive-buchi-game.md)

## Proof depends on

- [The synchronized product tests for a branch in one tree and none in the other](synchronized-tree-game-product.md)

## Expansion

Disjunctive normal form writes $A$ as $\bigcup_{i=1}^n(P_i\setminus Q_i)$ for some fixed $n\ge 1$, with each $P_i$ and $Q_i$ lightface $\Sigma^1_1$. In a term of the disjunction, intersect the positive sets to get $P_i$ and union the sets appearing negated to get $Q_i$. Finite intersections and unions preserve $\Sigma^1_1$: finitely many set witnesses can be coded as one, and a finite choice of disjunct can be made in the arithmetic part. An empty intersection is $\mathbb N$, an empty union is $\varnothing$, and the constantly false expression can be written as one term with $P_1=Q_1=\varnothing$.

For each $i$, apply Kleene's theorem to $P_i$ and $Q_i$. From $x$, the resulting reductions compute deciders for recursive trees $S_i(x)$ and $T_i(x)$ with infinite branches exactly when $x\in P_i$ and $x\in Q_i$, respectively. The synchronized product for these two trees is won by player 0 exactly when $x\in P_i\setminus Q_i$.

Take disjoint tagged copies of the $n$ products and add a fresh nonaccepting start vertex owned by player 0, with one edge to each product start and no other outgoing edges. After that first choice, play stays in the chosen product. The single initial move does not change an infinite Büchi outcome, so player 0 can win exactly when at least one product is winning. The tags and the component deciders give total deciders for the vertices, edges, ownership, and accepting set of the output game.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [Multi-Buffer Simulations for Trace Language Inclusion](https://arxiv.org/html/1609.04098v1), GandALF 2016, *Electronic Proceedings in Theoretical Computer Science* 226, [DOI 10.4204/EPTCS.226.15](https://doi.org/10.4204/EPTCS.226.15), §4, Theorem 6 and its proof (arXiv v1 numbering).
- Used in the proof: Kleene's recursive-tree hardness theorem, as invoked at the start of the [proof of Theorem 6 in §4](https://arxiv.org/html/1609.04098v1): each lightface $\Sigma^1_1$ set reduces computably to the existence of an infinite branch in a recursive tree.
