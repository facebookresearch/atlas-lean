# First-order interpretations preserve bounded merge-width

Fix a first-order formula $\varphi(x,y)$ in the language of graphs. For each nonempty finite simple graph $G$, keep its vertex set and join distinct $u,v$ in $\varphi(G)$ exactly when

$$
G\models\varphi(u,v)\lor\varphi(v,u).
$$

If $\mathcal C$ has bounded merge-width, then so does $\{\varphi(G):G\in\mathcal C\}$. This is a one-dimensional interpretation on the original vertices, not an interpretation on tuples or a quotient. The symmetrization makes the edge rule independent of the order of its endpoints; equivalently, apply the theorem to the symmetric formula $\varphi(x,y)\lor\varphi(y,x)$.

## Proof idea

Let $q$ be the quantifier rank of the formula. Along a construction sequence for the input graph, group vertices that have the same one-vertex local type with distance-rank parameters $(2,q)$. These partitions coarsen. For pairs far apart in the current structure, the two endpoint types determine the truth of the final edge formula. Pairs close together in the current structure can therefore be put in the resolved set; a bound on input width at a larger radius bounds how many type classes are reached. This gives the required merge sequence for the interpreted graph.

The radius comparison in Lemma 6.1 is stated with input radius $r(\rho+1)$, where $r$ is the output radius and $\rho=\rho(2,q)$ is the distance-rank radius of Section 4.2. The distance sum in the proof of Claim 6.1 is instead $r\rho+\rho$. For the class conclusion one may take the larger of these two radii: it depends only on $r$ and $q$, and the hypothesis bounds merge-width there.

## Remarks

In particular this applies to interpretations of bounded-expansion classes. The source also proves the transduction form (Corollary 1.13), which permits a fixed finite collection of unary colors before interpreting and an induced subgraph afterwards.

## Depends on

- [Radius-$r$ merge-width](../merge-width.md)
- [One-dimensional first-order interpretations](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Merge sequences and their radius-$r$ width](../merge-width.md)

## Expansion

State the graph-to-binary-structure correspondence (Lemma 5.2) and the local-type transfer in Lemma 6.1. Its proof needs the composition of local types of far-apart vertices (Lemma 4.14), their preservation under construction steps (Lemma 4.23), and the bound on the number of reachable types (Claim 6.1).

## Sources

- Jan Dreier and Szymon Toruńczyk, [“Merge-width and First-Order Model Checking,” STOC 2025](https://doi.org/10.1145/3717823.3718259), pp. 1944–1955. [Full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Theorem 1.12, Corollary 1.13, and Section 6, Lemma 6.1 and Claims 6.1–6.4 (pp. 33–35).
