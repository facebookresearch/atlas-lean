# Space of ends of a finitely generated group

The space of ends $\operatorname{Ends}(G, S)$ of a finitely generated group $G$ with finite generating set $S$ is the inverse limit of connected components of complements of finite subsets in $\operatorname{Cay}(G, S)$, and its cardinality $e(G, S) = |\operatorname{Ends}(G, S)|$ counts the distinct directions to infinity.

Let $G$ be a finitely generated group and let $S \subseteq G$ be a finite generating set. Write $X = \operatorname{Cay}(G, S)$ for the locally finite Cayley graph (or its geometric realization as a locally compact geodesic space). For each finite subset $K \subseteq G$, let $\pi_0(X \setminus K)$ denote the set of connected components of the induced subgraph on $G \setminus K$.

**Definition.** The **space of ends** of $(G, S)$ is the inverse limit

$$
\operatorname{Ends}(G, S) = \varprojlim_{K \subseteq G \text{ finite}} \pi_0(X \setminus K),
$$

equipped with the inverse-limit topology from the discrete spaces $\pi_0(X \setminus K)$. Equivalently, $\operatorname{Ends}(G, S)$ is the set of equivalence classes of proper continuous rays (or infinite simple vertex rays) in $X$, where two proper rays $r_1, r_2$ are equivalent if for every finite set $K \subseteq G$ their tails eventually lie in the same connected component of $X \setminus K$.

The **number of ends** of $(G, S)$ is the cardinality $e(G, S) = |\operatorname{Ends}(G, S)| \in \mathbb{N} \cup \{\infty\}$. For a finite group $G$, choosing $K = G$ yields $\operatorname{Ends}(G, S) = \emptyset$ and $e(G, S) = 0$. Left multiplication of $G$ on $\operatorname{Cay}(G, S)$ induces a continuous action of $G$ by homeomorphisms on $\operatorname{Ends}(G, S)$.

## Depends on

- [Cayley graph path metric and word metric equivalence](cayley-graph-path-metric-and-word-metric.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Graph rays](../../../../GraphTheory/paths-cycles-connectivity/rays-and-ends-of-infinite-graphs/is-ray.md)
- [Ends of locally compact spaces](../../../../Topology/compactness/ends-of-locally-compact-spaces.md)

## Proof depends on

None.

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter I.8, Definition I.8.27.
- John Meier, *Groups, Graphs and Trees: An Introduction to the Geometry of Infinite Groups*, London Mathematical Society Student Texts 73, Cambridge University Press, 2008, [DOI 10.1017/CBO9781139167505](https://doi.org/10.1017/CBO9781139167505), Chapter 11.
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Section 8.2.
