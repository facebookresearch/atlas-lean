# Reduced homology of the independence complexes of paths and cycles

Let $K$ be a field. For a finite simple graph $G$ let $\operatorname{Ind}(G)$ be the family of all independent sets of vertices of $G$, including the empty set; it is closed under subsets. Let $\tilde H_j(\operatorname{Ind}(G);K)$ be its reduced simplicial homology, the homology of the augmented chain complex that has a basis element in degree $|M|-1$ for each $M\in\operatorname{Ind}(G)$.

For $p\ge1$ let $P_p$ be the path with $p$ vertices and $p-1$ edges, and let $P_0$ be the empty graph. Let $C_n$ be the cycle with $n\ge3$ vertices.

1. For $k\ge0$: $\tilde H_j(\operatorname{Ind}(P_{3k});K)$ is $K$ for $j=k-1$ and $0$ for all other $j$; $\tilde H_j(\operatorname{Ind}(P_{3k+1});K)=0$ for all $j$; and $\tilde H_j(\operatorname{Ind}(P_{3k+2});K)$ is $K$ for $j=k$ and $0$ for all other $j$.
2. For $m\ge1$: $\tilde H_j(\operatorname{Ind}(C_{3m});K)$ is $K^2$ for $j=m-1$, $\tilde H_j(\operatorname{Ind}(C_{3m+1});K)$ is $K$ for $j=m-1$, and $\tilde H_j(\operatorname{Ind}(C_{3m+2});K)$ is $K$ for $j=m$. For all other $j$ these groups are $0$.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Expansion

A good expansion has a page for the long exact sequence of a vertex $v$, which compares $\operatorname{Ind}(G)$ with the independence complexes of $G$ without $v$ and of $G$ without $v$ and its neighbours. The path is treated with its third vertex, the cycle with any vertex.

## Sources

- D. N. Kozlov, "Complexes of directed trees", *Journal of Combinatorial Theory, Series A* 88 (1999), 112–122, <https://doi.org/10.1006/jcta.1999.2984>, Propositions 4.6 and 5.2, for the homotopy types of these complexes.

The statement for homology and its proof are derived here.
