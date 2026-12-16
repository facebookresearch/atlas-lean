# Finite Cayley graphs are vertex-transitive

For any finite group $G$ and any symmetric identity-free subset $S \subseteq G \setminus \{1\}$, left multiplication induces a transitive embedding of $G$ into the automorphism group of the undirected Cayley graph $\mathrm{Cay}(G, S)$, so every finite Cayley graph is vertex-transitive.

Let $G$ be a finite group and let $S \subseteq G \setminus \{1\}$ be a symmetric subset ($S = S^{-1}$). The undirected simple Cayley graph $\mathrm{Cay}(G, S)$ has vertex set $G$ and edge set $\{\{x, xs\} : x \in G,\ s \in S\}$ (equivalently, vertices $u \ne v$ are adjacent if and only if $u^{-1} v \in S$). For each $g \in G$, define the left-translation map $L_g : G \to G$ by $L_g(x) = gx$.

Then every $L_g$ is a graph automorphism of $\mathrm{Cay}(G, S)$, the assignment $g \mapsto L_g$ is an injective group homomorphism $G \hookrightarrow \mathrm{Aut}(\mathrm{Cay}(G, S))$, and the image acts regularly (in particular transitively) on $G$. Consequently, $\mathrm{Cay}(G, S)$ is a vertex-transitive $|S|$-regular simple graph.

Note that $S$ need not generate $G$ and may be empty (giving the edgeless graph on $G$, which is still vertex-transitive). Symmetry $S = S^{-1}$ ensures the adjacency relation is symmetric, and $1 \notin S$ ensures the graph is loopless.

## Depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/cayley-graphs-and-digraphs/directed-cayley-graph.md)
- [Vertex-transitive graph](../../../GraphTheory/algebraic-graph-theory/part-02/is-vertex-transitive.md)

## Proof depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/cayley-graphs-and-digraphs/directed-cayley-graph.md)
- [Vertex-transitive graph](../../../GraphTheory/algebraic-graph-theory/part-02/is-vertex-transitive.md)

## Sources

- C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer (2001), Lemma 3.7.1, [DOI: 10.1007/978-1-4613-0163-9](https://doi.org/10.1007/978-1-4613-0163-9).
- N. Biggs, *Algebraic Graph Theory*, Cambridge University Press (1974; 2nd ed. 1993), Chapter 16, [DOI: 10.1017/cbo9780511608704](https://doi.org/10.1017/cbo9780511608704).
