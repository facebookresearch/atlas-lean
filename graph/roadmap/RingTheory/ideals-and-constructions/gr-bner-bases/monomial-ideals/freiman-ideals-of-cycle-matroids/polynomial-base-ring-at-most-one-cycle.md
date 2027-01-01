# At most one cycle gives a polynomial base ring

Let $G$ be a finite simple graph with at most one cycle in total, and let $K$ be a field. Write $E(G)$ for the edge set and $\mathcal B(G)$ for the set of inclusion-maximal acyclic subsets of $E(G)$. In $S=K[x_e:e\in E(G)]$, set $u_B=\prod_{e\in B}x_e$ for $B\in\mathcal B(G)$, taking the empty product to be $1$, and let $I_G=(u_B:B\in\mathcal B(G))$ be the spanning-forest ideal. Set $\mathfrak m=(x_e:e\in E(G))$ and $F(I_G)=\bigoplus_{q\ge 0}I_G^q/\mathfrak m I_G^q$, using ordinary powers with $I_G^0=S$. The graded $K$-algebra homomorphism $K[y_B:B\in\mathcal B(G)]\to F(I_G)$ sending the degree-one variable $y_B$ to $u_B+\mathfrak m I_G$ is an isomorphism. If $G$ is acyclic, then $\mathcal B(G)=\{E(G)\}$. If $C\subseteq E(G)$ is the edge set of the unique cycle, then $\mathcal B(G)=\{E(G)\setminus\{e\}:e\in C\}$.

## Depends on

- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [The spanning-forest ideal of a finite simple graph](spanning-forest-ideal.md)

## Proof depends on

- [Spanning tree](../../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Sources

- Jürgen Herzog, Takayuki Hibi and Guangjun Zhu, “The relevance of Freiman’s theorem for combinatorial commutative algebra”, Mathematische Zeitschrift 291 (2019), 999–1014, doi:10.1007/s00209-018-2200-4; arXiv:1801.05129v1, Section 1, fiber-cone presentation, p. 3; proof of Lemma 2.7, p. 11; proof of Theorem 2.5, (b) to (c), p. 13.
