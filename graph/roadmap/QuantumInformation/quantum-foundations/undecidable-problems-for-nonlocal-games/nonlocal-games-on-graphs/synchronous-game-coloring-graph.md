# The 3-coloring graph associated with a synchronous game

Let $\mathcal G=(I,O,\lambda)$ be a synchronous game with $I=\{1,\ldots,n\}$, $O=\{1,\ldots,m\}$, $n\ge2$, and $m\ge3$. Put $D=\{(a,b,x,y)\in O^2\times I^2:\lambda(a,b,x,y)=0\}$. Let $D_{\rm end}$ consist of the tuples in $D$ with $a,b\in\{1,m\}$, and let $D_{\rm mid}$ consist of those with $2\le a,b\le m-1$. A grid in this construction has vertices indexed by $(i,j)\in\{1,2,3\}^2$, with two distinct vertices adjacent exactly when they agree in one coordinate.

Start with a triangle on $A,B,C$. For each $x\in I$ and $1\le r\le m-2$, take a fresh grid with vertices $v_{ijrx}$. Identify $v_{12rx}$ with $B$ for every such $(r,x)$, and identify $v_{32rx}$ with $v_{11,r+1,x}$ whenever $r<m-2$. The answer vertices are $\widehat v(1,x)=v_{111x}$, $\widehat v(a,x)=v_{21,a-1,x}$ for $2\le a\le m-1$, and $\widehat v(m,x)=v_{22,m-2,x}$.

For each $(r,x)$, attach a triangular prism: its two triangles have vertices $s_1,s_2,s_3$ and $t_1,t_2,t_3$, respectively, and its other edges are $s_i t_i$ for $1\le i\le3$. Identify $s_j$ with $v_{1jrx}$ for $1\le j\le3$ and $t_2$ with $A$. Add edges from $A$ to $v_{33rx}$ and from $C$ to $v_{21rx}$.

For each $(a,b,x,y)\in D_{\rm end}\cup D_{\rm mid}$, take a fresh grid with vertices $q_{ij}$. Identify $q_{11}$ with $\widehat v(a,x)$ and $q_{22}$ with $\widehat v(b,y)$; identify $q_{12}$ with $B$ for a tuple in $D_{\rm end}$ and with $C$ for a tuple in $D_{\rm mid}$. Add the edge from $A$ to $q_{33}$. For each remaining tuple in $D$, add an edge between $\widehat v(a,x)$ and $\widehat v(b,y)$. The graph $G_\lambda$ has the resulting vertex classes and the resulting undirected edges, with repeated edges counted once.

## Depends on

- [Synchronous two-prover games](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-provers-and-the-halting-problem/synchronous-two-prover-games.md)

## Proof depends on

None.

## Sources

- Samuel J. Harris, "Approximate quantum 3-colorings of graphs and the quantum Max 3-Cut problem", Communications in Mathematical Physics 407(5):91 (2026), doi:10.1007/s00220-026-05585-6; arXiv:2412.19405v1, Section 3, equations (3.1)–(3.5), p. 14.
