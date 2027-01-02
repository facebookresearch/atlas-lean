# A finite graph of maximum degree at most k is an induced subgraph of a k-regular graph

Let $k\ge0$ be an integer and let $G$ be a finite simple graph with vertex set $V$ in which every vertex has degree at most $k$. Let $H$ be the graph with the vertex set $V\times\{0,1\}^k$ in which $(v,x)$ and $(w,y)$ are adjacent if

- $x=y$ and $v$ is adjacent to $w$ in $G$, or
- $v=w$, and $x$ and $y$ differ in exactly one coordinate $i$, with $1\le i\le k-\deg_G(v)$.

Then $H$ is a finite simple graph in which every vertex has degree $k$, and $v\mapsto(v,0)$ is an isomorphism from $G$ onto the subgraph of $H$ induced on $V\times\{0\}$. So $G$ is an induced subgraph of a $k$-regular graph with $2^k|V|$ vertices.

The graph $G$ may be empty or disconnected, and $H$ need not be connected.

## Depends on

- [An irreflexive symmetric relation](../../graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md), for simple graphs

## Proof depends on

None.

## Expansion

- Source check: find a place in a textbook on graph theory for the statement, and cite it with an exact locator.

## Sources

- The statement in this form and its proof are derived here.
