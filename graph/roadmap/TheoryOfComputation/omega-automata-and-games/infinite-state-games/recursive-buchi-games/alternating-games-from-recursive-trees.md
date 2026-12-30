# Alternating Büchi games from recursive trees

Let $T$ be a rooted recursive tree: a decidable, prefix-closed subset of $\mathbb N^{<\mathbb N}$ containing the empty sequence, with edges from each node to its one-entry extensions in $T$. An infinite branch is a sequence $b:\mathbb N\to\mathbb N$ whose prefix of length $k$ lies in $T$ for every $k\in\mathbb N$.

For each $p\in\{0,1\}$ define a recursive Büchi game $G_p(T)$ starting at the root of $T$. Add a fresh vertex $z$ and an edge $(u,z)$ for every $u\in T\cup\{z\}$, retaining the tree edges. Replace each edge $(u,v)$ in this enlarged graph by the two edges $(u,e_{u,v})$ and $(e_{u,v},v)$ through a distinct fresh subdivision vertex $e_{u,v}$. These are all the edges of the game.

Player $p$ owns every vertex in $T\cup\{z\}$, and player $1-p$ owns every subdivision vertex. Thus every edge changes the owner of the current vertex. When $p=0$, the accepting set is exactly $T$; when $p=1$, it is exactly $\{z,e_{z,z}\}$. Each vertex has a successor, even if it represents a leaf of $T$. The subdivision vertices have one successor each, and the two vertices $z,e_{z,z}$ form a cycle with no edge leading out of it.

The construction is uniform in a decider for $T$: encode original nodes, the fresh vertex, and subdivision vertices by disjoint tags. A subdivision vertex is valid precisely when its encoded endpoints form an edge of the enlarged graph, which can be checked using the tree decider and the one-entry extension test.

## Depends on

- [Recursive Büchi games and their winner problem](recursive-buchi-game.md)

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [Multi-Buffer Simulations for Trace Language Inclusion](https://arxiv.org/html/1609.04098v1), GandALF 2016, *Electronic Proceedings in Theoretical Computer Science* 226, §4, proof of Theorem 6, the constructions of the games for $S_i$ and $T_i$.
