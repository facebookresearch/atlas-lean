# The ω bipartite coloring problem

Let $C$ be a finite set of colors. An *$\omega$ bipartite coloring* is a map $f$ that assigns a color $f(x, y) \in C$ to each pair $(x, y)$ of positive integers; its *initial color* is $f(1, 1)$. It induces three sets of pairs of colors, its *patterns*: the *diagonal* patterns $(f(x, y), f(x + 1, y + 1))$, the *horizontal* patterns $(f(x, y), f(x + 1, y))$ and the *vertical* patterns $(f(x, y), f(x, y + 1))$, for all pairs $(x, y)$. A *coloring constraint* $(C_i, DP, HP, VP)$ consists of a set $C_i \subseteq C$ of initial colors and three sets $DP, HP, VP \subseteq C \times C$ of forbidden diagonal, horizontal and vertical patterns. A coloring $f$ *satisfies* the constraint if $f(1, 1) \in C_i$ and no diagonal pattern of $f$ lies in $DP$, no horizontal pattern in $HP$ and no vertical pattern in $VP$. The *$\omega$ bipartite coloring problem* asks, given $C$ and a coloring constraint, whether some $\omega$ bipartite coloring satisfies the constraint.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Definition 4.1 and the problem defined after it (§4, p. 126). Conventions: the source writes the domain of a coloring as $\mathbb N^2$, with initial color $f(1, 1)$; the colorings it builds from strategies count rounds from $1$ (§4, pp. 126–128). <https://arxiv.org/abs/2310.01000v1>
