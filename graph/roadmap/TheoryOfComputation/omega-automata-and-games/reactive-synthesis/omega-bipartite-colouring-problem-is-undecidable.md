# The ω bipartite colouring problem is undecidable

No algorithm decides whether a colouring of the quarter plane with finitely many colours can avoid given forbidden diagonal, horizontal and vertical patterns and start with an allowed colour.

Let $C$ be a finite set of colours. An *$\omega$ bipartite colouring* is a map $f \colon \mathbb N \times \mathbb N \to C$, with initial colour $f(1, 1)$. Its diagonal, horizontal and vertical patterns are the pairs $(f(x, y), f(x+1, y+1))$, $(f(x, y), f(x+1, y))$ and $(f(x, y), f(x, y+1))$. A *colouring constraint* $(C_i, DP, VP, HP)$ consists of a set $C_i$ of initial colours and sets $DP$, $VP$, $HP$ of forbidden diagonal, vertical and horizontal patterns; $f$ satisfies it if $f(1, 1) \in C_i$ and no pattern of $f$ is forbidden. The *$\omega$ bipartite colouring problem* asks, given $C$ and a colouring constraint, whether some $\omega$ bipartite colouring satisfies it.

**Theorem.** The $\omega$ bipartite colouring problem is undecidable.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source introduces the problem as a variation of the standard tiling problem, states that it is undecidable and that the $\omega$ Post correspondence problem ([the infinite Post correspondence problem](../../undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem.md)) reduces to it, and gives no proof. A good expansion writes out that reduction and links the undecidability of the infinite Post correspondence problem.

## Sources

- P. Hannibal, "(Un)Decidability Bounds of the Synthesis Problem for Petri Games", in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, 2023, pp. 115–131, doi:10.4204/EPTCS.390.8; read as arXiv:2310.01000v1, <https://arxiv.org/abs/2310.01000v1>: Section 4, Definition 4.1 and the paragraph introducing the problem.
