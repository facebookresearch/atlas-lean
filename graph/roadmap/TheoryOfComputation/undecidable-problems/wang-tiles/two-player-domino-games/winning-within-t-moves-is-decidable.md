# Whether the first player can win the domino game within $T$ moves is decidable

Although every position of the two-player domino game on $\mathbb{Z}^d$ has infinitely many moves, it is decidable whether
the first player can force a win within a given number of moves.

**Theorem.** Let $d > 0$. There is an algorithm that, given an SFT presentation $(\mathcal{A}, \mathcal{F})$ on $\mathbb{Z}^d$ and
$T \in \mathbb{N}$, decides whether $A$ has a strategy in the [domino game](the-two-player-domino-game.md)
$\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ that wins within $T$ moves: in every play in which $A$ applies it, a final position
occurs after at most $T$ moves, counting the moves of both players, passes included. In particular this problem is
[decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Proof

Moves far from every coloured cell are interchangeable. Measure distances in $\mathbb{Z}^d$ by $d(i, j) = \sum_k |i_k - j_k|$
and suppose first that every pattern of $\mathcal{F}$ is connected. In the auxiliary game $\Gamma^\omega_T(\mathcal{A}, \mathcal{F})$ a
position is a finite list of patterns, the *boards*, and at turn $t$ the player to move passes, adds a tile at distance
at most $2^{T-t}$ from the support of one board, or opens a new board holding one tile at the origin; $A$ wins if a
pattern of $\mathcal{F}$ appears on some board within $T$ turns. This game has finitely many moves at each turn and at most
$T$ turns, so its winner is computable. Translating each play of $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ of length $T$ into a
play of $\Gamma^\omega_T(\mathcal{A}, \mathcal{F})$, a move farther than $2^{T-t}$ from every coloured cell opening a new board, keeps
the boards farther than $2^{T-t}$ apart, so a connected pattern of $\mathcal{F}$ appears in one play exactly when it appears
in the other. For patterns that are not connected, replace $2^{T-t}$ by $\delta \cdot 2^{T-t}$, where $\delta$ is the largest
diameter of a pattern of $\mathcal{F}$.

## Remarks

The source's claims beyond the statement above. Theorem 2 of the source: "The following problem is decidable: given
$(\mathcal{A}, \mathcal{F}, E)$ and $T \in \mathbb{N}$, does $A$ have a strategy to win the game $\Gamma(\mathcal{A}, \mathcal{F}, E)$ in $T$ moves or less?"

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Theorem 2 of Section 4 (Games with bounded time), with Lemmas 2 and 3 and the proof that follows them, with the numbering of that version.
