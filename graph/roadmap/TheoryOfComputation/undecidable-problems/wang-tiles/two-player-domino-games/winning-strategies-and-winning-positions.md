# A player has a winning strategy in the domino game exactly when the game is winning for that player

In the two-player domino game, having a winning strategy and being the player for whom the starting position is winning
come to the same thing, for either player.

**Lemma.** Let $d > 0$, let $E \subseteq \mathbb{Z}^d$ and let $(\mathcal{A}, \mathcal{F})$ be an SFT presentation on $\mathbb{Z}^d$. In
the [domino game](the-two-player-domino-game.md) $\Gamma(\mathcal{A}, \mathcal{F}, E)$, player $A$ has a winning strategy if and
only if the starting position $(\emptyset, A)$ is winning for $A$, and player $B$ has a winning strategy if and only if
$(\emptyset, A)$ is winning for $B$. In particular exactly one of the two players has a winning strategy.

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)

## Proof depends on

None.

## Proof outline

The domino game is an open game for $A$: when $A$ wins, a final position has occurred after finitely many moves. For
open games, Evans and Hamkins show that the positions with an ordinal value, which are the positions winning for $A$
here, are exactly those from which $A$ can force a win: from such a position $A$ plays so as to lower the value at
each of its moves, $B$ cannot move to a position of higher value or of no value, and as ordinals admit no infinite
strictly decreasing sequence the value reaches $0$, a final position. From a position with no value, $B$ plays so as
to keep the position without value, which $A$ cannot change, so no final position ever occurs, a win for $B$. Two
winning strategies, one for each player, cannot both exist, since playing them against each other gives a play that
both win.

## Sources

- C. D. A. Evans and J. D. Hamkins, "Transfinite game values in infinite chess", *Integers* 14 (2014), paper G2; read in arXiv:1302.4377v2: Section 1 (Game values and the omega one of chess), Definition 1 and the paragraph after it ("The fundamental observation of game values is that the positions having an ordinal value are precisely the positions that are winning for white"), stated there for every open game.
- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: the last sentence of Section 2.4 (Game theory), "It is easy to see that $\rho \in \{A, B\}$ has a winning strategy if and only if the initial position is a winning position for $\rho$.", with the numbering of that version; the source cites Evans and Hamkins as its reference [5] for game values.
