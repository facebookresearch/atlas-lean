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

Build the positions winning for $A$ in stages indexed by ordinals: stage $0$ holds the final positions, and a position
enters at the first stage at which its defining condition holds of the earlier stages.

- If $(\emptyset, A)$ is winning for $A$, let $A$ always move, from a position of $A$ that is winning for $A$ at a
  positive stage, to a position of an earlier stage. Every move of $B$ from a winning position for $A$ also leads to
  an earlier stage, so along any play in which $A$ follows this strategy the stages strictly decrease; as ordinals
  admit no infinite strictly decreasing sequence, the play reaches stage $0$, a final position, after finitely many
  moves, and $A$ wins.
- If $(\emptyset, A)$ is winning for $B$, that is, not winning for $A$, then from a position $(p, B)$ not winning for $A$
  some move of $B$ leads to a position not winning for $A$, or $(p, B)$ would enter the set; and from a position
  $(p, A)$ not winning for $A$ every move of $A$ leads to a position not winning for $A$. Let $B$ always choose such a
  move. Positions not winning for $A$ are not final, so no final position occurs in a play in which $B$ follows this
  strategy, and $B$ wins.
- No game has winning strategies for both players: playing them against each other gives one play that both win,
  while a play is won by $A$ exactly when a final position occurs.

The three facts together give both equivalences.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: the last sentence of Section 2.4 (Game theory), "It is easy to see that $\rho \in \{A, B\}$ has a winning strategy if and only if the initial position is a winning position for $\rho$.", with the numbering of that version.
