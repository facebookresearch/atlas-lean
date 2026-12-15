# Player $B$ wins the domino game on $\mathbb{Z}^d$ exactly when $B$ wins on every finite box

Whether the second player wins the two-player domino game on the whole lattice is decided by the games on the finite
boxes $\{-n, \dots, n\}^d$: $B$ wins on $\mathbb{Z}^d$ exactly when $B$ wins on all of them.

**Lemma.** Let $d > 0$, let $(\mathcal{A}, \mathcal{F})$ be an SFT presentation on $\mathbb{Z}^d$, and let
$\Lambda_n = \{-n, \dots, n\}^d$. Then $B$ wins the [domino game](the-two-player-domino-game.md)
$\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ if and only if $B$ wins $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ for every $n \ge 1$.
Equivalently, since a player has a [winning strategy](winning-strategies-and-winning-positions.md) exactly when the game
is winning for that player, $A$ has a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$ if and only if $A$ has
a winning strategy in $\Gamma(\mathcal{A}, \mathcal{F}, \Lambda_n)$ for some $n \ge 1$.

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)
- [A player has a winning strategy in the domino game exactly when the game is winning for that player](winning-strategies-and-winning-positions.md)

## Proof depends on

- [A player has a winning strategy in the domino game exactly when the game is winning for that player](winning-strategies-and-winning-positions.md)

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Lemma 1 in Section 3.1 (Membership), with the numbering of that version.
