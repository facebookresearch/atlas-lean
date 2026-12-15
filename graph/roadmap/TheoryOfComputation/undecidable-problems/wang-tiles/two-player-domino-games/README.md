# Two-player domino games

In the two-player domino game, two players take turns colouring cells of the grid $\mathbb{Z}^d$, the first trying to create
a pattern from a finite forbidden set and the second trying to avoid one forever: a two-player version of the domino
problem for subshifts of finite type, of which [Wang tiles](../wang-tiles-and-valid-tilings.md) are an instance. For
$d \ge 2$, deciding whether the first player wins is $\Sigma^0_1$-complete, by a reduction from the emptiness of subshifts
of finite type, while deciding whether the first player wins within a given number of moves is decidable. When the
turn order is a balanced word in which the first player moves with frequency $f_A$, the problem is undecidable for
$d \ge 2$ if $0 < f_A \le 1/2$, and decidable for every $d$ if $f_A = 0$ or $f_A > 1/2$.

- [The two-player domino game](the-two-player-domino-game.md)
- [A player has a winning strategy in the domino game exactly when the game is winning for that player](winning-strategies-and-winning-positions.md)
- [Player $B$ wins the domino game on $\mathbb{Z}^d$ exactly when $B$ wins on every finite box](b-wins-on-the-lattice-iff-b-wins-on-every-box.md)
- [The domino game problem on $\mathbb{Z}^d$ is in $\Sigma^0_1$](the-domino-game-problem-is-in-sigma01.md)
- [Emptiness of a subshift of finite type reduces to the domino game](emptiness-reduces-to-the-domino-game.md)
- [Deciding the winner of the two-player domino game is $\Sigma^0_1$-complete in dimension at least 2](the-domino-game-problem-is-sigma01-complete.md)
- [Whether the first player can win the domino game within $T$ moves is decidable](winning-within-t-moves-is-decidable.md)
- [Non-alternating domino games and balanced turn orders](non-alternating-domino-games.md)
- [Deciding the winner of a domino game with a balanced turn order](domino-games-with-a-balanced-turn-order.md)
