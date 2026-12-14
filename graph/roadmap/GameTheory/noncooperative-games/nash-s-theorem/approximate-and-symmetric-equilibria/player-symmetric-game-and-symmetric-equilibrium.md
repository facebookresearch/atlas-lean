# Player-symmetric game and symmetric equilibrium

Let $G$ be a [strategic game](../../../not-yet-classified/part-02/strategic-game/strategic-game.md) with a set $I$ of
players, each with the same nonempty set $X$ of actions, and payoffs $u_i : X^I \to \mathbb{R}$. It is
*player-symmetric* if $u_i(s \circ \pi) = u_{\pi(i)}(s)$ for every permutation $\pi$ of $I$, every profile
$s : I \to X$ and every player $i$. For finite $X$, a profile of mixed strategies on $X$ is *symmetric* if all players
use the same mixed strategy, and, with finitely many players, a *symmetric mixed Nash equilibrium* is a symmetric
profile that is a [mixed Nash equilibrium](../is-mixed-nash.md). A bimatrix game $(A, B)$ whose row and column players
have the same finite set $X$ of actions is *symmetric* when $B = A^\top$, and a mixed strategy $x$ on $X$ is a
*symmetric Nash equilibrium* of $(A, A^\top)$ if $(x, x)$ is a
[Nash equilibrium](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md) of $(A, A^\top)$.

## Sources

- John Nash, "Non-Cooperative Games", Annals of Mathematics 54 (1951), 286–295, "Symmetries of Games", pp. 288–289 (here specialized to relabellings of the players).
- Christos H. Papadimitriou, "The Complexity of Finding Nash Equilibria", Algorithmic Game Theory, Cambridge University Press, 2007, Example 2.2, pp. 30–31, and §2.3.1, p. 34.
