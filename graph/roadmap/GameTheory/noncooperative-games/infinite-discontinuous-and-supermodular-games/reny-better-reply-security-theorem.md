# Reny's better-reply security equilibrium existence theorem

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finitely many players in which every $S_i$ is a nonempty compact Hausdorff space and every $u_i$ is bounded. Write $u=(u_1,\dots,u_n)\colon S\to\mathbb{R}^n$ for the vector payoff function, and let $\overline{\Gamma}$ be the closure in $S\times\mathbb{R}^n$ of the graph $\lbrace (s,u(s)) : s\in S\rbrace$.

- Player $i$ can secure a payoff $\alpha\in\mathbb{R}$ at $s\in S$ if there is $\bar s_i\in S_i$ and an open neighborhood $V$ of $s_{-i}$ in $S_{-i}$ such that $u_i(\bar s_i,s'_{-i})\ge\alpha$ for every $s'_{-i}\in V$.
- $G$ is better-reply secure if, whenever $(s^{\ast},u^{\ast})\in\overline{\Gamma}$ and $s^{\ast}$ is not a [pure Nash equilibrium](../../not-yet-classified/part-02/strategic-game/is-nash.md), some player $i$ can secure a payoff strictly greater than $u^{\ast}_i$ at $s^{\ast}$.
- $G$ is payoff secure if for every $s\in S$, every $\varepsilon\gt 0$ and every player $i$, player $i$ can secure $u_i(s)-\varepsilon$ at $s$.
- $G$ is reciprocally upper semicontinuous if, whenever $(s,v)\in\overline{\Gamma}$ and $u(s)\le v$ coordinatewise, then $u(s)=v$.

1. **Pure strategies.** If every $S_i$ is a nonempty compact convex subset of a Hausdorff topological vector space, every $u_i$ is quasiconcave in $s_i$ (every set $\lbrace s_i : u_i(s_i,s_{-i})\ge\alpha\rbrace$ is convex), and $G$ is better-reply secure, then $G$ has a pure Nash equilibrium.
2. **A sufficient condition.** If $G$ is payoff secure and reciprocally upper semicontinuous, then $G$ is better-reply secure.
3. **Mixed strategies.** If every $u_i$ is Borel measurable and the mixed extension of $G$, a game with compact Hausdorff strategy sets $\Delta(S_i)$, is better-reply secure, then $G$ has a mixed strategy Nash equilibrium.

## Depends on

- [Strategic Game](../../not-yet-classified/part-02/strategic-game/strategic-game.md)
- [Pure-strategy Nash equilibrium](../../not-yet-classified/part-02/strategic-game/is-nash.md)
- [Mixed extension of a compact game](mixed-extension-of-a-compact-game.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Expansion

- Assume no equilibrium exists; for each profile use better-reply security and compactness of $\overline{\Gamma}$ to find a player, a securing deviation and an open neighborhood, and extract a finite subcover of $S$.
- On the finite-dimensional convex hull of the finitely many securing deviations, build a continuous approximate best-reply map with a partition of unity, apply a fixed-point theorem, and use quasiconcavity to contradict the choice of the cover.
- Sufficient condition: let $(s^{\ast},u^{\ast})\in\overline{\Gamma}$ with $s^{\ast}$ not an equilibrium. If $u_i(s^{\ast})\gt u^{\ast}_i$ for some $i$, payoff security at $s^{\ast}$ lets $i$ secure a payoff above $u^{\ast}_i$. Otherwise $u(s^{\ast})\le u^{\ast}$, reciprocal upper semicontinuity gives $u(s^{\ast})=u^{\ast}$, and payoff security at the profile in which some player $i$ uses a profitable deviation lets $i$ secure a payoff above $u^{\ast}_i$ at $s^{\ast}$.
- Mixed strategies: the mixed extension of a compact game is again compact, convex and quasiconcave (indeed affine) in each player's own strategy, so the pure statement applies to it.

## Sources

- Philip J. Reny, "On the Existence of Pure and Mixed Strategy Nash Equilibria in Discontinuous Games", *Econometrica* 67(5):1029–1056, 1999, [doi:10.1111/1468-0262.00069](https://doi.org/10.1111/1468-0262.00069).
- Philip J. Reny, "Nash Equilibrium in Discontinuous Games", *Annual Review of Economics* 12:439–470, 2020, [doi:10.1146/annurev-economics-082019-111720](https://doi.org/10.1146/annurev-economics-082019-111720), Section 3.1.1 (p. 445, definition of better-reply security), Section 3, Theorem 3 (p. 444, pure-strategy existence under payoff security and reciprocal upper semicontinuity in part (c), and under better-reply security), and Section 5, Theorem 7 (p. 456, mixed-strategy existence via the mixed extension).
