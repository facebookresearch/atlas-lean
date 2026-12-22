# Carlsson–van Damme global games equilibrium selection theorem

Identify a two-player game in which player $i\in\lbrace 1,2\rbrace$ chooses between actions $a_i$ and $b_i$ with its payoff vector $g\in\mathbb{R}^8$, and let $j$ denote the other player. The profile $(a_1,a_2)$ is a strict Nash equilibrium of $g$ if $g_i(a_i,a_j)\gt g_i(b_i,a_j)$ for $i=1,2$, and $(b_1,b_2)$ is a strict Nash equilibrium of $g$ if $g_i(b_i,b_j)\gt g_i(a_i,b_j)$ for $i=1,2$. If both are strict Nash equilibria of $g$, then $(a_1,a_2)$ strictly risk-dominates $(b_1,b_2)$ if

$$
\big(g_1(a_1,a_2)-g_1(b_1,a_2)\big)\big(g_2(a_1,a_2)-g_2(a_1,b_2)\big)\gt\big(g_1(b_1,b_2)-g_1(a_1,b_2)\big)\big(g_2(b_1,b_2)-g_2(b_1,a_2)\big).
$$

Let $G(\varepsilon)$, $\varepsilon\gt 0$, be the global games over an open set $\mathcal{U}\subseteq\mathbb{R}^8$, and let $g^{\ast}\in\mathcal{U}$. Suppose there is a continuous path $\gamma\colon[0,1]\to\mathcal{U}$ with $\gamma(0)=g^{\ast}$ such that every game $\gamma(t)$, $0\le t\le 1$, has $(a_1,a_2)$ as a strict Nash equilibrium and either does not have $(b_1,b_2)$ as a strict Nash equilibrium or satisfies the risk-dominance inequality above, and such that in the game $\gamma(1)$ the action $a_i$ is strictly dominant for at least one player $i$. Then there is $\bar\varepsilon\gt 0$ such that for every $\varepsilon\in(0,\bar\varepsilon)$ the profile $(a_1,a_2)$ is iteratively dominant at the observation $g^{\ast}$ in $G(\varepsilon)$; in particular every strategy of player $i$ that survives iterated elimination of strictly dominated strategies in $G(\varepsilon)$ chooses $a_i$ with probability one at the observation $x_i=g^{\ast}$.

## Depends on

- [Global game](global-game.md)
- [Iterated dominance in a global game](iterated-dominance-in-a-global-game.md)

## Expansion

- Dominance regions: near a game in which $a_i$ is strictly dominant, observing $x_i$ makes $a_i$ conditionally dominant in $G(\varepsilon)$ for small $\varepsilon$, whatever the other player does.
- Contagion along the path: if the opponent plays $a_j$ at all observations in a region, then for small noise a player whose observation lies near the boundary of the region assigns probability close to one-half or more to the opponent observing a point inside it, and this makes $a_i$ strictly better at observations of games where $(a_1,a_2)$ is risk-dominant.
- Formalize the step with the conditional distribution of the opponent's observation given one's own as $\varepsilon\to 0$, which becomes symmetric around one's own observation and makes the risk-dominance inequality the relevant comparison.
- Compactness of the path and openness of the conditions on it let the contagion argument proceed in finitely many steps from the dominance region to $g^{\ast}$, giving the bound $\bar\varepsilon$.

## Sources

- Hans Carlsson and Eric van Damme, "Global Games and Equilibrium Selection", *Econometrica* 61(5):989–1018, 1993, [doi:10.2307/2951491](https://doi.org/10.2307/2951491): Section 2, risk dominance (2.1) and the sets of games where an equilibrium is strict, dominance solvable or risk-dominant, pp. 993–994; Section 3, Theorem, p. 996.
