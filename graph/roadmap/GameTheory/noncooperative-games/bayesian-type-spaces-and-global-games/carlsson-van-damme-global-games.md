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
- Contagion along the path, thresholds: in a game in which both profiles are strict Nash equilibria, put $A_i=g_i(a_i,a_j)-g_i(b_i,a_j)\gt 0$ and $B_i=g_i(b_i,b_j)-g_i(a_i,b_j)\gt 0$. Action $a_i$ is strictly better for player $i$ exactly when $i$ expects $a_j$ with probability greater than $p_i=B_i/(A_i+B_i)$, and $(a_1,a_2)$ strictly risk-dominates $(b_1,b_2)$ exactly when $A_1A_2\gt B_1B_2$, that is, when $p_1+p_2\lt 1$.
- Contagion along the path, probabilities: near a game on the path let player $i$ play $a_i$ at all observations $y$ with $n\cdot y\le c_i$, for $i=1,2$, with the same unit vector $n\in\mathbb{R}^8$ and $c_2-c_1=\varepsilon t$. Consider an observation $x_i$ of player $i$ close to that game with $n\cdot x_i=c_i$. Given $x_i$, the density of the pair $(e_1,e_2)$ is proportional to its joint density times the prior density at $x_i-\varepsilon e_i$, and the second factor tends to a positive constant uniformly on the closed unit ball. Put $D=n\cdot(e_2-e_1)$. As $x_2-x_1=\varepsilon(e_2-e_1)$, the probabilities that player $1$ and player $2$ assign to an observation of the other player in that player's half-space tend to $\Pr(D\le t)$ and $\Pr(D\ge t)$. They are complementary: they add up to $1$, because $D$ has no atoms. The same limits hold for smooth fronts that differ from these half-spaces by $o(\varepsilon)$ at distances of order $\varepsilon$, but not for regions with corners. Since $p_1+p_2\lt 1$, the offset $t$ can be chosen with $p_1\lt\Pr(D\le t)\lt 1-p_2$, so that both probabilities exceed the thresholds. Then $a_i$ is strictly better slightly beyond the front too, and the region grows. A probability close to one half would not be enough, since one of the thresholds may exceed one half. At games on the path where $(b_1,b_2)$ is not a strict equilibrium, the thresholds $B_i^+/(A_i+B_i^+)$ with $B_i^+=\max(B_i,0)$ suffice, and at least one of them is $0$.
- Compactness of the path and openness of the conditions on it let the contagion argument proceed in finitely many steps from the dominance region to $g^{\ast}$, giving the bound $\bar\varepsilon$.

## Sources

- Hans Carlsson and Eric van Damme, "Global Games and Equilibrium Selection", *Econometrica* 61(5):989–1018, 1993, [doi:10.2307/2951491](https://doi.org/10.2307/2951491): Section 2, risk dominance (2.1) and the sets of games where an equilibrium is strict, dominance solvable or risk-dominant, pp. 993–994; Section 3, Theorem, p. 996.
