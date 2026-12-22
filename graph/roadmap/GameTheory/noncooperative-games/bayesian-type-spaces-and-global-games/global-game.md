# Global game

In a two-player game in which player $i\in\lbrace 1,2\rbrace$ chooses between actions $a_i$ and $b_i$, identify the game with its payoff vector $g=(g_i(c))_{i\in\lbrace 1,2\rbrace,c\in\lbrace a_1,b_1\rbrace\times\lbrace a_2,b_2\rbrace}\in\mathbb{R}^8$.

Let $\mathcal{U}\subseteq\mathbb{R}^8$ be a nonempty open set. In the global game $G(\varepsilon)$, $\varepsilon\gt 0$, a game $g$ is drawn from a probability distribution with a density that is zero outside $\mathcal{U}$ and is strictly positive, bounded and continuously differentiable on $\mathcal{U}$; the pair $(e_1,e_2)$ of random vectors in $\mathbb{R}^8$ is independent of $g$, has a continuous joint density, and each $e_i$ takes values in the closed unit ball around $0$; each player $i$ observes $x_i=g+\varepsilon e_i$; the players then choose actions simultaneously and receive the payoffs of the drawn game $g$. A strategy of player $i$ is a Borel measurable map $s_i\colon\mathbb{R}^8\to[0,1]$, where $s_i(x_i)$ is the probability that player $i$ chooses $a_i$ after observing $x_i$.

## Sources

- Hans Carlsson and Eric van Damme, "Global Games and Equilibrium Selection", *Econometrica* 61(5):989–1018, 1993, [doi:10.2307/2951491](https://doi.org/10.2307/2951491), Section 2, p. 993, and Section 3, assumptions (A1)–(A4), pp. 995–996, with the parameter space equal to $\mathcal{U}$ and the observed game equal to the parameter, a case the authors single out on p. 995.
