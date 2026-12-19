# Evolutionarily stable strategies refine symmetric Nash equilibria

Let $A$ be the payoff matrix of a symmetric two-player game on a finite strategy set, and write $F(s \mid t) = s \cdot A t$ for the expected fitness of mixed strategy $s$ against $t$. A mixed strategy $s$ satisfies, for every mixed strategy $t \ne s$ and every $\varepsilon \in (0, \varepsilon_t)$ for some $\varepsilon_t > 0$, the invasion inequality

$$
(1 - \varepsilon) F(s \mid s) + \varepsilon F(s \mid t) > (1 - \varepsilon) F(t \mid s) + \varepsilon F(t \mid t),
$$

if and only if $s$ is an [evolutionarily stable state](../../../../Biology/population-dynamics/stability-of-evolutionarily-stable-states/is-ess.md) of $A$: every mixed strategy $t \ne s$ satisfies either $F(t \mid s) < F(s \mid s)$, or $F(t \mid s) = F(s \mid s)$ and $F(t \mid t) < F(s \mid t)$. For such an $s$, $s$ is a [symmetric Nash equilibrium of the matrix game](../../../../Biology/population-dynamics/stability-of-evolutionarily-stable-states/is-nash.md), that is, $F(t \mid s) \le F(s \mid s)$ for every mixed strategy $t$; $(s, s)$ is a Nash equilibrium of the bimatrix game $(A, A^\top)$, so that $s$ is a [symmetric Nash equilibrium](../../nash-s-theorem/approximate-and-symmetric-equilibria/player-symmetric-game-and-symmetric-equilibrium.md) of that game; and every best response $t \ne s$ to $s$, a mixed strategy with $F(t' \mid s) \le F(t \mid s)$ for every mixed strategy $t'$, satisfies $F(t \mid t) < F(s \mid t)$.

## Sources

- Siddharth Suri, "Computational Evolutionary Game Theory", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 29. The statement above is derived here.
