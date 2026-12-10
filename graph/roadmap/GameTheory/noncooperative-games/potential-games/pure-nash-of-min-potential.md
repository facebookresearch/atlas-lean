# Potential minimisers of a finite game are pure Nash equilibria

Let finitely many players $i$ have finite nonempty strategy sets $S_i$ and costs $c_i : \prod_j S_j \to \mathbb{R}$, and let $\Phi$ be an [exact potential](is-exact-potential-2.md) for these costs. If a strategy profile $s$ minimises $\Phi$, that is $\Phi(s) \le \Phi(t)$ for every profile $t$, then $s$ is a [pure Nash equilibrium](is-pure-nash-2.md): $c_i(s) \le c_i(a, s_{-i})$ for every player $i$ and every $a \in S_i$.

In payoff form, for a strategic game with payoffs $u_i$ and an exact potential $\Phi$ for the costs $c_i = -u_i$, a minimiser of $\Phi$ is a Nash equilibrium: $u_i(a, s_{-i}) \le u_i(s)$ for every player $i$ and every $a \in S_i$.

## Sources

- D. Monderer and L. S. Shapley, "Potential games", *Games and Economic Behavior* 14 (1996), 124–143.
