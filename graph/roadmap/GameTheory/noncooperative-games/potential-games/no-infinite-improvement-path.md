# Finite exact potential games have no infinite improvement path

Let finitely many players $i$ have finite nonempty strategy sets $S_i$ and costs $c_i : \prod_j S_j \to \mathbb{R}$ with an [exact potential](is-exact-potential-2.md) $\Phi$. There is no infinite sequence of strategy profiles $s_0, s_1, s_2, \dots$ in which every step is a strict unilateral improvement, that is, for every $k$ some player $i$ and strategy $a \in S_i$ give $s_{k+1} = (a, (s_k)_{-i})$ and $c_i(s_{k+1}) < c_i(s_k)$.

In payoff form, with payoffs $u_i$ and an exact potential for the costs $c_i = -u_i$, there is no infinite sequence of profiles in which every step $s_{k+1} = (a, (s_k)_{-i})$ strictly raises the deviating player's payoff, $u_i(s_k) < u_i(s_{k+1})$.

## Sources

- D. Monderer and L. S. Shapley, "Potential games", *Games and Economic Behavior* 14 (1996), 124–143.
