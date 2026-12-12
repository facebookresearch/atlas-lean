# Samet's characterization of common priors

In finite type spaces, players' beliefs derive from a common prior exactly when there is no agreeable bet: no zero-sum collection of payoffs that every player expects to be strictly profitable at every state.

**Setting.** A finite state space $\Omega$ and $n\ge 2$ players; each player $i$ has a partition $\Pi_i$ and a type function $t_i:\Omega\to\Delta(\Omega)$, constant on each cell, with $t_i(\omega)(\Pi_i(\omega))=1$. A prior of player $i$ is any element of the convex hull $P_i=\operatorname{co}\{t_i(\omega):\omega\in\Omega\}$, equivalently a probability whose conditionals on cells of positive probability are $i$'s types. A common prior is an element of $\bigcap_{i}P_i$.

**Theorem (Samet 1998).** A common prior exists if and only if there are no functions $f_1,\dots,f_n:\Omega\to\mathbb{R}$ such that $\sum_{i=1}^nf_i=0$ and

$$
\sum_{\omega'\in\Omega}t_i(\omega)(\omega')\,f_i(\omega')>0\quad\text{for every player }i\text{ and every }\omega\in\Omega.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Samet, D. (1998). Common priors and separation of convex sets. Games and Economic Behavior 24, 172-174. [doi:10.1006/game.1997.0615](https://doi.org/10.1006/game.1997.0615)
