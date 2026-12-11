# Game networks with partial observation

Let $[n]=\{0,\ldots,n-1\}$ be the players. Each plays one copy of a finite one-player arena: at a state $s$ in a finite set $S$, the player chooses an action $a$ from a nonempty subset $\mathrm{Mov}(s)$ of a finite set $A$, and the next state is $\mathrm{Tab}(s,a)$. The copies move simultaneously. A configuration is a tuple $t\in S^n$; after the actions $(a_i)_{i<n}$, its $i$th coordinate is $\mathrm{Tab}(t_i,a_i)$. A history is a nonempty finite path of configurations, and a play is an infinite one. Players need not start in the same local state.

For each player $i$, the network specifies an equivalence relation $\equiv_i$ on configurations and an objective $\Omega_i\subseteq(S^n)^\omega$. Two sequences are indistinguishable to $i$ when they have the same length and their configurations are $\equiv_i$-equivalent at every position. Membership in $\Omega_i$ must agree on indistinguishable infinite sequences. The equivalence class of a configuration is the player's information set; equality of configurations as the observation relation gives perfect information.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, Definitions 1 and 6 and the paragraphs following Definition 6.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, Definition 4.
