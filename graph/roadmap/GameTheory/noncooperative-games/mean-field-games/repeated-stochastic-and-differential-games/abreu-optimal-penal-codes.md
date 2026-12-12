# Abreu's optimal penal codes

In discounted repeated games with perfect monitoring, every subgame perfect outcome can be enforced by simple strategies that answer any deviation by switching to the deviator's worst equilibrium, and such worst equilibria exist.

**Setting.** Players $N=\{1,\dots,n\}$; nonempty compact metric action sets $A_i$; continuous stage payoffs $g_i:A\to\mathbb{R}$; discount factor $\delta\in(0,1)$; perfect monitoring; pure strategies. For an outcome path $Q=(a^1,a^2,\dots)$ let $V_i(Q,t)=(1-\delta)\sum_{s\ge t}\delta^{s-t}g_i(a^s)$. Assume the set $E$ of pure-strategy subgame perfect equilibrium payoffs is nonempty.

**Theorem (Abreu 1988).** The set $E$ is compact, so $\underline{w}_i=\min\{w_i:w\in E\}$ is attained for each $i$ by some path $Q^i$. A path $Q$ is a subgame perfect outcome path if and only if for every player $i$ and every $t\ge 1$

$$
V_i(Q,t)\ge(1-\delta)\max_{a_i'\in A_i}g_i(a_i',a^t_{-i})+\delta\,\underline{w}_i,
$$

and then the simple profile that follows $Q$ and, after any unilateral deviation by $i$, restarts $Q^i$ is a subgame perfect equilibrium; the profile $(Q^1,\dots,Q^n)$ is an optimal penal code.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Compactness of $E$ follows from continuity at infinity of discounted payoffs and closedness of the one-shot deviation constraints under limits of paths.
- The worst equilibria $Q^i$ themselves satisfy the displayed constraints, so the simple profile built from them is self-enforcing by the one-shot deviation principle.
- Conversely, any subgame perfect path must satisfy the constraints since no punishment is harsher than $\underline{w}_i$.

## Sources

- Abreu, D. (1988). On the theory of infinitely repeated games with discounting. Econometrica 56, 383-396. Related record on the same theory (Abreu, Pearce and Stacchetti 1990): [Toward a Theory of Discounted Repeated Games with Imperfect Monitoring](https://doi.org/10.2307/2938299)
