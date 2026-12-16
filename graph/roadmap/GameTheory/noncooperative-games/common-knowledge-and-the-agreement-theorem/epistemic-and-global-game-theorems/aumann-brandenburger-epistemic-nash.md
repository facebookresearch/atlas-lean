# Aumann-Brandenburger epistemic conditions for Nash equilibrium

Nash equilibrium is justified in conjectures: with two players, mutual knowledge of payoffs, rationality and conjectures makes the conjectures an equilibrium; with more players a common prior and common knowledge of conjectures suffice.

**Setting.** Players $1,\dots,n$ with finite action sets $A_i$. An interactive belief system has a set of states and, at each state, for each player an action $a_i$, a payoff function $g_i:A\to\mathbb{R}$, and a conjecture $\phi_i\in\Delta(A_{-i})$ derived from her belief over states. A player knows an event if she assigns it probability one. Each player knows their own action and payoff function at every state: these are functions of their own type. Player $i$ is rational if $a_i$ maximizes expected payoff under $\phi_i$. For $j\ne i$, $\phi_i^j$ denotes the marginal of $\phi_i$ on $A_j$.

**Theorem (Aumann-Brandenburger 1995).**

- If $n=2$ and at some state the game $g$ and the players' rationality are mutually known and the conjectures $\phi=(\phi_1,\phi_2)$ are mutually known, then $(\phi_2,\phi_1)$ is a Nash equilibrium of $g$.
- If $n\ge 2$, the players have a common prior that assigns positive probability to the event that $g$ is mutually known, rationality is mutually known and $\phi$ is commonly known, then for each $j$ all conjectures $\phi_i^j$, $i\ne j$, equal a common $\sigma_j\in\Delta(A_j)$, and $(\sigma_1,\dots,\sigma_n)$ is a Nash equilibrium of $g$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Two players: knowing the other's conjecture, payoff and rationality, each player knows the other plays only best replies to that conjecture, so her own conjecture is supported on such best replies.
- More players: common prior plus common knowledge of conjectures implies, by an agreement argument, that all players' conjectures about $j$ coincide.
- Common knowledge of conjectures and the common prior also force conjectures about different opponents to be independent, so the profile of marginals is a mixed profile; mutual knowledge of rationality makes each support consist of best replies.

## Sources

- Aumann, R. J., and Brandenburger, A. (1995). Epistemic conditions for Nash equilibrium. Econometrica 63, 1161-1180. [doi:10.2307/2171725](https://doi.org/10.2307/2171725)
