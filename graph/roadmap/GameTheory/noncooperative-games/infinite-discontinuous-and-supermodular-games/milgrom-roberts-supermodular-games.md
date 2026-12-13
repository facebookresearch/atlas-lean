# Milgrom–Roberts supermodular games equilibrium and lattice theorem

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a supermodular game, and give $S=\prod_i S_i$ the coordinatewise order. Call a pure strategy $s_i$ strictly dominated relative to a product set $T=\prod_j T_j\subseteq S$ if some $s_i'\in S_i$ satisfies $u_i(s_i',s_{-i})\gt u_i(s_i,s_{-i})$ for every $s_{-i}\in T_{-i}=\prod_{j\ne i}T_j$. Let $T^0=S$, let $T^{k+1}$ consist of the profiles in $T^k$ none of whose coordinates is strictly dominated relative to $T^k$, and let $T^{\infty}=\bigcap_{k\ge 0}T^k$ be the set of serially undominated profiles. Pure equilibrium is [pure-strategy Nash equilibrium](../../not-yet-classified/part-02/strategic-game/is-nash.md).

1. **Extremal equilibria.** $T^{\infty}$ has a largest element $\bar s$ and a smallest element $\underline{s}$, and both $\bar s$ and $\underline{s}$ are pure Nash equilibria of $G$.
2. **Bracketing.** Every serially undominated profile $s\in T^{\infty}$, and in particular every pure Nash equilibrium, satisfies $\underline{s}\le s\le\bar s$. Suppose moreover that every $S_i$ carries a compact metrizable topology in which every order interval of $S_i$ is closed, and that every $u_i$ is bounded and Borel measurable. Then every rationalizable strategy $s_i$ of $G$ satisfies $\underline{s}_i\le s_i\le\bar s_i$; every mixed strategy Nash equilibrium $(\sigma_i)_{i\in N}$ of $G$ satisfies $\sigma_i([\underline{s}_i,\bar s_i])=1$ for every $i$; and every correlated equilibrium $\mu$ of $G$ satisfies $\mu([\underline{s},\bar s])=1$.
3. **Dominance solvability.** The following are equivalent: $G$ has a unique pure Nash equilibrium; $\underline{s}=\bar s$; $T^{\infty}$ is a single profile.
4. **Learning.** Let $(s(t))_{t=0,1,2,\dots}$ be a sequence of profiles that follows adaptive dynamics: for every $T$ there is $T'$ such that for every $t\ge T'$ no coordinate $s_i(t)$ is strictly dominated relative to the order interval $[\inf P(T,t),\sup P(T,t)]$, where $P(T,t)=\lbrace s(\tau) : T\le\tau\lt t\rbrace$. Then the order limits $\liminf_t s(t)=\sup_{T}\inf_{t\ge T}s(t)$ and $\limsup_t s(t)=\inf_{T}\sup_{t\ge T}s(t)$ satisfy $\underline{s}\le\liminf_t s(t)\le\limsup_t s(t)\le\bar s$.

## Depends on

- [Supermodular game](supermodular-game.md)
- [Pure-strategy Nash equilibrium](../../not-yet-classified/part-02/strategic-game/is-nash.md)
- [Rationalizable strategies in a game with compact metric strategy sets](rationalizable-strategies-in-a-compact-game.md)
- [Mixed extension of a compact game](mixed-extension-of-a-compact-game.md)
- [Correlated equilibrium of a game with compact metric strategy sets](correlated-equilibrium-of-a-compact-game.md)

## Expansion

- Topkis's monotonicity theorem: under supermodularity in $s_i$ and increasing differences, the best-reply correspondence has largest and smallest selections that are increasing in $s_{-i}$; order upper semicontinuity makes them attained on the complete lattice $S_i$.
- Show by induction that the order interval $[\underline{s}^k,\bar s^k]$ spanned by $T^k$ satisfies $\bar s^{k+1}=\bar B(\bar s^k)$ and $\underline{s}^{k+1}=\underline{B}(\underline{s}^k)$ for the extremal best replies $\bar B$ and $\underline{B}$.
- Pass to the limit with order continuity in $s_{-i}$ to show the limits $\bar s$ and $\underline{s}$ are fixed points of $\bar B$ and $\underline{B}$, hence Nash equilibria.
- Bracketing: a best reply to a belief concentrated on $T^k_{-i}$ is not strictly dominated relative to $T^k$; apply this to rationalizable families, to almost every pure strategy in the support of a mixed equilibrium, and to the conditional beliefs of a correlated equilibrium.
- Learning: show by induction on $k$ that $s(t)$ eventually lies in $[\underline{B}^k(\inf S),\bar B^k(\sup S)]$.

## Sources

- Paul Milgrom and John Roberts, "Rationalizability, Learning, and Equilibrium in Games with Strategic Complementarities", *Econometrica* 58(6):1255–1277, 1990, [doi:10.2307/2938316](https://doi.org/10.2307/2938316): Section 2, Theorem 5, p. 1265, and its corollaries, p. 1266 (items 1 and 3); Section 2, pp. 1264–1265 (item 2: serially undominated strategies contain the rationalizable strategies and the supports of mixed and correlated equilibria); Section 3, condition (A6), p. 1269, Theorem 8, p. 1269, and its first corollary, p. 1270 (item 4).
