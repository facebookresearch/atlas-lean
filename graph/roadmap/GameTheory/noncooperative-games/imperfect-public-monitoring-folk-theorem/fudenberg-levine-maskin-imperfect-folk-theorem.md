# Fudenberg–Levine–Maskin folk theorem with imperfect public monitoring

Consider a finite stage game with public signals $Y$, signal distributions $\pi(\cdot\mid a)$ and ex post payoffs $r_i(a_i,y)$, played repeatedly with discount factor $\delta$, and let $E(\delta)$ be the set of perfect public equilibrium payoff vectors. Let $V\subseteq\mathbb{R}^n$ be the set of feasible payoff vectors of the stage game with expected payoffs $u_i$, the convex hull of $\lbrace u(a) : a\in A\rbrace$, and let $V^{\ast}$ be the set of $v\in V$ that are strictly individually rational, that is, $v_i\gt\underline{v}_i$ for every player $i$, where $\underline{v}_i$ is the mixed minmax payoff of player $i$ in the stage game. Suppose that

1. every pure action profile has individual full rank for every player;
2. for every pair of players $i\ne j$ there is a mixed action profile that has pairwise full rank for $i$ and $j$;
3. the set $V^{\ast}$ has dimension $n$, the number of players.

Then for every smooth set $W$ contained in the interior of $V^{\ast}$ there is $\underline{\delta}\lt 1$ such that

$$
W\subseteq E(\delta)\quad\text{for every }\delta\in(\underline{\delta},1).
$$

In particular every payoff vector in the interior of $V^{\ast}$ belongs to $E(\delta)$ for all $\delta$ sufficiently close to $1$.

## Depends on

- [Repeated game with imperfect public monitoring](repeated-game-with-public-monitoring.md)
- [Perfect public equilibrium](perfect-public-equilibrium.md)
- [Individual full rank](individual-full-rank.md)
- [Pairwise full rank](pairwise-full-rank.md)
- [Smooth set](smooth-set.md)
- [Feasible Payoffs](../feasible-and-individually-rational-payoffs/feasible-payoffs.md)
- [Mixed minmax payoff](../feasible-and-individually-rational-payoffs/minmax-payoff.md)
- [Is Strictly Individually Rational](../feasible-and-individually-rational-payoffs/is-strictly-individually-rational.md)

## Expansion

- Self-generation: a bounded set $W$ with $W\subseteq B(W,\delta)$, where $B(W,\delta)$ is the set of payoffs enforceable by a stage action profile and continuation payoffs in $W$ depending only on the signal, satisfies $W\subseteq E(\delta)$.
- Local self-generation: if every point of a compact convex $W$ has a neighborhood $U$ with $U\cap W\subseteq B(W,\delta_U)$, then $W\subseteq E(\delta)$ for all $\delta$ close to $1$.
- Enforceability on hyperplanes: individual full rank lets continuation payoffs deter each player's deviations, and pairwise full rank lets them do so while keeping the continuation payoffs on any given hyperplane whose normal has at least two nonzero coordinates. On a hyperplane orthogonal to the coordinate vector $e_i$ the continuation payoff of player $i$ is constant, so the stage action of $i$ must be a best response. For the outward normal $e_i$ use a pure profile that maximizes the stage payoff of $i$. For $-e_i$ let the other players play close to a profile that holds $i$ to $\underline{v}_i$, with individual full rank for them against each pure action of $i$, and let $i$ play a best response; such profiles are dense, since hypothesis 1 gives full rank at the pure profiles. In both cases the stage payoff of $i$ lies strictly beyond the supporting hyperplane of $W$.
- Separation: for each boundary point $v$ of a smooth $W$, use its unique tangent hyperplane $P_v$ (given directly by the [smooth set](smooth-set.md) definition) to decompose $v$ into a stage payoff and continuation payoffs inside $W$.

## Sources

- Drew Fudenberg, David Levine, and Eric Maskin, "The Folk Theorem with Imperfect Public Information", *Econometrica* 62(5):997–1039, 1994, [doi:10.2307/2951505](https://doi.org/10.2307/2951505).
