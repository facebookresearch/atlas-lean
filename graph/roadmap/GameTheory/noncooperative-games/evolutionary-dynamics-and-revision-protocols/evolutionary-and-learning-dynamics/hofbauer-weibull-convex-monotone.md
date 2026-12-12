# Hofbauer-Weibull convex monotone dynamics

Hofbauer and Weibull showed that a broad class of payoff-monotone selection dynamics, including the replicator dynamic, eliminates every pure strategy removed by iterated strict dominance by pure or mixed strategies, from every interior initial state.

**Setting.** Consider a finite normal-form game with players $i\in I=\{1,\dots,n\}$, finite pure strategy sets $S_i$, mixed strategy simplices $\Delta_i$, state space $\Theta=\prod_{i}\Delta_i$ and multilinear payoffs $u_i:\Theta\to\mathbb{R}$; $e_h$ denotes pure strategy $h$. A regular selection dynamic is a system

$$
\dot x_{ih}=g_{ih}(x)\,x_{ih},\qquad i\in I,\ h\in S_i,
$$

with $g$ locally Lipschitz on an open neighborhood of $\Theta$ and $\sum_{h\in S_i}g_{ih}(x)x_{ih}=0$ for all $i$ and $x$, so that $\Theta$ and its relative interior are invariant. It is convex monotone if for all $i$, $x\in\Theta$, $h\in S_i$ and $y_i\in\Delta_i$,

$$
u_i(y_i,x_{-i})>u_i(e_h,x_{-i})\ \Longrightarrow\ \sum_{k\in S_i}y_{ik}\,g_{ik}(x)>g_{ih}(x).
$$

A pure strategy is iteratively strictly dominated if it is deleted at some round of the iterated deletion of pure strategies that are strictly dominated, against all surviving opponent profiles, by a pure or mixed strategy supported on surviving strategies.

**Theorem (Hofbauer and Weibull 1996).** Under every convex monotone regular selection dynamic, if $h\in S_i$ is iteratively strictly dominated, then every solution with $x(0)$ in the relative interior of $\Theta$ satisfies

$$
\lim_{t\to\infty}x_{ih}(t)=0 .
$$

In particular this holds for the multi-population replicator dynamic, where $g_{ih}(x)=u_i(e_h,x_{-i})-u_i(x)$ and the convex monotonicity inequality is an identity in payoffs.

## Depends on

- [Replicator dynamic](replicator-dynamic.md)

## Proof depends on

None.

## Expansion

- For $h$ strictly dominated by $y_i$, set $V(x)=\log x_{ih}-\sum_k y_{ik}\log x_{ik}$ on the interior; convex monotonicity gives $\dot V=g_{ih}-\sum_k y_{ik}g_{ik}$, which is negative and, by continuity on the compact set $\Theta$, bounded above by some $-c<0$.
- Hence $V\to-\infty$, and since $\sum_k y_{ik}\log x_{ik}\le 0$, also $\log x_{ih}\to-\infty$.
- Induct on the deletion rounds: once earlier-deleted shares tend to zero, the dominance inequality holds on a neighborhood of the face without them, so the same estimate applies for large $t$.

## Sources

- Hofbauer, J., and Weibull, J. W. (1996). Evolutionary selection against dominated strategies. Journal of Economic Theory 71, 558-573. [doi:10.1006/jeth.1996.0133](https://doi.org/10.1006/jeth.1996.0133)
